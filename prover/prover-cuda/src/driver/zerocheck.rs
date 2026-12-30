use super::*;
use starkryoshka_field::packed::fold_in_place;
use starkryoshka_rvm::poly::eq_table;

impl Gpu {
    pub(super) fn zerocheck(&self) -> Result<()> {
        eprintln!(
            "7 row prototype: full Ef folds + two selected Poseidon2 rounds, all nine samples"
        );
        self.row_bench("bridge", BRIDGE, 16, 16)?;
        self.row_bench("n26", N26, 20, 5)
    }

    fn row_bench(&self, name: &str, shape: RowShape, log: usize, rounds: usize) -> Result<()> {
        let s = &self.stream;
        let rows = 1usize << log;
        let words = 3 * rows * shape.width;
        let mut src = s.alloc_zeros::<u64>(words)?;
        let mut dst = s.alloc_zeros::<u64>(words / 2)?;
        // Fill one column at a time. Keep just the 49 sampled columns on
        // the host, independently folded by the packed Rust implementation.
        let sampled = shape.sample_columns();
        let mut cols = vec![Vec::new(); sampled.len()];
        let mut seed = 0x614e_47a2_c2d1_beefu64;
        for c in 0..shape.width {
            let data: Vec<_> = (0..3 * rows)
                .map(|_| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    Fp::from_u64(seed).as_u64()
                })
                .collect();
            if let Some(k) = sampled.iter().position(|&i| i == c) {
                cols[k] = extensions(&data);
            }
            s.memcpy_htod(&data, &mut src.slice_mut(3 * c * rows..3 * (c + 1) * rows))?;
        }
        let random = extensions(&lanes(&input(3 * (65 + 2 * log))));
        let (alpha, rho, coins) = (random[64], &random[65..65 + log], &random[65 + log..]);
        let batch = s.clone_htod(&ef_words(&row_batch(alpha)))?;
        let mut total = 0.;
        for (round, &coin) in coins.iter().take(rounds).enumerate() {
            let eq = eq_table(&rho[round + 1..]);
            let pairs = eq.len();
            let cells = (shape.width * pairs) as u32;
            let weights = s.clone_htod(&ef_words(&eq))?;
            let challenge = s.clone_htod(&ef_words(&[coin]))?;
            let blocks = (pairs as u32).div_ceil(256);
            let mut partial = s.alloc_zeros::<u64>(27 * blocks as usize)?;
            let mut samples = s.alloc_zeros::<u64>(27)?;
            let cfg = |x| LaunchConfig {
                grid_dim: (x, 9, 1),
                block_dim: (256, 1, 1),
                shared_mem_bytes: 0,
            };
            let mut run = |dst: &mut Buf, samples: &mut Buf| -> Result<()> {
                launch!(
                    self,
                    "zero_samples",
                    cfg(blocks),
                    &src,
                    &weights,
                    &batch,
                    &self.keys,
                    &mut partial,
                    &(pairs as u32),
                    &(shape.main as u32),
                    &(shape.selector as u32)
                )?;
                launch!(self, "zero_reduce", cfg(1), &partial, samples, &blocks)?;
                launch!(
                    self,
                    "zero_fold",
                    grid(cells),
                    &src,
                    dst,
                    &challenge,
                    &cells
                )
            };
            let label = format!("7 {name} row round {round}");
            run(&mut dst, &mut samples)?;
            let expected = ef_words(&row_samples(&cols, &eq, alpha));
            parity(&label, &self.read(&samples, 0..27)?, &expected)?;
            // Check every folded cell, including columns outside the
            // sampled constraints, in bounded chunks aligned to row pairs.
            for start in (0..cells as usize).step_by(1 << 19) {
                let end = (start + (1 << 19)).min(cells as usize);
                let mut chunk = extensions(&self.read(&src, 6 * start..6 * end)?);
                fold_in_place(&mut chunk, coin);
                parity(
                    &format!("{label} fold at cell {start}"),
                    &self.read(&dst, 3 * start..3 * end)?,
                    &ef_words(&chunk[..end - start]),
                )?;
            }
            total += self.time(&label, cells as usize, "Mcells/s", 5, || {
                run(&mut dst, &mut samples)
            })?;
            parity(&label, &self.read(&samples, 0..27)?, &expected)?;
            for col in &mut cols {
                fold_in_place(col, coin);
                col.truncate(pairs);
            }
            std::mem::swap(&mut src, &mut dst);
        }
        let bench = format!("7 {name} row prototype");
        eprintln!("{bench:<32} {total:10.4} ms (sum of {rounds} rounds)");
        println!(
            "{}",
            json!({"bench":bench,"kat":"pass","rows":rows,"width":shape.width,
            "rounds":rounds,"samples":9,"constraints":32,"sum_gpu_ms":total})
        );
        Ok(())
    }
}
