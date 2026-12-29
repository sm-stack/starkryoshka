use super::*;
use rayon::prelude::*;
use starkryoshka_beep as beep;

impl Gpu {
    pub(super) fn whir(&self) -> Result<()> {
        // Check every small-domain evaluation as well as the final WHIR root.
        let coeff = input(1 << 18);
        let expected = whir_root(&coeff)?;
        let mut values = coeff.clone();
        values.resize(1 << 20, Fp::ZERO);
        starkryoshka_field::coset_ntt_in_place(&mut values, Fp::COSET_SHIFT)?;
        self.commit(&lanes(&coeff), &expected, Some(&values))?;
        let (coeff, root) = fixed()?;
        self.commit(&coeff, &root, None)
    }

    fn commit(&self, coeff: &[u64], root: &[u64], values: Option<&[Fp]>) -> Result<()> {
        let log = coeff.len().ilog2() - 4;
        let n = 1u32 << log;
        let total = n * 64;
        let leaves = total / 16;
        let (tw, p) = powers(log)?;
        let s = &self.stream;
        let input = s.clone_htod(coeff)?;
        let tw = s.clone_htod(&tw)?;
        let p = s.clone_htod(&p)?;
        let mut code = s.alloc_zeros::<u64>(total as usize)?;
        let mut arena = s.alloc_zeros::<u64>((leaves as usize * 4 - 1) / 3 * 4)?;
        let prefix = |code: &mut Buf| -> Result<()> {
            launch!(
                self,
                "cosets",
                grid(total / 8),
                &input,
                &p,
                &tw,
                &mut *code,
                &n
            )?;
            let mut size = n;
            while size > 1024 {
                launch!(
                    self,
                    "dif_global",
                    grid(total / 16),
                    &mut *code,
                    &tw,
                    &(size / 16)
                )?;
                size /= 16;
            }
            Ok(())
        };
        let lde = |code: &mut Buf| -> Result<()> {
            prefix(code)?;
            launch!(self, "dif_tile", grid(total / 4), code, &tw)
        };
        let hash = |code: &Buf, arena: &mut Buf, finish: u32| -> Result<usize> {
            launch!(
                self,
                "gather16",
                LaunchConfig {
                    grid_dim: (leaves / 64, 1, 1),
                    block_dim: (64, 1, 1),
                    shared_mem_bytes: 0,
                },
                code,
                &tw,
                &self.keys,
                &mut *arena,
                &log,
                &finish
            )?;
            self.tree(arena, leaves)
        };
        lde(&mut code)?;
        if let Some(dense) = values {
            let raw = self.read(&code, 0..total as usize)?;
            let expected: Vec<_> = (0..total)
                .map(|i| {
                    let j = (i % n).reverse_bits() >> (32 - log);
                    dense[(64 * j + i / n) as usize].as_u64()
                })
                .collect();
            parity("DIF codeword", &raw, &expected)?;
        }
        let pos = hash(&code, &mut arena, 0)?;
        parity(
            "standalone LDE root",
            &self.read(&arena, pos..pos + 4)?,
            root,
        )?;
        let commit = |code: &mut Buf, arena: &mut Buf| -> Result<()> {
            prefix(code)?;
            hash(code, arena, 1)?;
            Ok(())
        };
        s.memset_zeros(&mut arena)?;
        commit(&mut code, &mut arena)?;
        parity("WHIR root", &self.read(&arena, pos..pos + 4)?, root)?;
        eprintln!(
            "3 n{} root {}",
            log + 4,
            root.iter().map(|w| format!("{w:016x}")).collect::<String>()
        );
        self.time(
            &format!("3 n{} LDE", log + 4),
            total as usize,
            "Mvalues/s",
            5,
            || lde(&mut code),
        )?;
        self.time(
            &format!("3 n{} base commit", log + 4),
            ((4 * leaves - 1) / 3) as usize,
            "Mperms/s",
            5,
            || commit(&mut code, &mut arena),
        )?;
        parity("timed root", &self.read(&arena, pos..pos + 4)?, root)
    }

    pub(super) fn beep(&self) -> Result<()> {
        let mut total_ms = 0.;
        for (round, n, rows, blocks) in [(0, 4096, 128, 1024), (1, 128, 96, 16384)] {
            let plan = beep::EvaluationPlan::new(n)?;
            let polys: Vec<_> = input(n * rows).chunks_exact(n).map(<[_]>::to_vec).collect();
            eprintln!("5 D{round} computing full CPU commitment reference");
            let expected = beep_reference(round, 22 - u32::from(round), &polys)?;
            let mut rev = Vec::new();
            for poly in &polys {
                rev.extend(lanes(&plan.reversed(poly)?));
            }
            let (tw, itw) = plan.twiddles();
            let s = &self.stream;
            let tw = s.clone_htod(&[lanes(tw), lanes(itw)].concat())?;
            let rev = s.clone_htod(&rev)?;
            let raw = s.clone_htod(&lanes(&polys.concat()))?;
            let stride = n * (6 + 2 * (n.ilog2() as usize - 4));
            let mut tables = vec![0u64; stride * blocks];
            tables
                .par_chunks_mut(stride)
                .enumerate()
                .try_for_each(|(b, dst)| {
                    let points = (b * n..(b + 1) * n)
                        .map(|j| beep::point(round, j as u64))
                        .collect();
                    let spectra = plan.spectra(points)?;
                    dst.copy_from_slice(&lanes(&spectra));
                    Ok::<_, beep::Error>(())
                })?;
            let tables = s.clone_htod(&tables)?;
            let mut out = s.alloc_zeros::<u64>(blocks * n * rows)?;
            let kernels: &[(&str, u32, u32)] = if round == 0 {
                &[("tree4096", 512, 1)]
            } else {
                &[("tree128", 128, 4), ("horner128", 128, 4)]
            };
            for &(name, threads, teams) in kernels {
                let horner = name == "horner128";
                let run = |out: &mut Buf, b: u32| {
                    let cfg = LaunchConfig {
                        // Adjacent CTAs reuse one point block's spectra across rows.
                        grid_dim: (rows as u32 / teams, b, 1),
                        block_dim: (threads, 1, 1),
                        shared_mem_bytes: 0,
                    };
                    if horner {
                        launch!(self, name, cfg, &tables, &raw, out)
                    } else {
                        launch!(self, name, cfg, &tables, &rev, &tw, out)
                    }
                };
                // Reset between competitors: an unwritten result must not
                // inherit the previous kernel's successful KAT.
                s.memset_zeros(&mut out)?;
                run(&mut out, 1)?;
                parity(name, &self.read(&out, 0..n * rows)?, &expected.first_block)?;
                run(&mut out, blocks as u32)?;
                // Check a distant block too, independently of tree spectra.
                let at = (blocks - 1) * n * rows + (rows - 1) * n;
                let last: Vec<_> = ((blocks - 1) * n..blocks * n)
                    .into_par_iter()
                    .map(|i| {
                        let x = beep::point(round, i as u64);
                        polys[rows - 1]
                            .iter()
                            .rev()
                            .fold(Fp::ZERO, |acc, &c| acc * x + c)
                            .as_u64()
                    })
                    .collect();
                parity(name, &self.read(&out, at..at + n)?, &last)?;
                total_ms +=
                    self.bench_beep_variant(round, name, blocks, &expected, &mut out, |out| {
                        run(out, blocks as u32)
                    })?;
            }
        }
        eprintln!("5b n19 D0 + D1 commitments       {total_ms:10.4} ms (sum)");
        println!(
            "{}",
            json!({"bench":"5b n19 D0 + D1 commitments","kat":"pass","sum_gpu_ms":total_ms})
        );
        Ok(())
    }

    fn bench_beep_variant(
        &self,
        round: u8,
        kernel: &str,
        blocks: usize,
        expected: &BeepReference,
        out: &mut Buf,
        mpe: impl Fn(&mut Buf) -> Result<()>,
    ) -> Result<f64> {
        const PADDED: u32 = 1 << 22;
        let (name, perms) = if round == 0 {
            ("beep_d0", 11)
        } else {
            ("beep_d1", 8)
        };
        let count = PADDED >> round;
        // D1 writes the low half only. The zero digest suffix is never overwritten.
        let words = ((4 * PADDED - 1) / 3 * 4) as usize;
        let mut arena = self.stream.alloc_zeros::<u64>(words)?;
        let hash = |values: &Buf, arena: &mut Buf| {
            launch!(self, name, grid(count), values, &self.keys, &mut *arena)?;
            self.tree(arena, PADDED)
        };
        let pos = hash(out, &mut arena)?;
        parity(
            name,
            &self.read(&arena, 0..expected.digests.len())?,
            &expected.digests,
        )?;
        let verify =
            |tree: &Buf| parity("BEEP root", &self.read(tree, pos..pos + 4)?, &expected.root);
        verify(&arena)?;
        self.time(
            &format!("5 D{round} {kernel} x{blocks}"),
            out.len(),
            "Mvalues/s",
            3,
            || mpe(out),
        )?;
        // Check both D1 variants against every CPU digest, but include only
        // the tree MPE in the two-commitment total.
        if kernel == "horner128" {
            return Ok(0.);
        }
        self.time(
            &format!("5b D{round} leaves + tree"),
            (count * perms + (PADDED - 1) / 3) as usize,
            "Mperms/s",
            3,
            || {
                hash(out, &mut arena)?;
                Ok(())
            },
        )?;
        let ms = self.time(
            &format!("5b D{round} MPE + leaves + tree"),
            count as usize,
            "Mleaves/s",
            3,
            || {
                mpe(out)?;
                hash(out, &mut arena)?;
                Ok(())
            },
        )?;
        verify(&arena)?;
        Ok(ms)
    }
}
