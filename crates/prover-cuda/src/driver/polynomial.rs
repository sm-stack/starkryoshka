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
        // This microbenchmark times the 64-column n26 kernel. Zero
        // extension preserves the leanVM polynomial on the same 2^28
        // domain and hence its 16-word leaves and committed root.
        let (mut coeff, root) = fixed()?;
        assert_eq!(coeff.len(), 1 << 25);
        coeff.resize(1 << 26, 0);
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
                    grid(total / 8),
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
            let tile_blocks = if round == 0 { 32 } else { blocks };
            let tiles = blocks / tile_blocks;
            let mut out = s.alloc_zeros::<u64>(tile_blocks * n * rows)?;
            let kernels: &[(&str, u32, u32)] = if round == 0 {
                &[("tree4096", 512, 1)]
            } else {
                &[("tree128", 128, 4), ("horner128", 128, 4)]
            };
            for &(name, threads, teams) in kernels {
                let horner = name == "horner128";
                let run = |out: &mut Buf, tile: usize| {
                    let size = stride * tile_blocks;
                    let spectra = tables.slice(tile * size..(tile + 1) * size);
                    let cfg = LaunchConfig {
                        // Adjacent CTAs reuse one point block's spectra across rows.
                        grid_dim: (rows as u32 / teams, tile_blocks as u32, 1),
                        block_dim: (threads, 1, 1),
                        shared_mem_bytes: 0,
                    };
                    if horner {
                        launch!(self, name, cfg, &spectra, &raw, out)
                    } else {
                        launch!(self, name, cfg, &spectra, &rev, &tw, out)
                    }
                };
                // Reset between competitors: an unwritten result must not
                // inherit the previous kernel's successful KAT.
                s.memset_zeros(&mut out)?;
                run(&mut out, 0)?;
                parity(name, &self.read(&out, 0..n * rows)?, &expected.first_block)?;
                run(&mut out, tiles - 1)?;
                // Check a distant block too, independently of tree spectra.
                let at = out.len() - n;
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
                let label = format!("5 D{round} {name} x{blocks}");
                total_ms +=
                    self.bench_beep_variant(round, &label, horner, &expected, &mut out, run)?;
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
        label: &str,
        horner: bool,
        expected: &BeepReference,
        out: &mut Buf,
        mpe: impl Fn(&mut Buf, usize) -> Result<()>,
    ) -> Result<f64> {
        const PADDED: u32 = 1 << 22;
        let (name, perms, rows) = if round == 0 {
            ("beep_d0", 11, 128)
        } else {
            ("beep_d1", 8, 96)
        };
        let count = PADDED >> round;
        let tile_len = out.len() / rows;
        let tiles = count as usize / tile_len;
        let s = &self.stream;
        let words = ((4 * PADDED - 1) / 3 * 4) as usize;
        // D1 writes the low half only. The zero digest suffix stays untouched.
        let mut arena = s.alloc_zeros::<u64>(words)?;
        let hash = |stream: &Arc<CudaStream>, values: &Buf, arena: &mut Buf, tile: usize| {
            let mut dst = arena.slice_mut(4 * tile * tile_len..4 * (tile + 1) * tile_len);
            launch_on!(
                self,
                stream,
                name,
                grid(tile_len as u32),
                values,
                &self.keys,
                &mut dst
            )
        };
        let verify = |tree: &Buf| {
            parity(
                name,
                &self.read(tree, 0..expected.digests.len())?,
                &expected.digests,
            )?;
            parity(
                "BEEP root",
                &self.read(tree, words - 4..words)?,
                &expected.root,
            )
        };
        for tile in 0..tiles {
            mpe(out, tile)?;
            hash(s, out, &mut arena, tile)?;
        }
        self.tree(&mut arena, PADDED)?;
        verify(&arena)?;
        self.time(label, out.len() * tiles, "Mvalues/s", 3, || {
            for tile in 0..tiles {
                mpe(out, tile)?;
            }
            Ok(())
        })?;
        if horner {
            return Ok(0.);
        }

        // Event pairs isolate real tile hashes from the MPE needed to
        // regenerate their inputs. The last interval includes all parents.
        let flags = Some(sys::CUevent_flags::CU_EVENT_DEFAULT);
        let mut spans = Vec::new();
        let serial = self.time(
            &format!("5b D{round} serial commit"),
            count as usize,
            "Mleaves/s",
            3,
            || {
                for tile in 0..tiles {
                    mpe(out, tile)?;
                    let start = s.record_event(flags)?;
                    hash(s, out, &mut arena, tile)?;
                    if tile + 1 == tiles {
                        self.tree(&mut arena, PADDED)?;
                    }
                    spans.push((start, s.record_event(flags)?));
                }
                Ok(())
            },
        )?;
        verify(&arena)?;
        let mut ms = 0.;
        for (start, end) in spans {
            ms += f64::from(start.elapsed_ms(&end)?) / 3.;
        }
        let ops = count * perms + (PADDED - 1) / 3;
        let rate = f64::from(ops) / (ms * 1e3);
        let bench = format!("5b D{round} leaves + tree");
        eprintln!("{bench:<32} {ms:10.4} {:>10} {rate:12.3} Mperms/s", "-");
        println!(
            "{}",
            json!({"bench":bench,"kat":"pass","repetitions":3,"gpu_ms":ms,
            "operations":ops,"rate":rate,"unit":"Mperms/s","tiles":tiles})
        );
        if tiles == 1 {
            return Ok(serial);
        }

        // The producer writes alternate allocations on the default stream.
        // Cudarc records a write event per allocation for the consumer, and
        // a read event before the producer can reuse that allocation.
        let consumer = s.fork()?;
        let mut other = s.alloc_zeros::<u64>(out.len())?;
        let pipeline = |arena: &mut Buf, first: &mut Buf, second: &mut Buf| -> Result<()> {
            for tile in 0..tiles {
                let buf = if tile % 2 == 0 {
                    &mut *first
                } else {
                    &mut *second
                };
                mpe(buf, tile)?;
                hash(&consumer, buf, arena, tile)?;
            }
            s.join(&consumer)?;
            self.tree(arena, PADDED)?;
            Ok(())
        };
        s.memset_zeros(&mut arena)?;
        pipeline(&mut arena, out, &mut other)?;
        verify(&arena)?;
        let overlapped = self.time(
            "5b D0 pipelined commit",
            count as usize,
            "Mleaves/s",
            3,
            || pipeline(&mut arena, out, &mut other),
        )?;
        verify(&arena)?;
        Ok(overlapped)
    }
}
