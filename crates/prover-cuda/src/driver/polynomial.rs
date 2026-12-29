use super::*;
use rayon::prelude::*;
use starkryoshka_beep as beep;
use std::sync::OnceLock;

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
        let lde = |code: &mut Buf| -> Result<()> {
            launch!(self, "cosets", grid(total), &input, &p, &mut *code, &n)?;
            let mut size = n;
            while size > 1024 {
                launch!(
                    self,
                    "dif_global",
                    grid(total / 4),
                    &mut *code,
                    &tw,
                    &(size / 4)
                )?;
                size /= 4;
            }
            launch!(self, "dif_tile", grid(total / 4), code, &tw)
        };
        let hash = |code: &Buf, arena: &mut Buf| -> Result<usize> {
            launch!(
                self,
                "gather16",
                grid(leaves),
                code,
                &self.keys,
                &mut *arena,
                &log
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
        let pos = hash(&code, &mut arena)?;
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
            || {
                lde(&mut code)?;
                hash(&code, &mut arena)?;
                Ok(())
            },
        )?;
        parity("timed root", &self.read(&arena, pos..pos + 4)?, root)
    }

    pub(super) fn beep(&self) -> Result<()> {
        for (round, n, rows, blocks) in [(0, 4096, 128, 1024), (1, 128, 96, 16384)] {
            let plan = beep::EvaluationPlan::new(n)?;
            let polys: Vec<_> = input(n * rows).chunks_exact(n).map(<[_]>::to_vec).collect();
            let expected = OnceLock::new();
            beep::encode(round, n.ilog2(), &polys, |_, v, _: &mut [u8]| {
                expected
                    .set(v.iter().flat_map(|poly| lanes(poly)).collect::<Vec<_>>())
                    .map_err(|_| beep::Error::Params)
            })?;
            let expected = expected.into_inner().ok_or("missing CPU encode result")?;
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
                &[("tree4096", 256, 65536)]
            } else {
                &[("tree128", 64, 0), ("horner128", 128, 0)]
            };
            for &(name, threads, shared) in kernels {
                let horner = name == "horner128";
                let run = |out: &mut Buf, b: u32| {
                    let cfg = LaunchConfig {
                        grid_dim: (if horner { 24 } else { rows as u32 }, b, 1),
                        block_dim: (threads, 1, 1),
                        shared_mem_bytes: shared,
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
                parity(name, &self.read(&out, 0..n * rows)?, &expected)?;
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
                self.time(
                    &format!("5 D{round} {name} x{blocks}"),
                    blocks * n * rows,
                    "Mvalues/s",
                    3,
                    || run(&mut out, blocks as u32),
                )?;
            }
        }
        Ok(())
    }
}
