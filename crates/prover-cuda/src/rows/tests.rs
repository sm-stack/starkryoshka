//! Decode the actual instruction stream and exercise the Rows interface at
//! production dimensions. Sparse weights keep the CPU check small while
//! exercising wave boundaries, padding and the shifted last row.
use super::*;
use starkryoshka_rvm::{
    RvmError,
    accelerator::{Accelerator, Rows},
    air::Native,
    layout::Layout,
    poly::eq_table,
};

struct Simulation<'a> {
    base: Base<'a>,
    height: usize,
    width: usize,
    plan: Plan,
    point: Vec<Ef>,
    offset: usize,
}

impl<'a> Simulation<'a> {
    fn new(job: Job<'a>) -> Result<Self> {
        let input = Inputs::new(job)?.ok_or("unsupported rows")?;
        let mut plan = Plan::compile(job, &input)?;
        plan.constants = plan.bind(&input.params);
        assert!(plan.scratch_words() * 8 <= WORK_BYTES);
        eprintln!(
            "rows={} slots={} wave={} scratch={} code={}",
            input.height,
            plan.slots,
            plan.wave,
            plan.scratch_words() * 8,
            plan.code.len()
        );
        Ok(Self {
            base: input.base,
            height: input.height,
            width: input.width,
            plan,
            point: Vec::new(),
            offset: 0,
        })
    }

    fn at(&self, row: usize, weights: &[Ef]) -> Vec<Ef> {
        let h = self.height;
        let start = row * weights.len();
        (0..self.width)
            .map(|col| {
                let mut v = Ef::ZERO;
                for (i, &w) in weights.iter().enumerate() {
                    let x = match &self.base {
                        Base::Packed(data) => Fp::from_u64(data[col * h + start + i]),
                        Base::Tables(t) => {
                            let lane = col % MAIN_OPENINGS;
                            let r = start + i + lane / COLS;
                            if r == h {
                                Fp::ZERO
                            } else {
                                t[col / MAIN_OPENINGS][lane % COLS * h + r]
                            }
                        }
                    };
                    v += w * x;
                }
                v
            })
            .collect()
    }
    fn sums(&self, eq: &[Ef], skip: u16, eval: impl Fn(usize, &[Ef]) -> Ef) -> [Ef; 9] {
        let weights = eq_table(&self.point);
        let mut out = [Ef::ZERO; 9];
        for (i, &weight) in eq.iter().enumerate().filter(|(_, w)| **w != Ef::ZERO) {
            let mut a = self.at(2 * i, &weights);
            let mut step = self.at(2 * i + 1, &weights);
            for (d, &x) in step.iter_mut().zip(&a) {
                *d -= x;
            }
            for (t, v) in out.iter_mut().enumerate() {
                if skip & (1 << t) == 0 {
                    *v += weight * eval(i / BLOCK, &a);
                }
                for (x, &d) in a.iter_mut().zip(&step) {
                    *x += d;
                }
            }
        }
        out
    }
}

impl Plan {
    fn run(&self, block: usize, line: &[Ef]) -> Ef {
        let [range, base] = self.blocks[block];
        let start = range as u32 as usize;
        let mut reg = vec![None; self.slots];
        let mut last = Ef::ZERO;
        let mut previous = Ef::ZERO;
        for &[lo, hi] in &self.code[start..start + (range >> 32) as usize] {
            let get = |i: u16| match i {
                0x7fff => last,
                0x7ffe => previous,
                0x8000.. => self.constants[base as usize + (i & 0x7fff) as usize],
                _ => reg[i as usize].expect("uninitialized temporary"),
            };
            let (a, b, c) = (
                get((lo >> 32) as u16),
                get((lo >> 48) as u16),
                get(hi as u16),
            );
            previous = last;
            last = match lo as u16 {
                1 => a + b,
                2 => a - b,
                3 => a * b.0[0] + c,
                4 => a * b + c,
                5 => (a + b.0[0]).pow(7),
                6 => a,
                col => line[(col - 16) as usize],
            };
            let dst = (lo >> 16) as u16;
            if dst != 0x7fff {
                reg[dst as usize] = Some(last);
            }
        }
        last
    }
}

impl Rows for Simulation<'_> {
    fn samples(&mut self, eq: &[Ef], skip: u16) -> std::result::Result<[Ef; 9], RvmError> {
        Ok(self.sums(eq, skip, |block, line| {
            self.plan.run(self.offset + block, line)
        }))
    }
    fn fold(&mut self, coin: Ef, tail: &mut [Ef]) -> std::result::Result<(), RvmError> {
        self.point.push(coin);
        self.offset += (self.height >> self.point.len()) / BLOCK;
        if !tail.is_empty() {
            let weights = eq_table(&self.point);
            for (i, row) in tail.chunks_exact_mut(self.width).enumerate() {
                row.copy_from_slice(&self.at(i, &weights));
            }
        }
        Ok(())
    }
}

fn native(job: Job<'_>, x: &[Ef]) -> Ef {
    let main = |i| x[i];
    let next = |i| x[COLS + i];
    match job {
        Job::Generic(l, r, _) => {
            let row = Row {
                main: std::array::from_fn(main),
                next: std::array::from_fn(next),
                sum: x[84..87].try_into().unwrap(),
                pairs: std::array::from_fn(|i| std::array::from_fn(|k| x[87 + 3 * i + k])),
                sum_next: x[123..126].try_into().unwrap(),
            };
            air::evaluate(l, &mut Native, &row, x[126..].try_into().unwrap(), r)
        }
        Job::Fixed(_, words, coins, alpha, w) => {
            let row = Row::new(main, next, |_| Ef::ZERO, |_| Ef::ZERO);
            fixed::evaluate_with(
                &mut Native,
                &row,
                x[84..].try_into().unwrap(),
                words,
                coins,
                alpha,
                w,
            )
        }
        Job::Late(shape, r, _) => {
            let rows = x.as_chunks::<84>().0.try_into().unwrap();
            if shape == Shrink.shape() {
                Shrink.evaluate(&mut Native, rows, r)
            } else if shape == CaseA.shape() {
                CaseA.evaluate(&mut Native, rows, r)
            } else {
                Vadcop.evaluate(&mut Native, rows, r)
            }
        }
    }
}

fn check(job: Job<'_>, backend: Option<&dyn Accelerator>) -> Result<()> {
    let mut sim = Simulation::new(job)?;
    let (h, w) = (sim.height, sim.width);
    let mut gpu = backend.map(|b| b.start(job).unwrap().unwrap());
    let mut n = h / 2;
    while n >= BLOCK {
        let mut eq = vec![Ef::ZERO; n];
        for (j, v) in eq.as_chunks_mut::<BLOCK>().0.iter_mut().enumerate() {
            // For both large AIRs sample both sides of wave boundaries and the final
            // block. Keep the release check linear in the number of rows.
            if h >= 1 << 19
                && (j + 1) * BLOCK != n
                && !j.is_multiple_of(sim.plan.wave)
                && !(j + 1).is_multiple_of(sim.plan.wave)
            {
                continue;
            }
            v[0] = challenge(j);
            v[BLOCK - 1] = challenge(j + 7);
        }
        let skip = match job {
            Job::Fixed(..) => 0,
            Job::Late(..) if n == h / 2 => 3,
            _ => {
                // The host supplies v1 via division unless rho vanishes,
                // when it supplies v0 directly from the incoming claim.
                let rho = if sim.point.len().is_multiple_of(2) {
                    Ef::ZERO
                } else {
                    challenge(n)
                };
                1 << usize::from(rho != Ef::ZERO)
            }
        };
        let want = sim.sums(&eq, skip, |_, line| native(job, line));
        assert_eq!(sim.samples(&eq, skip)?, want, "height {h}, pairs {n}");
        let coin = challenge(n);
        let mut tail = vec![Ef::ZERO; if n == BLOCK { n * w } else { 0 }];
        sim.fold(coin, &mut tail)?;
        if let Some(gpu) = &mut gpu {
            assert_eq!(gpu.samples(&eq, skip)?, want);
            let mut got = vec![Ef::ZERO; tail.len()];
            gpu.fold(coin, &mut got)?;
            assert_eq!(got, tail);
        }
        if n == BLOCK {
            assert_eq!(sim.offset, sim.plan.blocks.len());
            let main = match job {
                Job::Generic(_, _, [m, _]) | Job::Fixed(m, ..) | Job::Late(_, _, [m, ..]) => m,
            };
            for i in [0, BLOCK - 1] {
                let mut shifted: Vec<_> = (i * h / BLOCK..(i + 1) * h / BLOCK)
                    .map(|j| {
                        if j + 1 == h {
                            Ef::ZERO
                        } else {
                            Ef::from_base(main[j + 1])
                        }
                    })
                    .collect();
                for &r in &sim.point {
                    shifted = shifted
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .map(|&[x, y]| x + r * (y - x))
                        .collect();
                }
                assert_eq!(tail[i * w + COLS], shifted[0]);
            }
        }
        n /= 2;
    }
    Ok(())
}

fn challenge(i: usize) -> Ef {
    let i = i as u64 + 1;
    Ef([Fp::from_u64(i + 9), Fp::from_u64(i * i + 1), Fp::MINUS_ONE])
}

fn generic(backend: Option<&dyn Accelerator>) -> Result<()> {
    let r = air::Relation {
        alpha: std::array::from_fn(challenge),
        beta: std::array::from_fn(challenge),
        gamma: challenge(17),
        public: challenge(23),
        program: std::array::from_fn(challenge),
    };
    for row_log in [14, 16] {
        let layout = Layout {
            row_log,
            ..Layout::SHRINK_N20
        };
        let table = crate::reference::input(COLS << row_log);
        check(Job::Generic(&layout, &r, [&table, &table]), backend)?;
    }
    Ok(())
}
fn fixed_rows(backend: Option<&dyn Accelerator>) -> Result<()> {
    let table = crate::reference::input(COLS << 13);
    let w = air::Batch {
        num: std::array::from_fn(challenge),
        den: std::array::from_fn(|i| challenge(i + 24)),
        rest: challenge(53),
    };
    check(
        Job::Fixed(
            &table,
            &[Fp::TWO; 9],
            [challenge(3), challenge(4)],
            challenge(5),
            &w,
        ),
        backend,
    )
}
fn zisk(backend: Option<&dyn Accelerator>) -> Result<()> {
    let lookup = || late::Lookup {
        powers: std::array::from_fn(challenge),
        gamma: challenge(13),
    };
    let r = late::Relation {
        point: late::Point {
            early: late::Early {
                bus: lookup(),
                rho: challenge(9),
            },
            z: challenge(7),
            w: challenge(2),
            quotient: challenge(8),
        },
        bus: lookup(),
        alpha: challenge(11),
        public: std::array::from_fn(challenge),
    };
    let table = crate::reference::input(1 << 22);
    let mut fixed = table.clone();
    for i in 0..1 << 16 {
        for flag in 54..64 {
            fixed[(flag << 16) + i] = Fp::from_u64(u64::from(flag == 54 + (i / 512) % 10));
        }
    }
    let tables = [fixed.as_slice(), &table, &table, &table];
    assert!(Inputs::new(Job::Late(b"other", &r, tables))?.is_none());
    check(Job::Late(Vadcop.shape(), &r, tables), backend)
}

#[test]
fn generic_bridge_and_shrink() -> Result<()> {
    generic(None)
}
#[test]
fn fixed_n19() -> Result<()> {
    fixed_rows(None)
}
#[test]
fn vadcop_n22() -> Result<()> {
    zisk(None)
}

#[cfg(feature = "cuda")]
pub(crate) fn device() -> Result<()> {
    let gpu = starkryoshka_rvm::accelerator::ACCELERATOR
        .get()
        .unwrap()
        .as_ref();
    generic(Some(gpu))?;
    fixed_rows(Some(gpu))?;
    zisk(Some(gpu))?;
    production(Some(gpu))
}

fn relation() -> late::Relation {
    let bus = |i| late::Lookup {
        powers: std::array::from_fn(|j| challenge(i).pow(j as u64)),
        gamma: challenge(i + 1),
    };
    late::Relation {
        point: late::Point {
            early: late::Early {
                bus: bus(1),
                rho: challenge(3),
            },
            z: challenge(4),
            w: challenge(5),
            quotient: Ef::ZERO,
        },
        bus: bus(6),
        alpha: challenge(8),
        public: [Ef::ZERO; 9],
    }
}

#[test]
fn n26_masked_lines() -> Result<()> {
    assert_eq!(wave(1 << 20, usize::MAX), None);
    assert_eq!(wave(1 << 20, MAX_SLOTS + 1), None);
    assert_eq!(wave(1 << 20, 0), None);
    for (shape, height) in [(Shrink.shape(), 1 << 20), (CaseA.shape(), 1 << 19)] {
        let mut r = relation();
        let flags = flags(shape).unwrap();
        let all = (1 << flags.len()) - 1;
        for mask in [0, 1, 0x101, all] {
            let job = Job::Late(shape, &r, [&[]; 4]);
            let mut plan = Plan::for_masks(job, height, vec![mask])?;
            assert!(plan.scratch_words() * 8 <= WORK_BYTES);
            // Reuse the same bytecode across different transcripts.
            for rho in [challenge(33), Ef::ZERO] {
                r.point.early.rho = rho;
                r.alpha = challenge(7) + rho;
                let mut params = Vec::new();
                dedicated(&r, |x| params.push(x));
                plan.constants = plan.bind(&params);
                let at = |i| {
                    if flags.contains(&i) && mask & (1 << (i - flags.start)) == 0 {
                        Ef::ZERO
                    } else {
                        challenge(i)
                    }
                };
                for t in 0..9 {
                    let line: Vec<_> = (0..4 * MAIN_OPENINGS)
                        .map(|i| at(i) * (rho + Ef::from_u64(t)))
                        .collect();
                    assert_eq!(
                        plan.run(0, &line),
                        native(Job::Late(shape, &r, [&[]; 4]), &line)
                    );
                }
            }
        }
    }
    Ok(())
}

fn production(backend: Option<&dyn Accelerator>) -> Result<()> {
    use late::Prover;
    use starkryoshka_leanvm_verifier::{sponge, vectors};
    use starkryoshka_rvm::{leanvm::Execution, proof::lanes};
    use starkryoshka_sp1_verifier as sp1;
    let run = |shape: &'static [u8], exec: &dyn Prover, hash: [u8; 32]| -> Result<()> {
        let mut r = relation();
        r.public[5..].copy_from_slice(&lanes(&hash).map(Ef::from_base));
        let p = &mut r.point;
        let q = exec.quotient(&p.early)?;
        let (z, w) = (p.z, p.w);
        let eval = |v: &[Ef], stride| {
            v.chunks_exact(stride).rev().fold(Ef::ZERO, |a, row| {
                a * w + row.iter().rev().fold(Ef::ZERO, |b, &x| b * z + x)
            })
        };
        p.quotient = eval(&q[..189], 63) * (z.pow(64) + z.pow(4) + z.pow(3) + z + Ef::ONE)
            + eval(&q[189..], 127) * (w.pow(3) + w + Ef::ONE);
        let (base, one) = exec.prepare()?;
        let one = match one {
            Some(v) => v,
            None => exec.first(&base, p)?,
        };
        let two = exec.second(&base, p, &one, &r.bus)?;
        let tables = [base.columns[0].as_slice(), &base.columns[1], &one, &two];
        let job = Job::Late(shape, &r, tables);
        // Exercise every distinct production selector support plus padding.
        let sim = Simulation::new(job)?;
        assert_eq!(
            sim.height,
            if shape == CaseA.shape() {
                1 << 19
            } else {
                1 << 20
            }
        );
        let mut seen = std::collections::HashSet::new();
        for (block, &descriptor) in sim.plan.blocks[..sim.height / (2 * BLOCK)]
            .iter()
            .enumerate()
        {
            if !seen.insert(descriptor) {
                continue;
            }
            let i = 2 * block * BLOCK;
            let left = sim.at(i, &[Ef::ONE]);
            let mut step = sim.at(i + 1, &[Ef::ONE]);
            assert_eq!(native(job, &left), Ef::ZERO);
            assert_eq!(native(job, &step), Ef::ZERO);
            for (d, &x) in step.iter_mut().zip(&left) {
                *d -= x;
            }
            // Compare the direct bytecode to SP1's optimized path as
            // well as Native, including its pole and gate recurrences.
            let delta: &late::Openings = step.as_chunks().0.try_into().unwrap();
            for omit in [2, 0, 1] {
                let mut line = left.clone();
                let mut at: late::Openings = left.as_chunks().0.try_into().unwrap();
                let expected = if shape == Shrink.shape() {
                    Shrink.samples(&mut Native, &mut at, delta, &r, omit)
                } else {
                    CaseA.samples(&mut Native, &mut at, delta, &r, omit)
                };
                for (t, value) in expected.into_iter().enumerate() {
                    let skipped = if omit == 2 { t < 2 } else { t == omit };
                    if !skipped {
                        let direct = native(job, &line);
                        assert_eq!(sim.plan.run(block, &line), direct);
                        assert_eq!(value, direct);
                    }
                    for (v, &d) in line.iter_mut().zip(&step) {
                        *v += d;
                    }
                }
            }
        }
        drop(sim);
        check(job, backend)
    };
    let exec = sp1::Execution::new(
        sp1::PROGRAM,
        include_bytes!("../../../sp1-verifier/fixtures/shrink.words"),
    )?;
    run(Shrink.shape(), &exec, exec.hash())?;
    let (head, opening) = vectors::OPENING.split_first_chunk().unwrap();
    let exec = Execution::new(
        vectors::PROOF,
        &vectors::claims().unwrap(),
        *vectors::GUEST_IV,
        sponge::digest(head).unwrap(),
        opening,
    )?;
    run(CaseA.shape(), &exec, exec.pvh)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "builds four real tables per AIR, run in release"
)]
fn n26_production() -> Result<()> {
    production(None)
}

// The fixed machine packs its own copy, so the session can outlive Job.
pub(crate) fn fixed_session(job: Job<'_>) -> Result<Box<dyn Rows>> {
    let sim = Simulation::new(job)?;
    let Base::Packed(data) = sim.base else {
        return Err("expected packed rows".into());
    };
    Ok(Box::new(Simulation {
        base: Base::Packed(data),
        ..sim
    }))
}
