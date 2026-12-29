//! Decode the actual instruction stream and exercise the Rows interface at
//! production dimensions. Sparse weights keep the CPU check small while
//! hitting every block in every round, including the shifted last row.
use super::*;
use starkryoshka_rvm::{
    RvmError,
    accelerator::{Accelerator, Rows},
    air::Native,
    layout::Layout,
    poly::eq_table,
};

struct Simulation {
    plan: Plan,
    point: Vec<Ef>,
    offset: usize,
}

impl Simulation {
    fn at(&self, row: usize, weights: &[Ef]) -> Vec<Ef> {
        self.plan
            .base
            .chunks_exact(self.plan.height)
            .map(|col| {
                col[row * weights.len()..]
                    .iter()
                    .zip(weights)
                    .map(|(&x, &w)| w * Fp::from_u64(x))
                    .sum()
            })
            .collect()
    }
    fn run(&self, block: usize, line: &[Ef]) -> Ef {
        let [range, base] = self.plan.blocks[self.offset + block];
        let start = range as u32 as usize;
        let mut reg = vec![None; self.plan.slots];
        let mut last = Ef::ZERO;
        for &[lo, hi] in &self.plan.code[start..start + (range >> 32) as usize] {
            let get = |i: u16| match i {
                0x7fff => last,
                0x8000.. => self.plan.constants[base as usize + (i & 0x7fff) as usize],
                _ => reg[i as usize].expect("uninitialized temporary"),
            };
            let (a, b, c) = (
                get((lo >> 32) as u16),
                get((lo >> 48) as u16),
                get(hi as u16),
            );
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

impl Rows for Simulation {
    fn samples(&mut self, eq: &[Ef], skip: u16) -> std::result::Result<[Ef; 9], RvmError> {
        Ok(self.sums(eq, skip, |block, line| self.run(block, line)))
    }
    fn fold(&mut self, coin: Ef, tail: &mut [Ef]) -> std::result::Result<(), RvmError> {
        self.point.push(coin);
        self.offset += (self.plan.height >> self.point.len()) / BLOCK;
        if !tail.is_empty() {
            let weights = eq_table(&self.point);
            for (i, row) in tail.chunks_exact_mut(self.plan.width).enumerate() {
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
        Job::Late(_, r, _) => {
            Vadcop.evaluate(&mut Native, x.as_chunks::<84>().0.try_into().unwrap(), r)
        }
    }
}

fn check(job: Job<'_>, backend: Option<&dyn Accelerator>) -> Result<()> {
    let plan = Plan::new(job)?.ok_or("unsupported rows")?;
    let (h, w) = (plan.height, plan.width);
    let mut gpu = backend.map(|b| b.start(job).unwrap().unwrap());
    let mut sim = Simulation {
        plan,
        point: Vec::new(),
        offset: 0,
    };
    let mut n = h / 2;
    while n >= BLOCK {
        let mut eq = vec![Ef::ZERO; n];
        for (j, v) in eq.as_chunks_mut::<BLOCK>().0.iter_mut().enumerate() {
            v[0] = challenge(j);
            v[BLOCK - 1] = challenge(j + 7);
        }
        let skip = match job {
            Job::Fixed(..) => 0,
            Job::Late(..) if n == h / 2 => 3,
            _ => 1 << (sim.point.len() % 2),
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
    assert!(Plan::new(Job::Late(b"other", &r, tables))?.is_none());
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
    zisk(Some(gpu))
}
