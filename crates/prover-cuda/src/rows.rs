//! Production row layouts and per-block AIR programs shared with the CPU simulator.
use crate::Result;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    accelerator::Job,
    air::{self, Arith, Row},
    fixed,
    layout::{COLS, INV, NEXT_COLS, PAIRS, sel, selectors_at_row},
    proof::{
        AUX_OPENINGS, MAIN_OPENINGS,
        late::{self, Air},
    },
};
use starkryoshka_zisk_verifier::Vadcop;
use std::collections::HashMap;

mod program;
use program::{Graph, Program, Value};

// One CUDA reduction block per mask. The final device round has
// exactly one block and returns one row per lane.
pub const BLOCK: usize = 256;
const _: () = assert!(BLOCK == starkryoshka_rvm::accelerator::TAIL);
const GENERIC_FLAGS: usize = MAIN_OPENINGS + AUX_OPENINGS;
// Vadcop fixed columns CONST through FIRST, including the spare flag.
const ZISK_FLAGS: std::ops::Range<usize> = 54..64;

pub struct Plan {
    pub height: usize,
    pub width: usize,
    pub base: Vec<u64>,
    pub constants: Vec<Ef>,
    pub code: Vec<[u64; 2]>,
    // One descriptor per block, concatenated in round order.
    pub blocks: Vec<[u64; 2]>,
    pub slots: usize,
}

fn trace(job: Job<'_>, mask: u64) -> Result<Program> {
    let graph = Graph::default();
    let mut a = &graph;
    let input = |i| graph.input(i);
    let flag = |start, i| {
        if mask & (1u64 << i) == 0 {
            Value::from(Ef::ZERO)
        } else {
            input(start + i)
        }
    };
    let result = match job {
        Job::Generic(layout, r, _) => {
            let row = Row::new(
                input,
                |i| input(COLS + i),
                |i| input(MAIN_OPENINGS + if i < 3 { i } else { i - INV + 3 }),
                |i| input(MAIN_OPENINGS + 3 + 3 * PAIRS + i),
            );
            let s = std::array::from_fn(|i| flag(MAIN_OPENINGS + AUX_OPENINGS, i));
            let relation = air::Relation {
                alpha: r.alpha.map(Value::from),
                beta: r.beta.map(Value::from),
                gamma: r.gamma.into(),
                public: r.public.into(),
                program: r.program.map(Value::from),
            };
            air::evaluate(layout, &mut a, &row, &s, &relation)
        }
        Job::Fixed(_, words, coins, alpha, weights) => {
            let zero = |_| Value::from(Ef::ZERO);
            let row = Row::new(input, |i| input(COLS + i), zero, zero);
            let s = std::array::from_fn(|i| flag(MAIN_OPENINGS, i));
            fixed::evaluate_with(&mut a, &row, &s, words, coins, alpha, weights)
        }
        Job::Late(_, r, _) => {
            let lookup = |bus: &late::Lookup| late::Lookup {
                powers: bus.powers.map(Value::from),
                gamma: bus.gamma.into(),
            };
            let p = &r.point;
            let relation = late::Relation {
                point: late::Point {
                    early: late::Early {
                        bus: lookup(&p.early.bus),
                        rho: p.early.rho.into(),
                    },
                    z: p.z.into(),
                    w: p.w.into(),
                    quotient: p.quotient.into(),
                },
                bus: lookup(&r.bus),
                alpha: r.alpha.into(),
                public: r.public.map(Value::from),
            };
            let rows = std::array::from_fn(|t| {
                std::array::from_fn(|i| {
                    if t == 0 && ZISK_FLAGS.contains(&i) {
                        flag(ZISK_FLAGS.start, i - ZISK_FLAGS.start)
                    } else {
                        input(t * MAIN_OPENINGS + i)
                    }
                })
            });
            Vadcop.evaluate(&mut a, &rows, &relation)
        }
    };
    graph.compile(result)
}

impl Plan {
    pub fn new(job: Job<'_>) -> Result<Option<Self>> {
        let (height, width, flags) = match job {
            Job::Generic(l, _, _) if matches!(l.row_log, 14 | 16) => (
                l.rows(),
                GENERIC_FLAGS + sel::COUNT,
                GENERIC_FLAGS..GENERIC_FLAGS + sel::COUNT,
            ),
            Job::Fixed(..) => {
                let width = MAIN_OPENINGS + fixed::at_row(0).len();
                (1 << fixed::LOG, width, MAIN_OPENINGS..width)
            }
            Job::Late(shape, _, tables)
                if shape == Vadcop.shape() && tables[0].len() == 1 << 22 =>
            {
                (1 << 16, 4 * MAIN_OPENINGS, ZISK_FLAGS)
            }
            _ => return Ok(None),
        };
        let base = columns(job, height, width)?;
        // OR masks over the full original support of a pair. Only a column
        // identically zero there can be dropped after any sequence of folds.
        let mut masks = vec![0u64; height / (2 * BLOCK)];
        for (bit, col) in flags.enumerate() {
            for (m, chunk) in masks
                .iter_mut()
                .zip(base[col * height..].as_chunks::<{ 2 * BLOCK }>().0.iter())
            {
                if chunk.iter().any(|&x| x != 0) {
                    *m |= 1 << bit;
                }
            }
        }
        let mut cache = HashMap::new();
        let mut code = Vec::new();
        let mut constants = Vec::new();
        let mut slots = 1;
        let mut blocks = Vec::new();
        while !masks.is_empty() {
            for &mask in &masks {
                let descriptor = match cache.get(&mask) {
                    Some(&d) => d,
                    None => {
                        let program = trace(job, mask)?;
                        slots = slots.max(program.slots);
                        let d = [
                            u64::from(u32::try_from(code.len())?)
                                | (u64::from(u32::try_from(program.code.len())?) << 32),
                            constants.len() as u64,
                        ];
                        code.extend(program.code);
                        constants.extend(program.constants);
                        cache.insert(mask, d);
                        d
                    }
                };
                blocks.push(descriptor);
            }
            masks = masks
                .as_chunks::<2>()
                .0
                .iter()
                .map(|v| v[0] | v[1])
                .collect();
        }
        Ok(Some(Self {
            height,
            width,
            base,
            constants,
            code,
            blocks,
            slots,
        }))
    }
}

fn columns<'a>(job: Job<'a>, h: usize, width: usize) -> Result<Vec<u64>> {
    use rayon::prelude::*;
    let mut cols = Vec::with_capacity(width);
    let mut main = |t: &'a [Fp]| -> Result<()> {
        if t.len() != COLS * h {
            return Err("row table length".into());
        }
        cols.extend(t.chunks_exact(h));
        cols.extend(t.chunks_exact(h).take(NEXT_COLS).map(|v| &v[1..]));
        Ok(())
    };
    match job {
        Job::Generic(_, _, [t, aux]) => {
            main(t)?;
            if aux.len() != h * COLS {
                return Err("auxiliary length".into());
            }
            cols.extend(aux[..3 * h].chunks_exact(h));
            cols.extend(aux[INV * h..(INV + 3 * PAIRS) * h].chunks_exact(h));
            cols.extend(aux[..3 * h].chunks_exact(h).map(|v| &v[1..]));
        }
        Job::Fixed(t, ..) => main(t)?,
        Job::Late(_, _, tables) => {
            for t in tables {
                main(t)?;
            }
        }
    }
    let mut base = vec![0; h * width];
    let (data, flags) = base.split_at_mut(h * cols.len());
    data.par_chunks_mut(h).zip(cols).for_each(|(dst, src)| {
        for (d, x) in dst.iter_mut().zip(src) {
            *d = x.as_u64();
        }
    });
    fn transpose<const N: usize>(dst: &mut [u64], h: usize, at: impl Fn(usize) -> [Ef; N]) {
        for i in 0..h {
            for (j, x) in at(i).iter().enumerate() {
                dst[j * h + i] = x.0[0].as_u64();
            }
        }
    }
    match job {
        Job::Generic(l, ..) => transpose(flags, h, |i| selectors_at_row(l, i)),
        Job::Fixed(..) => transpose(flags, h, fixed::at_row),
        Job::Late(..) => {}
    }
    Ok(base)
}

#[cfg(test)]
pub(crate) mod tests;
