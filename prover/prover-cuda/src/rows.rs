//! Production row layouts and per-block AIR programs shared with the CPU simulator.
use crate::Result;
use rayon::prelude::*;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_l1_verifier::{self as outer, layout as stage};
use starkryoshka_rvm::{
    accelerator::{Job, Machine},
    air::{self, Arith, Row},
    fixed,
    gkr_keccak::{BlueprintSchedule, GkrKeccakMembership},
    layout::{COLS, INV, NEXT_COLS, PAIRS, sel},
    leanpcs::{LeanPcsMembership, RateProfile},
    leanvm::LeanVm,
    proof::{
        AUX_OPENINGS, MAIN_OPENINGS,
        late::{self, Air},
    },
};
use starkryoshka_sp1_verifier::Shrink;
use starkryoshka_zisk_verifier::Vadcop;
use std::collections::HashMap;

pub(crate) mod lookup;
mod program;
use program::{Graph, Program, Value};

// One CUDA reduction block per mask. The final device round has
// exactly one block and returns one row per lane.
pub const BLOCK: usize = 256;
const _: () = assert!(BLOCK == starkryoshka_rvm::accelerator::TAIL);
const _: () = assert!(INV == 20 && MAIN_OPENINGS == 84 && AUX_OPENINGS == 42 && COLS == 64);
const GENERIC_FLAGS: usize = MAIN_OPENINGS + AUX_OPENINGS;
// Exact tags only. Both membership profiles use the same binary evaluator
// and selector columns as leanVM, but their column strides differ.
fn membership_air(shape: &[u8]) -> Option<LeanPcsMembership> {
    [RateProfile::Rate16, RateProfile::Rate4]
        .into_iter()
        .map(LeanPcsMembership)
        .find(|air| air.shape() == shape)
}

fn gkr_air(shape: &[u8]) -> Option<GkrKeccakMembership> {
    BlueprintSchedule::ALL
        .into_iter()
        .flat_map(|size| {
            [RateProfile::Rate16, RateProfile::Rate4].map(|rate| GkrKeccakMembership(rate, size))
        })
        .find(|air| air.shape() == shape)
}

fn binary_schedule(shape: &[u8]) -> Option<late::Schedule> {
    if shape == LeanVm.shape() {
        return Some(LeanVm.schedule());
    }
    if let Some(air) = gkr_air(shape) {
        return Some(air.schedule());
    }
    membership_air(shape).map(|air| air.schedule())
}

// Each mask covers the selectors in table zero, never its shifted copy.
fn flags(shape: &[u8]) -> Option<std::ops::Range<usize>> {
    if shape == Vadcop.shape() {
        Some(54..64)
    } else if shape == Shrink.shape() {
        Some(48..64)
    } else if binary_schedule(shape).is_some() {
        Some(40..64)
    } else {
        None
    }
}

// Use one traversal for symbolic numbering and binding fresh challenges.
fn generic<V>(r: &air::Relation<Ef>, mut f: impl FnMut(Ef) -> V) -> air::Relation<V> {
    air::Relation {
        alpha: r.alpha.map(&mut f),
        beta: r.beta.map(&mut f),
        gamma: f(r.gamma),
        public: f(r.public),
        program: r.program.map(f),
    }
}

fn dedicated<V>(r: &late::Relation, mut f: impl FnMut(Ef) -> V) -> late::Relation<V> {
    fn lookup<V>(bus: &late::Lookup, f: &mut impl FnMut(Ef) -> V) -> late::Lookup<V> {
        late::Lookup {
            powers: bus.powers.map(&mut *f),
            gamma: f(bus.gamma),
        }
    }
    let p = &r.point;
    late::Relation {
        point: late::Point {
            early: late::Early {
                bus: lookup(&p.early.bus, &mut f),
                rho: f(p.early.rho),
            },
            z: f(p.z),
            w: f(p.w),
            quotient: f(p.quotient),
        },
        bus: lookup(&r.bus, &mut f),
        alpha: f(r.alpha),
        public: r.public.map(f),
    }
}

#[derive(PartialEq, Eq, Debug)]
enum Kind {
    Outer,
    // The code of an aggregate also depends on where each later transcript
    // starts, one for two children and three for four. Masks do not show it.
    Generic(Machine),
    Fixed,
    Late(Vec<u8>),
}

#[derive(PartialEq, Eq)]
pub struct Key {
    kind: Kind,
    masks: Vec<u64>,
}

pub enum Base<'a> {
    Packed(Vec<u64>),
    // No host gather or duplicated next columns for dedicated tables.
    Tables([&'a [Fp]; 4]),
}

pub struct Inputs<'a> {
    pub height: usize,
    pub width: usize,
    pub base: Base<'a>,
    pub key: Key,
    pub params: Vec<Ef>,
}

pub struct Plan {
    pub constants: Vec<Ef>,
    pub code: Vec<[u64; 2]>,
    pub blocks: Vec<[u64; 2]>,
    pub slots: usize,
    pub wave: usize,
    bindings: Vec<(usize, usize)>,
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
        Job::Outer(_, roots, alpha) => {
            let mut bind = graph.parameters();
            let roots = roots.map(|r| r.map(|x| bind(Ef::from_base(x))));
            outer::evaluate_with(
                &std::array::from_fn(input),
                &std::array::from_fn(|i| input(COLS + i)),
                &std::array::from_fn(|i| input(COLS + stage::NEXT.len() + i)),
                &std::array::from_fn(|i| flag(stage::OPENINGS, i)),
                &roots,
                bind(alpha),
            )
        }
        Job::Generic(machine, r, _) => {
            let row = Row::new(
                input,
                |i| input(COLS + i),
                |i| input(MAIN_OPENINGS + if i < 3 { i } else { i - INV + 3 }),
                |i| input(MAIN_OPENINGS + 3 + 3 * PAIRS + i),
            );
            let s = std::array::from_fn(|i| flag(MAIN_OPENINGS + AUX_OPENINGS, i));
            let relation = generic(r, graph.parameters());
            machine.evaluate(&mut a, &row, &s, &relation)
        }
        Job::Fixed(_, words, coins, alpha, weights) => {
            let zero = |_| Value::from(Ef::ZERO);
            let row = Row::new(input, |i| input(COLS + i), zero, zero);
            let s = std::array::from_fn(|i| flag(MAIN_OPENINGS, i));
            fixed::evaluate_bound(
                &mut a,
                &row,
                &s,
                words,
                coins,
                alpha,
                weights,
                graph.parameters(),
            )
        }
        Job::Late(shape, r, _) => {
            let relation = dedicated(r, graph.parameters());
            let flags = flags(shape).ok_or("unknown dedicated AIR")?;
            let rows = std::array::from_fn(|t| {
                std::array::from_fn(|i| {
                    if t == 0 && flags.contains(&i) {
                        flag(flags.start, i - flags.start)
                    } else {
                        input(t * MAIN_OPENINGS + i)
                    }
                })
            });
            if shape == Shrink.shape() {
                Shrink.evaluate(&mut a, &rows, &relation)
            } else if let Some(air) = membership_air(shape) {
                air.evaluate(&mut a, &rows, &relation)
            } else if let Some(air) = gkr_air(shape) {
                air.evaluate(&mut a, &rows, &relation)
            } else if shape == LeanVm.shape() {
                LeanVm.evaluate(&mut a, &rows, &relation)
            } else {
                Vadcop.evaluate(&mut a, &rows, &relation)
            }
        }
    };
    // The 48-slot cap reduces SP1 traffic. On leanVM and generic
    // traces it duplicates long arithmetic chains. Keep the wave memory
    // budget fixed and shrink the wave to accommodate those live ranges.
    let budget = match job {
        Job::Generic(..) => MAX_SLOTS,
        Job::Late(shape, ..) if binary_schedule(shape).is_some() => MAX_SLOTS,
        _ => 48,
    };
    graph.compile(result, budget)
}

// Marks a block whose constraints need evaluation. Selectors use fewer bits.
// Folding ORs the masks of both halves, so a skipped block covers only padding.
const LIVE: u64 = 1 << 63;

// Whether the relation is zero on every row whose fixed and lookup columns are
// zero, for any main columns. Its value there is a low degree polynomial in
// the main openings, so one pseudorandom row decides. The final zerocheck
// evaluation would reject the proof if this were ever wrong.
fn vanishes_on_padding(shape: &[u8], r: &late::Relation) -> bool {
    let mut rows = [[Ef::ZERO; MAIN_OPENINGS]; 4];
    let mut x = r.alpha;
    for v in &mut rows[1] {
        x = x * x + r.point.z + Ef::ONE;
        *v = x;
    }
    let value = if let Some(air) = gkr_air(shape) {
        air.evaluate(&mut air::Native, &rows, r)
    } else if let Some(air) = membership_air(shape) {
        air.evaluate(&mut air::Native, &rows, r)
    } else if shape == LeanVm.shape() {
        LeanVm.evaluate(&mut air::Native, &rows, r)
    } else {
        return false;
    };
    value == Ef::ZERO
}

// The fixed table and any lookup table on the host are zero on this block and
// on the next row, which shifted columns read. Every compiled row sets a
// selector and device lookups clear the rows behind the last one.
fn is_padding(tables: &[&[Fp]; 4], height: usize, start: usize) -> bool {
    [0, 2, 3].iter().all(|&t| {
        tables[t].chunks_exact(height).all(|column| {
            let end = height.min(start + 2 * BLOCK + 1);
            column[start..end].iter().all(|&x| x == Fp::ZERO)
        })
    })
}

impl<'a> Inputs<'a> {
    pub fn new(job: Job<'a>) -> Result<Option<Self>> {
        Self::prepare(job, false)
    }

    pub fn prepare(job: Job<'a>, resident: bool) -> Result<Option<Self>> {
        let mut params = Vec::new();

        let (kind, height, width, flags) = match job {
            Job::Outer(_, roots, alpha) => {
                params.extend(roots.as_flattened().iter().copied().map(Ef::from_base));
                params.push(alpha);
                let width = stage::OPENINGS + stage::sel::COUNT;
                (Kind::Outer, stage::ROWS, width, stage::OPENINGS..width)
            }
            Job::Generic(m, r, _) if matches!(m.layout().row_log, 14 | 16) => {
                generic(r, |x| params.push(x));
                let width = GENERIC_FLAGS + sel::COUNT;
                let height = m.layout().rows();
                (Kind::Generic(*m), height, width, GENERIC_FLAGS..width)
            }
            Job::Fixed(_, words, coins, alpha, weights) => {
                let zero = |_| Ef::ZERO;
                let row = Row::new(zero, zero, zero, zero);
                fixed::evaluate_bound(
                    &mut air::Native,
                    &row,
                    &fixed::at_row(0),
                    words,
                    coins,
                    alpha,
                    weights,
                    |v| {
                        params.push(v);
                        v
                    },
                );
                let width = MAIN_OPENINGS + fixed::at_row(0).len();
                (Kind::Fixed, 1 << fixed::LOG, width, MAIN_OPENINGS..width)
            }
            Job::Late(shape, r, tables) => {
                let Some(flags) = flags(shape) else {
                    return Ok(None);
                };
                let schedule = if shape == Vadcop.shape() {
                    Vadcop.schedule()
                } else if let Some(schedule) = binary_schedule(shape) {
                    schedule
                } else {
                    Shrink.schedule()
                };
                let h = (1usize << schedule.log_degree) / COLS;
                if tables
                    .iter()
                    .enumerate()
                    .any(|(i, t)| t.len() != COLS * h && !(resident && i >= 2 && t.is_empty()))
                {
                    return Ok(None);
                }
                dedicated(r, |x| params.push(x));
                (Kind::Late(shape.to_vec()), h, 4 * MAIN_OPENINGS, flags)
            }
            _ => return Ok(None),
        };
        let compact = resident && matches!(job, Job::Generic(..));
        let flags = if compact { 0..sel::COUNT } else { flags };
        let base = match job {
            Job::Late(_, _, tables) => Base::Tables(tables),
            _ => Base::Packed(columns(
                job,
                height,
                if compact { sel::COUNT } else { width },
            )?),
        };
        let skip = match (job, &base) {
            (Job::Late(shape, r, _), Base::Tables(_)) => vanishes_on_padding(shape, r),
            _ => false,
        };
        // OR over the entire original support. Only identically zero
        // selectors may be elided after arbitrary folds.
        let mask = |i: usize| {
            let start = 2 * BLOCK * i;
            let active = |col: usize| {
                let at = col * height + start;
                let range = at..at + 2 * BLOCK;
                match &base {
                    Base::Tables(t) => t[0][range].iter().any(|&x| x != Fp::ZERO),
                    Base::Packed(v) => v[range].iter().any(|&x| x != 0),
                }
            };
            let bits = flags
                .clone()
                .enumerate()
                .filter(|&(_, col)| active(col))
                .fold(0, |bits, (bit, _)| bits | 1 << bit);
            match &base {
                Base::Tables(t) if skip && bits == 0 && is_padding(t, height, start) => 0,
                _ => bits | LIVE,
            }
        };
        let blocks = (0..height / (2 * BLOCK)).into_par_iter();
        let masks = blocks.with_min_len(8).map(mask).collect();
        Ok(Some(Self {
            height,
            width,
            base,
            key: Key { kind, masks },
            params,
        }))
    }
}

pub const WORK_BYTES: usize = 512 << 20;
// Bound each of the eight cached programs, even for adversarial mask
// diversity. Production bytecode fits in under 1 MiB per shape.
const PLAN_BYTES: usize = 16 << 20;
const MAX_SLOTS: usize = 80;

fn wave(height: usize, slots: usize) -> Option<usize> {
    // One block evaluates one sample of 256 pairs. Bound the *total*
    // number of live blocks across the nine samples, including round 0.
    if slots > MAX_SLOTS {
        return None;
    }
    let bytes = slots.checked_mul(BLOCK * 24)?;
    let blocks = WORK_BYTES.checked_div(bytes)?.min(9 * height / (2 * BLOCK));
    (blocks > 0).then_some(blocks)
}

impl Plan {
    pub fn scratch_words(&self) -> usize {
        self.wave * BLOCK * 3 * self.slots
    }

    pub fn bind(&self, params: &[Ef]) -> Vec<Ef> {
        let mut constants = self.constants.clone();
        for &(dst, src) in &self.bindings {
            constants[dst] = params[src];
        }
        constants
    }

    pub fn compile(job: Job<'_>, input: &Inputs<'_>) -> Result<Self> {
        Self::for_masks(job, input.height, input.key.masks.clone())
    }

    fn for_masks(job: Job<'_>, height: usize, mut masks: Vec<u64>) -> Result<Self> {
        let mut bindings = Vec::new();
        let mut cache = HashMap::new();
        let mut code = Vec::new();
        let mut constants = Vec::new();
        let mut slots = 1;
        let mut blocks = Vec::new();
        while !masks.is_empty() {
            for &mask in &masks {
                let descriptor = match cache.get(&mask) {
                    // An empty program evaluates to zero.
                    _ if mask == 0 => [0, 0],
                    Some(&d) => d,
                    None => {
                        let program = trace(job, mask)?;
                        slots = slots.max(program.slots);
                        let bytes = 16 * (code.len() + program.code.len())
                            + 24 * (constants.len() + program.constants.len());
                        if bytes > PLAN_BYTES {
                            return Err(format!(
                                "slots={slots} program_bytes={bytes} limit={PLAN_BYTES}"
                            )
                            .into());
                        }
                        let d = [
                            u64::from(u32::try_from(code.len())?)
                                | (u64::from(u32::try_from(program.code.len())?) << 32),
                            constants.len() as u64,
                        ];
                        bindings.extend(
                            program
                                .bindings
                                .iter()
                                .map(|&(dst, src)| (dst + constants.len(), src)),
                        );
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
        let wave = wave(height, slots).ok_or_else(|| {
            format!("slots={slots} limit={MAX_SLOTS} scratch_limit_bytes={WORK_BYTES}")
        })?;
        Ok(Self {
            constants,
            code,
            blocks,
            slots,
            wave,
            bindings,
        })
    }
}

fn columns<'a>(job: Job<'a>, h: usize, width: usize) -> Result<Vec<u64>> {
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
        Job::Generic(..) if width == sel::COUNT => {}
        Job::Generic(_, _, [t, aux]) => {
            main(t)?;
            if aux.len() != h * COLS {
                return Err("auxiliary length".into());
            }
            cols.extend(aux[..3 * h].chunks_exact(h));
            cols.extend(aux[INV * h..(INV + 3 * PAIRS) * h].chunks_exact(h));
            cols.extend(aux[..3 * h].chunks_exact(h).map(|v| &v[1..]));
        }
        Job::Outer(t, ..) => {
            if t.len() != stage::SIZE {
                return Err("outer table length".into());
            }
            cols.extend(t.chunks_exact(h));
            for (shift, lanes) in [(1, &stage::NEXT[..]), (3, &stage::SHIFT[..])] {
                cols.extend(lanes.iter().map(|&i| &t[i * h + shift..(i + 1) * h]));
            }
        }
        Job::Fixed(t, ..) => main(t)?,
        Job::Late(..) => unreachable!("dedicated inputs stay compact"),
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
        Job::Generic(m, ..) => transpose(flags, h, |i| m.selectors_at_row(i)),
        Job::Outer(..) => transpose(flags, h, |i| {
            stage::selectors().map(|ap| Ef::from_u64(u64::from(outer::contains(ap, i))))
        }),
        Job::Fixed(..) => transpose(flags, h, fixed::at_row),
        Job::Late(..) => {}
    }
    Ok(base)
}

#[cfg(test)]
pub(crate) mod tests;
