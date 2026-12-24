//! Batched row constraints and the lookup bus, shared by prover and verifier.
//!
//! Blocks are disjoint, so at every row at most one chip has a nonzero
//! selector. All chips therefore share the same powers of `alpha`. The
//! lookup argument is active on every row and uses higher powers.
//!
//! Every constraint has degree at most [`super::layout::DEGREE`] in the row
//! variables, counting selectors and the row index.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]

use starkryoshka_circuit_dsl::stage_b::air::{
    external, full, internal, partial_key, sbox, triple, twiddle,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::Digest;

use crate::isa::{BranchMode, FOLD_LOG, NUM_OPCODES, Opcode, SyscallTag, rom_capacity};
use crate::layout::{
    BlockLayout, COLS, INV, NEXT_COLS, PAIRS, RAM_WIDTH, RANGE_WIDTH_LOG, ROM_WIDTH, SUM,
    Selectors, TERMS, TICKS, bus, cpu, fold, p2, ram, rom, sel, small, xfer,
};

/// Upper bound on the constraints of one chip.
pub const CHIP_CONSTRAINTS: usize = 64;
/// Constraints of the lookup argument.
pub const BUS_CONSTRAINTS: usize = PAIRS + 3;
/// Distinct powers of `alpha`.
pub const CONSTRAINTS: usize = CHIP_CONSTRAINTS + BUS_CONSTRAINTS;

/// First term of the elapsed time limbs.
const LIMBS: usize = 16;
/// First term of the chip interconnect.
const LINK: usize = 32;

/// Opened values at one point.
#[derive(Clone, Copy)]
pub struct Row {
    /// Columns fixed before the bus challenges.
    pub main: [Ef; COLS],
    /// Columns that depend on them.
    pub aux: [Ef; COLS],
    /// Leading `main` columns of the next row.
    pub next: [Ef; NEXT_COLS],
    /// Running sum of the next row.
    pub sum_next: Ef,
}

/// Challenges and public values of the constraint polynomial.
#[derive(Clone, Copy, Debug)]
pub struct Relation {
    layout: BlockLayout,
    alpha: Ef,
    gamma: Ef,
    /// Powers of `beta`.
    powers: [Ef; bus::WIDTH],
    /// Public side of the bus.
    public_sum: Ef,
    capacity: Digest,
    program: Digest,
}

impl Relation {
    /// Bind the statement. Fails only if a public tuple hits a pole.
    #[must_use]
    pub fn new(
        layout: BlockLayout,
        program: Digest,
        public: &[Fp],
        [beta, gamma]: [Ef; 2],
        alpha: Ef,
    ) -> Option<Self> {
        let mut powers = [Ef::ONE; bus::WIDTH];
        for i in 1..bus::WIDTH {
            powers[i] = powers[i - 1] * beta;
        }
        let mut relation = Self {
            layout,
            alpha,
            gamma,
            powers,
            public_sum: Ef::ZERO,
            capacity: rom_capacity(layout.n_instr),
            program,
        };
        // Each public word is read exactly once.
        for (i, &x) in public.iter().enumerate() {
            let t = relation.tuple(bus::PUB, &[Ef::from_base(small(i)), Ef::from_base(x)]);
            relation.public_sum += (gamma - t).inv()?;
        }
        Some(relation)
    }
    /// One flat tuple. Position `i` has weight `beta^i`, after the tag.
    fn tuple(&self, tag: u64, entries: &[Ef]) -> Ef {
        entries
            .iter()
            .zip(&self.powers[1..])
            .fold(Ef::from_u64(tag), |v, (&x, &b)| v + x * b)
    }
    fn memory(&self, address: Ef, value: [Ef; 3], time: Ef) -> Ef {
        self.tuple(bus::MEM, &[address, value[0], value[1], value[2], time])
    }
    /// Tuple of an identifier, a chunk number and a payload.
    fn chunk(&self, tag: u64, id: Ef, chunk: usize, payload: &[Ef]) -> Ef {
        payload.iter().zip(&self.powers[3..]).fold(
            self.tuple(tag, &[id, Ef::from_base(small(chunk))]),
            |v, (&x, &b)| v + x * b,
        )
    }
}

/// Numerators and denominators of one row.
pub struct Terms {
    /// Signed multiplicities.
    pub num: [Ef; TERMS],
    /// Shifted tuples.
    pub den: [Ef; TERMS],
}

impl Terms {
    /// Term `i` gains multiplicity `count` for `tuple` where `selector` is one.
    fn add(&mut self, i: usize, selector: Ef, count: Ef, tuple: Ef) {
        self.num[i] += count;
        self.den[i] -= selector * tuple;
    }
}

/// One memory access: remove the old tuple, insert the new one, and prove
/// that time advanced by a value of two limbs.
struct Access {
    address: Ef,
    old: [Ef; 3],
    new: [Ef; 3],
    before: Ef,
    high: Ef,
    now: Ef,
}

fn limbs(m: &[Ef; COLS], at: usize) -> [Ef; 3] {
    [m[at], m[at + 1], m[at + 2]]
}

/// Lookup terms of one row.
#[must_use]
#[expect(clippy::too_many_lines, reason = "one table of bus terms")]
pub fn terms(row: &Row, s: &Selectors, r: &Relation) -> Terms {
    let m = &row.main;
    let l = &r.layout;
    let mut t = Terms {
        num: [Ef::ZERO; TERMS],
        den: [r.gamma; TERMS],
    };
    let index = s[sel::INDEX];
    let limb = Fp::from_u64(1 << l.limb_bits());
    let access = |t: &mut Terms, k: usize, selector: Ef, count: Ef, a: &Access| {
        let old = r.memory(a.address, a.old, a.before);
        let new = r.memory(a.address, a.new, a.now);
        t.add(2 * k, selector, -count, old);
        t.add(2 * k + 1, selector, count, new);
        let low = a.now - a.before - Ef::ONE - a.high * limb;
        t.add(
            LIMBS + 2 * k,
            selector,
            count,
            r.tuple(bus::RANGE, &[a.high]),
        );
        t.add(
            LIMBS + 2 * k + 1,
            selector,
            count,
            r.tuple(bus::RANGE, &[low]),
        );
    };

    // Permutations send their input and output lanes.
    for (c, at) in [(0, p2::S_IN), (1, p2::S_IN + 8)] {
        let on = s[sel::P];
        if on != Ef::ZERO {
            t.add(
                LINK + c,
                on,
                on,
                r.chunk(bus::LANES, index, c, &m[at..at + 8]),
            );
        }
    }
    for (c, at) in [(2, p2::OUT), (3, p2::OUT + 8)] {
        let on = s[sel::P + 2];
        if on != Ef::ZERO {
            let id = index - Ef::TWO;
            t.add(
                LINK + c - 2,
                on,
                on,
                r.chunk(bus::LANES, id, c, &m[at..at + 8]),
            );
        }
    }

    // Folds send their values, parameters and result.
    let on = s[sel::F];
    if on != Ef::ZERO {
        for c in 0..2 {
            let at = fold::LEAF + 24 * c;
            t.add(
                LINK + c,
                on,
                on,
                r.chunk(bus::LEAF, index, c, &m[at..at + 24]),
            );
        }
        let mut params = [index; 17];
        params[1] = row.next[fold::XS];
        params[2..].copy_from_slice(&row.next[fold::COINS..fold::OUT + 3]);
        t.add(LINK + 2, on, on, r.tuple(bus::PARAMS, &params));
    }

    // Transfers. Rows of one call are consecutive, so the position gives
    // both the chunk and the identifier of the chip row it serves.
    let (rd, rs1, rs2, clock) = (m[xfer::RD], m[xfer::RS1], m[xfer::RS2], m[xfer::CLK]);
    let read_time = clock * Fp::from_u64(TICKS.into()) + Ef::from_u64(3);
    let write_time = read_time + Ef::ONE;
    let cell = |k: usize| xfer::CELLS + xfer::STRIDE * k;
    for j in 0..4 {
        let on = s[sel::XP + j];
        if on == Ef::ZERO {
            continue;
        }
        let write = j >= 2;
        let base = if write { rd } else { rs1 } + small(8 * (j % 2));
        let mut lanes = [Ef::ZERO; 8];
        for k in 0..xfer::WIDTH {
            let at = cell(k);
            let old = limbs(m, at + xfer::OLD);
            // Input cells hold base values, by a constraint on the old limbs.
            lanes[k] = if write { m[at + xfer::NEW] } else { old[0] };
            let a = Access {
                address: base + small(k),
                old,
                new: if write {
                    [lanes[k], Ef::ZERO, Ef::ZERO]
                } else {
                    old
                },
                before: m[at + xfer::TS],
                high: m[at + xfer::HI],
                now: if write { write_time } else { read_time },
            };
            access(&mut t, k, on, on, &a);
        }
        // Call `g` is served by the permutation starting at row `3g`.
        let id = (index - small(l.xp_start() + j)) * (Fp::from_u64(3) * Fp::HALF * Fp::HALF);
        t.add(LINK, on, -on, r.chunk(bus::LANES, id, j, &lanes));
        if j == 0 {
            let tag = Ef::from_u64(SyscallTag::Poseidon2.as_u64());
            let request = [tag, rd, rs1, Ef::ZERO, Ef::ZERO, clock];
            t.add(LINK + 1, on, -on, r.tuple(bus::SYS, &request));
        }
    }
    let third = Fp::from_u64(3).inv().unwrap_or(Fp::ZERO);
    for j in 0..3 {
        let on = s[sel::XF + j];
        if on == Ef::ZERO {
            continue;
        }
        // Call `g` is served by the fold starting at row `fold_start + 2g`.
        let id = (index - small(l.xf_start() + j)) * (Fp::TWO * third) + small(l.fold_start());
        let count = if j < 2 { xfer::WIDTH } else { 6 };
        for k in 0..count {
            let at = cell(k);
            let old = limbs(m, at + xfer::OLD);
            let write = j == 2 && k == 5;
            let a = Access {
                address: match (j, write) {
                    (2, true) => rd,
                    (2, false) => rs2 + small(k),
                    _ => rs1 + small(8 * j + k),
                },
                old,
                new: if write { limbs(m, xfer::FOLDED) } else { old },
                before: m[at + xfer::TS],
                high: m[at + xfer::HI],
                now: if write { write_time } else { read_time },
            };
            access(&mut t, k, on, on, &a);
        }
        if j < 2 {
            let mut values = [Ef::ZERO; 24];
            for k in 0..8 {
                values[3 * k..3 * k + 3].copy_from_slice(&limbs(m, cell(k) + xfer::OLD));
            }
            t.add(LINK, on, -on, r.chunk(bus::LEAF, id, j, &values));
        } else {
            let mut params = [id; 17];
            params[1] = m[cell(0) + xfer::OLD];
            for k in 0..4 {
                params[2 + 3 * k..5 + 3 * k].copy_from_slice(&limbs(m, cell(k + 1) + xfer::OLD));
            }
            params[14..].copy_from_slice(&limbs(m, xfer::FOLDED));
            t.add(LINK + 2, on, -on, r.tuple(bus::PARAMS, &params));
        }
        if j == 0 {
            let tag = Ef::from_u64(SyscallTag::CosetFold.as_u64());
            let request = [tag, rd, rs1, rs2, Ef::from_base(small(FOLD_LOG)), clock];
            t.add(LINK + 1, on, -on, r.tuple(bus::SYS, &request));
        }
    }

    // Instructions. The clock is the position in the block.
    let on = s[sel::CPU];
    if on != Ef::ZERO {
        let clock = index - small(l.cpu_start());
        let time = clock * Fp::from_u64(TICKS.into());
        let [a, b, c, old] = [cpu::A, cpu::B, cpu::C, cpu::OLD].map(|at| limbs(m, at));
        let load = m[cpu::OP + Opcode::LoadInd.index()];
        let store = m[cpu::OP + Opcode::StoreInd.index()];
        let writes = writes(m);
        let target = store * m[cpu::ADDR] + (Ef::ONE - store) * m[cpu::RD];
        for (k, (count, address, old, new)) in [
            (on, m[cpu::RS1], a, a),
            (on, m[cpu::RS2], b, b),
            (on * load, m[cpu::ADDR], c, c),
            (on * writes, target, old, c),
        ]
        .into_iter()
        .enumerate()
        {
            let x = Access {
                address,
                old,
                new,
                before: m[cpu::TS + k],
                high: m[cpu::HI + k],
                now: time + small(k + 1),
            };
            access(&mut t, k, on, count, &x);
        }
        let opcode: Ef = (0..NUM_OPCODES).map(|k| m[cpu::OP + k] * small(k)).sum();
        let mut fetch = [
            m[cpu::PC],
            opcode,
            m[cpu::RD],
            m[cpu::RS1],
            m[cpu::RS2],
            a[0],
            a[0],
            a[0],
        ];
        fetch[5..].copy_from_slice(&m[cpu::IMM..cpu::IMM + 3]);
        t.add(LINK, on, on, r.tuple(bus::ROM, &fetch));
        let request = [
            m[cpu::IMM],
            m[cpu::RD],
            m[cpu::RS1],
            m[cpu::RS2],
            m[cpu::IMM + 1],
            clock,
        ];
        t.add(
            LINK + 1,
            on,
            on * m[cpu::SYS_BUS],
            r.tuple(bus::SYS, &request),
        );
        let word = r.tuple(bus::PUB, &[m[cpu::IMM + 1], a[0]]);
        t.add(LINK + 2, on, on * m[cpu::SYS_PUB], word);
    }

    // RAM. Every address of the block is initialised to zero exactly once.
    let on = s[sel::RAM];
    if on != Ef::ZERO {
        let first = (index - small(l.ram_start())) * small(RAM_WIDTH);
        for k in 0..RAM_WIDTH {
            let at = ram::STRIDE * k;
            let address = first + small(k);
            let initial = r.memory(address, [Ef::ZERO; 3], Ef::ZERO);
            t.add(2 * k, on, on, initial);
            t.add(
                2 * k + 1,
                on,
                -on,
                r.memory(address, limbs(m, at), m[at + 3]),
            );
        }
    }

    // Range table.
    let on = s[sel::RANGE];
    if on != Ef::ZERO {
        let first = (index - small(l.range_start())) * small(1 << RANGE_WIDTH_LOG);
        for k in 0..1 << RANGE_WIDTH_LOG {
            t.add(k, on, -on * m[k], r.tuple(bus::RANGE, &[first + small(k)]));
        }
    }

    // Program. Its hash uses the permutations after the syscalls.
    let on = s[sel::ROM];
    if on != Ef::ZERO {
        let position = index - small(l.rom_start());
        for k in 0..ROM_WIDTH {
            let at = rom::WORDS + 7 * k;
            let mut entry = [position * small(ROM_WIDTH) + small(k); 8];
            entry[1..].copy_from_slice(&m[at..at + 7]);
            t.add(k, on, -on * m[rom::MULT + k], r.tuple(bus::ROM, &entry));
        }
        let first = position * small(6) + small(3 * l.n_sys);
        let mut input = [[Ef::ZERO; 16]; 2];
        input[0][..12].copy_from_slice(&m[rom::WORDS..rom::WORDS + 12]);
        input[0][12..].copy_from_slice(&m[rom::CAP..rom::CAP + 4]);
        input[1][..9].copy_from_slice(&m[rom::WORDS + 12..rom::WORDS + 21]);
        input[1][12..].copy_from_slice(&m[rom::MID + 12..rom::MID + 16]);
        for (p, output) in [rom::MID, rom::OUT].into_iter().enumerate() {
            let id = first + small(3 * p);
            for c in 0..4 {
                let lanes = if c < 2 {
                    &input[p][8 * c..8 * c + 8]
                } else {
                    &m[output + 8 * (c - 2)..output + 8 * (c - 1)]
                };
                t.add(
                    ROM_WIDTH + 4 * p + c,
                    on,
                    -on,
                    r.chunk(bus::LANES, id, c, lanes),
                );
            }
        }
    }
    t
}

/// One for the opcodes that write a result.
fn writes(m: &[Ef; COLS]) -> Ef {
    m[cpu::OP..cpu::OP + Opcode::BranchNe.index()]
        .iter()
        .copied()
        .sum()
}

/// Horner accumulator. `on` groups constraints under one selector.
struct Chip {
    alpha: Ef,
    total: Ef,
    #[cfg(test)]
    count: usize,
}
impl Chip {
    fn new(alpha: Ef) -> Self {
        Self {
            alpha,
            total: Ef::ZERO,
            #[cfg(test)]
            count: 0,
        }
    }
    fn on(&mut self, selector: Ef, constraints: &[Ef]) {
        let mut group = Ef::ZERO;
        let mut shift = Ef::ONE;
        for &e in constraints {
            group = group * self.alpha + e;
            shift *= self.alpha;
        }
        self.total = self.total * shift + selector * group;
        #[cfg(test)]
        {
            self.count += constraints.len();
        }
    }
}

fn permutation_first(row: &Row) -> [Ef; 64] {
    let m = &row.main;
    let mut s: [Ef; 16] = core::array::from_fn(|l| m[p2::S_IN + l]);
    external(&mut s);
    let mut out = [Ef::ZERO; 64];
    for r in 0..4 {
        let y = full(&s, r);
        for l in 0..16 {
            s[l] = if r < 3 {
                m[p2::F1 + 16 * r + l]
            } else {
                row.next[p2::F4 + l]
            };
            out[16 * r + l] = s[l] - y[l];
        }
    }
    out
}

fn permutation_second(row: &Row) -> [Ef; 54] {
    let m = &row.main;
    let mut out = [Ef::ZERO; 54];
    let mut s: [Ef; 16] = core::array::from_fn(|l| m[p2::F4 + l]);
    for j in 0..22 {
        let y = m[p2::PARTIAL + j];
        out[j] = y - sbox(s[0] + partial_key(j));
        s[0] = y;
        internal(&mut s);
    }
    let y = full(&s, 4);
    let z = full(&m[p2::F5..p2::F5 + 16], 5);
    for l in 0..16 {
        out[22 + l] = m[p2::F5 + l] - y[l];
        out[38 + l] = row.next[p2::F6 + l] - z[l];
    }
    out
}

fn permutation_third(row: &Row) -> [Ef; 32] {
    let m = &row.main;
    let y = full(&m[p2::F6..p2::F6 + 16], 6);
    let z = full(&m[p2::F7..p2::F7 + 16], 7);
    core::array::from_fn(|l| {
        if l < 16 {
            m[p2::F7 + l] - y[l]
        } else {
            m[p2::OUT + l - 16] - z[l - 16]
        }
    })
}

/// Two folds of four values, before normalisation.
fn fold4(v: [Ef; 4], x: [Ef; 2], r: [Ef; 2], twiddles: [Fp; 3]) -> Ef {
    let left = Ef::ONE - r[0];
    let right = r[0] * x[0];
    let a = left * (v[0] + v[2]) + right * twiddles[0] * (v[0] - v[2]);
    let b = left * (v[1] + v[3]) + right * twiddles[1] * (v[1] - v[3]);
    (Ef::ONE - r[1]) * (a + b) + r[1] * x[1] * twiddles[2] * (a - b)
}

/// Middle values and result of one coset fold.
pub(crate) fn coset_fold(
    leaf: &[Ef; 16],
    middle: Option<&[Ef; 4]>,
    x: &[Ef; 4],
    coins: &[Ef; 4],
) -> ([Ef; 4], Ef) {
    let w = |j| twiddle(FOLD_LOG, j);
    let first = core::array::from_fn(|g| {
        let v = core::array::from_fn(|j| leaf[g + 4 * j]);
        fold4(
            v,
            [x[0], x[1]],
            [coins[0], coins[1]],
            [w(g), w(g + 4), w(2 * g)],
        )
    });
    let last = fold4(
        *middle.unwrap_or(&first),
        [x[2], x[3]],
        [coins[2], coins[3]],
        [Fp::ONE, w(4), Fp::ONE],
    );
    (first, last * Fp::HALF.pow(FOLD_LOG as u64))
}

fn fold_rows(row: &Row) -> [Ef; 5] {
    let leaf = core::array::from_fn(|i| triple(&row.main[fold::LEAF + 3 * i..]));
    let middle: [Ef; 4] = core::array::from_fn(|i| triple(&row.main[fold::MID + 3 * i..]));
    let x = core::array::from_fn(|i| row.next[fold::XS + i]);
    let coins = core::array::from_fn(|i| triple(&row.next[fold::COINS + 3 * i..]));
    let (first, last) = coset_fold(&leaf, Some(&middle), &x, &coins);
    let mut out = [last - triple(&row.next[fold::OUT..]); 5];
    for g in 0..4 {
        out[g] = first[g] - middle[g];
    }
    out
}

fn instructions(chip: &mut Chip, row: &Row, s: &Selectors) {
    let m = &row.main;
    let on = s[sel::CPU];
    let inner = on - s[sel::CPU_LAST];
    let op: [Ef; NUM_OPCODES] = core::array::from_fn(|k| m[cpu::OP + k]);
    let is = |o: Opcode| op[o.index()];
    let flag = |f: Ef| f * (f - Ef::ONE);
    let [a, b, c, imm] = [cpu::A, cpu::B, cpu::C, cpu::IMM].map(|at| triple(&m[at..]));
    let (a0, b0, i0, mode) = (m[cpu::A], m[cpu::B], m[cpu::IMM], m[cpu::IMM + 1]);
    let (pc, next_pc) = (m[cpu::PC], m[cpu::NEXT_PC]);
    let step = next_pc - pc - Ef::ONE;

    // Exactly one opcode. The program lookup fixes it and the operands.
    let mut flags = [op.iter().copied().sum::<Ef>() - Ef::ONE; NUM_OPCODES + 1];
    for (f, &o) in flags.iter_mut().zip(&op) {
        *f = flag(o);
    }
    chip.on(on, &flags);

    // Results. Extension equations combine three base equations.
    let address = m[cpu::ADDR] - a0 - i0;
    chip.on(
        on,
        &[
            is(Opcode::AddEf) * (c - a - b - imm),
            is(Opcode::SubEf) * (c - a + b - imm),
            is(Opcode::MulEf) * (c - a * b),
            is(Opcode::AddFp) * (c - a0 - b0 - i0),
            is(Opcode::MulFp) * (c - a0 * b0),
            (is(Opcode::LoadInd) + is(Opcode::StoreInd)) * address,
            is(Opcode::StoreInd) * (c - b),
        ],
    );

    // Branches: conditional, assertion or jump.
    let branch = is(Opcode::BranchNe);
    let taken = m[cpu::TAKEN];
    let [two, one] = [Ef::TWO, Ef::ONE];
    let conditional = branch * (mode - one) * (mode - two) * Fp::HALF;
    let assertion = branch * mode * (two - mode);
    let jump = branch * mode * (mode - one) * Fp::HALF;
    let inverse = triple(&m[cpu::DIFF_INV..]);
    debug_assert_eq!(BranchMode::BranchNe as u8, 0);
    debug_assert_eq!(BranchMode::AssertEq as u8, 1);
    debug_assert_eq!(BranchMode::Jump as u8, 2);
    chip.on(
        on,
        &[
            branch * mode * (mode - one) * (mode - two),
            branch * flag(taken),
            assertion * (a - b),
            assertion * step,
            jump * (next_pc - i0),
            conditional * (one - taken) * (a - b),
            conditional * taken * ((a - b) * inverse - one),
            conditional * (next_pc - taken * i0 - (one - taken) * (pc + one)),
        ],
    );

    // System calls.
    let (public, halt, call) = (m[cpu::SYS_PUB], m[cpu::SYS_HALT], m[cpu::SYS_BUS]);
    let tag = |t: SyscallTag| i0 - Ef::from_u64(t.as_u64());
    chip.on(
        on,
        &[
            flag(public),
            flag(halt),
            flag(call),
            public + halt + call - is(Opcode::Syscall),
            public * tag(SyscallTag::PublicIo),
            public * (a - a0),
            halt * tag(SyscallTag::Halt),
            call * tag(SyscallTag::Poseidon2) * tag(SyscallTag::CosetFold),
        ],
    );

    // Control flow. Execution starts at zero and halts on the last row only.
    chip.on(
        inner,
        &[halt, (one - branch) * step, row.next[cpu::PC] - next_pc],
    );
    chip.on(s[sel::CPU_FIRST], &[pc]);
    chip.on(s[sel::CPU_LAST], &[halt - one]);
}

/// Contribution of every chip with a nonzero selector.
fn chips(row: &Row, s: &Selectors, r: &Relation, mut done: impl FnMut(&Chip)) -> Ef {
    let m = &row.main;
    let mut total = Ef::ZERO;
    let mut close = |chip: Chip| {
        done(&chip);
        total += chip.total;
    };
    let active = |i: usize, n: usize| s[i..i + n].iter().any(|&x| x != Ef::ZERO);
    if active(sel::P, 1) {
        let mut chip = Chip::new(r.alpha);
        chip.on(s[sel::P], &permutation_first(row));
        close(chip);
    }
    if active(sel::P + 1, 1) {
        let mut chip = Chip::new(r.alpha);
        chip.on(s[sel::P + 1], &permutation_second(row));
        close(chip);
    }
    if active(sel::P + 2, 1) {
        let mut chip = Chip::new(r.alpha);
        chip.on(s[sel::P + 2], &permutation_third(row));
        close(chip);
    }
    if active(sel::F, 1) {
        let mut chip = Chip::new(r.alpha);
        chip.on(s[sel::F], &fold_rows(row));
        close(chip);
    }
    if active(sel::F + 1, 1) {
        let mut chip = Chip::new(r.alpha);
        let x = |i: usize| m[fold::XS + i];
        chip.on(
            s[sel::F + 1],
            &core::array::from_fn::<_, 3, _>(|i| x(i + 1) - x(i).square()),
        );
        close(chip);
    }
    if active(sel::XP, 7) {
        let mut chip = Chip::new(r.alpha);
        // Rows of one call share the header.
        let carried =
            s[sel::XP..sel::XP + 3].iter().copied().sum::<Ef>() + s[sel::XF] + s[sel::XF + 1];
        let header: [Ef; xfer::HEADER] = core::array::from_fn(|i| row.next[i] - m[i]);
        chip.on(carried, &header);
        // Permutation inputs are base values.
        let old = |k: usize| xfer::CELLS + xfer::STRIDE * k + xfer::OLD;
        let base: [Ef; xfer::WIDTH] = core::array::from_fn(|k| triple(&m[old(k)..]) - m[old(k)]);
        chip.on(s[sel::XP] + s[sel::XP + 1], &base);
        // So is the inverse coset point.
        chip.on(s[sel::XF + 2], &base[..1]);
        close(chip);
    }
    if active(sel::CPU, 3) {
        let mut chip = Chip::new(r.alpha);
        instructions(&mut chip, row, s);
        close(chip);
    }
    if active(sel::ROM, 3) {
        let mut chip = Chip::new(r.alpha);
        let state: [Ef; 4] = core::array::from_fn(|i| m[rom::CAP + i] - r.capacity[i]);
        let chain: [Ef; 4] =
            core::array::from_fn(|i| row.next[rom::CAP + i] - m[rom::OUT + 12 + i]);
        let digest: [Ef; 4] = core::array::from_fn(|i| m[rom::OUT + i] - r.program[i]);
        chip.on(s[sel::ROM_FIRST], &state);
        chip.on(s[sel::ROM] - s[sel::ROM_LAST], &chain);
        chip.on(s[sel::ROM_LAST], &digest);
        close(chip);
    }
    total
}

/// Pairwise inverses and the running sum.
fn lookups(row: &Row, s: &Selectors, r: &Relation) -> Ef {
    let t = terms(row, s, r);
    let mut out = [Ef::ZERO; BUS_CONSTRAINTS];
    let mut delta = Ef::ZERO;
    for k in 0..PAIRS {
        let x = triple(&row.aux[INV + 3 * k..]);
        let ([n0, n1], [d0, d1]) = (
            [t.num[2 * k], t.num[2 * k + 1]],
            [t.den[2 * k], t.den[2 * k + 1]],
        );
        out[k] = x * d0 * d1 - n0 * d1 - n1 * d0;
        delta += x;
    }
    let sum = triple(&row.aux[SUM..]);
    let last = s[sel::LAST];
    out[PAIRS] = s[sel::FIRST] * sum;
    out[PAIRS + 1] = (Ef::ONE - last) * (row.sum_next - sum - delta);
    out[PAIRS + 2] = last * (sum + delta - r.public_sum);
    let mut acc = Chip::new(r.alpha);
    acc.on(Ef::ONE, &out);
    acc.total
}

/// Evaluate the batched constraints. The result is zero at every row of an
/// accepted trace.
#[must_use]
pub fn evaluate(row: &Row, s: &Selectors, r: &Relation) -> Ef {
    lookups(row, s, r) * r.alpha.pow(CHIP_CONSTRAINTS as u64) + chips(row, s, r, |_| {})
}

#[cfg(test)]
mod tests {
    use super::*;
    use starkryoshka_circuit_dsl::stage_b::air::fold as reference;

    fn value(i: usize) -> Ef {
        Ef([small(31 * i + 1), small(17 * i + 9), small(5 * i * i + 2)])
    }

    #[test]
    fn chips_fit_the_batching_budget() {
        let layout = BlockLayout {
            row_log: 8,
            n_sys: 1,
            n_fold: 1,
            n_cpu: 1,
            n_ram: 1,
            n_instr: 1,
        };
        let relation = Relation::new(layout, [Fp::ONE; 4], &[], [value(1), value(2)], value(3));
        let row = Row {
            main: core::array::from_fn(value),
            aux: core::array::from_fn(value),
            next: core::array::from_fn(value),
            sum_next: value(4),
        };
        let mut largest = 0;
        let mut seen = 0;
        if let Some(relation) = relation {
            let _ = chips(&row, &core::array::from_fn(value), &relation, |c| {
                largest = largest.max(c.count);
                seen += 1;
            });
        }
        assert_eq!((largest, seen), (CHIP_CONSTRAINTS, 8));
    }

    #[test]
    fn coset_fold_matches_whir() {
        let leaf: [Ef; 16] = core::array::from_fn(value);
        let coins: [Ef; 4] = core::array::from_fn(|i| value(i + 40));
        let mut x = [Ef::from_u64(19); 4];
        for i in 1..4 {
            x[i] = x[i - 1].square();
        }
        let mut work = leaf;
        assert_eq!(
            coset_fold(&leaf, None, &x, &coins).1,
            reference(&mut work, &x, &coins)
        );
    }
}
