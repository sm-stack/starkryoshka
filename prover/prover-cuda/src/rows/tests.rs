//! Decode the actual instruction stream and exercise the Rows interface at
//! production dimensions. Sparse weights keep the CPU check small while
//! exercising wave boundaries, padding and the shifted last row.
use super::*;
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_rvm::{
    RvmError,
    accelerator::{Accelerator, Rows},
    aggregate::{Aggregate, Aggregate4},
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
        assert!(plan.slots <= MAX_SLOTS);
        eprintln!(
            "{} rows={} slots={} wave={} scratch={} code={}",
            match &input.key.kind {
                Kind::Late(s) => String::from_utf8_lossy(s).into_owned(),
                other => format!("{other:?}"),
            },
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
        self.interpret(block, line, false)
    }
    fn interpret(&self, block: usize, line: &[Ef], round_zero: bool) -> Ef {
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
            let mask = if round_zero { hi >> 16 } else { 0 };
            for (i, v) in [a, b, c].iter().enumerate() {
                if mask & (1 << i) != 0 {
                    assert_eq!(v.0[1..], [Fp::ZERO; 2]);
                }
            }
            previous = last;
            let op = lo as u16;
            last = if mask == 7 && op < 16 {
                let (x, y, z) = (a.0[0], b.0[0], c.0[0]);
                Ef::from_base(match op {
                    1 => x + y,
                    2 => x - y,
                    3 | 4 => x * y + z,
                    5 => (x + y).pow(7),
                    6 => x,
                    _ => unreachable!(),
                })
            } else {
                match op {
                    1 => a + b,
                    2 => a - b,
                    3 => a * b.0[0] + c,
                    4 if mask & 3 == 0 => a * b + c,
                    5 => (a + b.0[0]).pow(7),
                    6 => a,
                    4 if mask & 1 != 0 => b * a.0[0] + c,
                    4 if mask & 2 != 0 => a * b.0[0] + c,
                    col => line[(col - 16) as usize],
                }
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
            self.plan
                .interpret(self.offset + block, line, self.point.is_empty())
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
        Job::Outer(_, roots, alpha) => outer::evaluate_with(
            &std::array::from_fn(main),
            &std::array::from_fn(next),
            &std::array::from_fn(|i| x[COLS + stage::NEXT.len() + i]),
            x[stage::OPENINGS..].try_into().unwrap(),
            &roots.map(|r| r.map(Ef::from_base)),
            alpha,
        ),
        Job::Generic(m, r, _) => {
            let row = Row {
                main: std::array::from_fn(main),
                next: std::array::from_fn(next),
                sum: x[84..87].try_into().unwrap(),
                pairs: std::array::from_fn(|i| std::array::from_fn(|k| x[87 + 3 * i + k])),
                sum_next: x[123..126].try_into().unwrap(),
            };
            m.evaluate(&mut Native, &row, x[126..].try_into().unwrap(), r)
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
            } else if let Some(air) = gkr_air(shape) {
                air.evaluate(&mut Native, rows, r)
            } else if shape == LeanVm.shape() {
                LeanVm.evaluate(&mut Native, rows, r)
            } else if let Some(air) = membership_air(shape) {
                air.evaluate(&mut Native, rows, r)
            } else {
                Vadcop.evaluate(&mut Native, rows, r)
            }
        }
    }
}

fn check(job: Job<'_>, backend: Option<&dyn Accelerator>) -> Result<()> {
    check_rows(job, backend, None)
}

fn check_rows(
    job: Job<'_>,
    backend: Option<&dyn Accelerator>,
    binary_dimensions: Option<(usize, usize)>,
) -> Result<()> {
    let mut sim = Simulation::new(job)?;
    let (h, w) = (sim.height, sim.width);
    if let Some((rows, cells)) = binary_dimensions {
        let Job::Late(shape, ..) = job else {
            unreachable!()
        };
        assert_eq!(h * COLS, 1 << binary_schedule(shape).unwrap().log_degree);
        if shape == LeanVm.shape() {
            assert_eq!((h, rows), (1 << 19, 432_978));
        } else if let Some(air) = gkr_air(shape) {
            assert_eq!(air.1, BlueprintSchedule::N25);
            let expected = match air.0 {
                RateProfile::Rate16 => 306_810,
                RateProfile::Rate4 => 334_014,
            };
            assert_eq!((h, rows), (1 << 19, expected));
        } else if shape == LeanPcsMembership(RateProfile::Rate16).shape() {
            assert_eq!((h, rows), (1 << 19, 358_790));
        } else {
            assert_eq!(shape, LeanPcsMembership(RateProfile::Rate4).shape());
            assert_eq!(h, 1 << 20);
        }
        assert!(cells > 0 && cells <= rows);
    }
    let mut gpu = if let Some(backend) = backend {
        // Test the production path, including the direct base pointers. Drop
        // the tree handles before sampling to check session ownership.
        #[cfg(feature = "cuda")]
        let (handles, job) = {
            use starkryoshka_whir::accelerator::{ACCELERATOR, Table};
            let (tables, log) = match &job {
                Job::Generic(m, _, t) => (&t[..], if m.layout().row_log == 14 { 28 } else { 26 }),
                Job::Late(shape, _, t) => (&t[..], if *shape == Vadcop.shape() { 24 } else { 28 }),
                _ => (&[][..], 0),
            };
            let mut trees = Vec::new();
            for &t in tables {
                trees.push(
                    ACCELERATOR
                        .get()
                        .unwrap()
                        .commit(Table::Base(t), log)?
                        .ok_or("missing base tree")?,
                );
            }
            // Compare the two device-generated commitments with the CPU
            // witnesses, then start the row session without either host table.
            if let (Some((rows, cells)), Job::Late(shape, r, [fixed, main, ..])) =
                (binary_dimensions, job)
            {
                use starkryoshka_rvm::accelerator::Lookup;
                assert!(binary_schedule(shape).is_some());
                assert_eq!(log, 28);
                let expected = [trees[2].root(), trees[3].root()];
                trees.truncate(2);
                let jobs = [
                    Lookup::First(fixed, rows, cells, &r.point),
                    Lookup::Second(shape, rows, &r.point, &r.bus),
                ];
                for (lookup, root) in jobs.into_iter().zip(expected) {
                    let inputs = trees.iter().map(|tree| tree.as_ref()).collect::<Vec<_>>();
                    let witness = backend
                        .lookup(lookup, &inputs)?
                        .ok_or("binary lookup declined")?;
                    let tree = witness.commit(log)?;
                    assert_eq!(tree.root(), root);
                    trees.push(tree);
                }
                (trees, Job::Late(shape, r, [fixed, main, &[], &[]]))
            } else {
                (trees, job)
            }
        };
        #[cfg(feature = "cuda")]
        let session = backend.committed(
            job,
            &handles.iter().map(|h| Some(h.as_ref())).collect::<Vec<_>>(),
        )?;
        #[cfg(not(feature = "cuda"))]
        let session = backend.start(job)?;
        Some(session.ok_or("row backend declined")?)
    } else {
        None
    };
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
                Job::Generic(_, _, [m, _])
                | Job::Outer(m, ..)
                | Job::Fixed(m, ..)
                | Job::Late(_, _, [m, ..]) => m,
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
        let machine = Machine::Generic(Layout {
            row_log,
            ..Layout::SHRINK_N20
        });
        let table = crate::reference::input(COLS << row_log);
        let mut aux = table.clone();
        aux.reverse();
        let job = Job::Generic(&machine, &r, [&table, &aux]);
        let full = Inputs::new(job)?.unwrap();
        let compact = Inputs::prepare(job, true)?.unwrap();
        assert!(full.key == compact.key);
        let (Base::Packed(all), Base::Packed(flags)) = (full.base, compact.base) else {
            unreachable!()
        };
        assert_eq!(&all[GENERIC_FLAGS << row_log..], flags);
        check(job, backend)?;
    }
    Ok(())
}

/// The machine that verifies the pinned children, under fresh challenges.
struct Joined<M> {
    trace: starkryoshka_rvm::witness::Trace<M>,
    relation: air::Relation<Ef>,
    aux: Vec<Fp>,
}
fn joined<const K: usize, M: air::Air>(
    order: [usize; K],
    key: starkryoshka_rvm::Key<M>,
    aggregate: impl FnOnce(
        [starkryoshka_rvm::aggregate::Child<'_>; K],
    ) -> std::result::Result<
        (PublicInputs, starkryoshka_rvm::aggregate::Machine<M>),
        RvmError,
    >,
) -> Result<Joined<M>> {
    use starkryoshka_rvm::{aggregate, proof::public_words, recursion::ProofReader, witness};
    let pinned = crate::stages::pinned_children()?;
    let children = order.map(|i| &pinned[i]).map(|c| aggregate::Child {
        program: c.program,
        public: c.public,
        proof: ProofReader::new(&c.proof),
    });
    let (public, machine) = aggregate(children)?;
    let trace = machine.trace();
    assert_eq!(trace.layout, key.layout);
    assert_eq!(trace.program, key.program);
    let relation = air::Relation::new(
        &mut Native,
        &trace.layout,
        air::lift(trace.program),
        &public_words(public).map(Ef::from_base),
        [challenge(31), challenge(32)],
        challenge(33),
        |_, x| x.inv(),
    )
    .ok_or("relation")?;
    let aux = witness::auxiliary(&trace, &relation).ok_or("pole")?;
    // The native AIR accepts every row, the last one with the bus balance.
    assert!(witness::violations(&trace, &aux, &relation).is_empty());
    Ok(Joined {
        trace,
        relation,
        aux,
    })
}

/// The later transcripts of both production aggregates, in the compiled program.
fn aggregate_rows(backend: Option<&dyn Accelerator>) -> Result<()> {
    use starkryoshka_rvm::aggregate::{aggregate, aggregate4};
    let two = joined([0, 1], Aggregate::KEY, aggregate)?;
    let air = two.trace.layout;
    let moved = Aggregate {
        restart: air.restart + 1,
        ..air
    };
    let machines = [air, moved].map(Machine::Aggregate);
    restart_rows(backend, two, machines, &[201], &[2936, 3539])?;

    // These leaves are not admitted for four children. The rows do not care.
    let four = joined([0, 1, 1, 0], Aggregate4::KEY, aggregate4)?;
    let air = four.trace.layout;
    let [second, third, fourth] = air.restarts;
    let moved = Aggregate4 {
        restarts: [second, third, fourth + 1],
        ..air
    };
    let machines = [air, moved].map(Machine::Aggregate4);
    restart_rows(
        backend,
        four,
        machines,
        &[201, 402, 603],
        &[5807, 6410, 7013, 7616],
    )
}

/// Only `restarts` tells a machine from the generic one of the same layout. The
/// second machine has its last restart a block later. `ends` are the rows that
/// end the program hash and the transcripts before each restart.
fn restart_rows<M: air::Air>(
    backend: Option<&dyn Accelerator>,
    joined: Joined<M>,
    [machine, moved]: [Machine; 2],
    restarts: &[usize],
    ends: &[usize],
) -> Result<()> {
    let Joined {
        trace,
        relation: r,
        aux,
    } = joined;
    let layout = *machine.layout();
    let blocks = std::iter::once(&0).chain(restarts);
    assert!(
        blocks
            .map(|b| 3 * (layout.hash + b) + 2)
            .eq(ends.iter().copied())
    );
    let turns = &ends[1..];
    let turn = turns[turns.len() - 1];
    let job = Job::Generic(&machine, &r, [&trace.main, &aux]);
    let sim = Simulation::new(job)?;
    let last = layout.hash + layout.transcript;

    // Real rows vanish in both evaluators, and lines through two of them agree
    // outside the trace too. This covers all marked rows, their neighbours and
    // one pair of every block of 512 rows.
    let marked = ends.iter().flat_map(|end| end - 3..=end + 3);
    let blocks = (0..sim.height).step_by(2 * BLOCK);
    for row in marked.chain(3 * last - 2..3 * last + 2).chain(blocks) {
        let pair = row & !1;
        let mut line = sim.at(pair, &[Ef::ONE]);
        let step = sim.at(pair + 1, &[Ef::ONE]);
        let step: Vec<_> = step.iter().zip(&line).map(|(&b, &a)| b - a).collect();
        for t in 0..9 {
            let want = native(job, &line);
            assert_eq!(sim.plan.interpret(pair / (2 * BLOCK), &line, true), want);
            assert!(t > 1 || want == Ef::ZERO, "row {}", pair + t);
            for (x, &d) in line.iter_mut().zip(&step) {
                *x += d;
            }
        }
    }

    // Change one opening at a time. The compiled program rejects what the
    // native AIR rejects. The capacity of the next block is free nowhere: at
    // the restart it is the one of an empty transcript.
    let flags = |m: &Machine, row| m.selectors_at_row(row);
    let line_of = |m: &Machine, row: usize| {
        let mut line = sim.at(row, &[Ef::ONE]);
        line[GENERIC_FLAGS..].copy_from_slice(&flags(m, row));
        line
    };
    let near: Vec<_> = std::iter::once(ends[0])
        .chain(turns.iter().flat_map(|turn| [turn - 3, *turn, turn + 3]))
        .collect();
    for &row in &near {
        let line = line_of(&machine, row);
        let mut caught = 0;
        for i in 0..GENERIC_FLAGS {
            let mut line = line.clone();
            line[i] += Ef::ONE;
            let want = native(job, &line);
            assert_eq!(sim.plan.run(row / (2 * BLOCK), &line), want, "{row} {i}");
            caught += usize::from(want != Ef::ZERO);
        }
        assert!(caught > 0, "row {row}");
    }

    // The generic machine and one that restarts a block later have the same
    // tables. Neither accepts this witness, and neither may reuse the program.
    let input = Inputs::prepare(job, true)?.ok_or("rows")?;
    for (other, rows) in [
        (Machine::Generic(layout), turns.to_vec()),
        (moved, vec![turn, turn + 3]),
    ] {
        let job = Job::Generic(&other, &r, [&trace.main, &aux]);
        let theirs = Inputs::prepare(job, true)?.ok_or("rows")?;
        assert!(theirs.key != input.key);
        if other == moved {
            assert_eq!(theirs.key.masks, input.key.masks);
        }
        let mut plan = Plan::compile(job, &theirs)?;
        plan.constants = plan.bind(&theirs.params);
        for &row in &near {
            let line = line_of(&other, row);
            let value = native(job, &line);
            assert_eq!(value != Ef::ZERO, rows.contains(&row), "{other:?} {row}");
            assert_eq!(plan.run(row / (2 * BLOCK), &line), value);
        }
        // The bytecode of the right machine would miss the moved restart.
        let line = line_of(&moved, turn + 3);
        if other == moved {
            let block = (turn + 3) / (2 * BLOCK);
            assert_ne!(sim.plan.run(block, &line), plan.run(block, &line));
        }
    }
    drop(sim);

    // The device derives the lookup table from its own copy of the first tree.
    #[cfg(feature = "cuda")]
    if let Some(backend) = backend {
        use starkryoshka_rvm::accelerator::Lookup;
        use starkryoshka_whir::accelerator::{ACCELERATOR, Table};
        let device = ACCELERATOR.get().unwrap();
        let commit =
            |table| -> Result<_> { Ok(device.commit(Table::Base(table), 26)?.ok_or("base tree")?) };
        let main = commit(&trace.main)?;
        let witness = backend.lookup(Lookup::Auxiliary(&machine, &r), &[main.as_ref()])?;
        let tree = witness.ok_or("aggregate lookup declined")?.commit(26)?;
        assert_eq!(tree.root(), commit(&aux)?.root());
    }
    check(job, backend)
}
#[test]
fn aggregate_restart_matches_the_native_air() -> Result<()> {
    aggregate_rows(None)
}

pub(crate) fn outer_rows(backend: Option<&dyn Accelerator>) -> Result<()> {
    let table = crate::reference::input(stage::SIZE);
    check(
        Job::Outer(&table, &[[Fp::TWO; 4], [Fp::ONE; 4]], challenge(7)),
        backend,
    )
}
#[test]
fn outer_n17() -> Result<()> {
    outer_rows(None)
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
fn rebind_fixed_plan() -> Result<()> {
    let table = crate::reference::input(COLS << 13);
    let mut shared: Option<(Key, Plan)> = None;
    for x in [Ef::ZERO, challenge(17)] {
        let w = air::Batch {
            num: std::array::from_fn(|i| challenge(i) + x),
            den: std::array::from_fn(|i| challenge(i + 24) * x),
            rest: x,
        };
        let words = [x.0[0]; 9];
        let job = Job::Fixed(&table, &words, [x, x * x], x, &w);
        let input = Inputs::new(job)?.unwrap();
        if let Some((key, _)) = &shared {
            assert!(key == &input.key);
        } else {
            let plan = Plan::compile(job, &input)?;
            shared = Some((input.key, plan));
        }
        let (_, plan) = shared.as_mut().unwrap();
        plan.constants = plan.bind(&input.params);
        let line: Vec<_> = (0..input.width).map(challenge).collect();
        assert_eq!(plan.run(plan.blocks.len() - 1, &line), native(job, &line));
    }
    Ok(())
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
    aggregate_rows(Some(gpu))?;
    fixed_rows(Some(gpu))?;
    outer_rows(Some(gpu))?;
    zisk(Some(gpu))?;
    production(Some(gpu))?;
    gkr_production(Some(gpu))?;
    membership_production(Some(gpu))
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

fn gkr(rate: RateProfile, size: BlueprintSchedule) -> &'static [u8] {
    GkrKeccakMembership(rate, size).shape()
}

// Selectors, sums and constraints of a skipped block all have to be zero, and
// the first live row must keep both blocks that read it.
#[test]
fn padding_blocks_run_no_code() -> Result<()> {
    const ROWS: usize = 5 * BLOCK;
    let mut r = relation();
    for shape in [
        gkr(RateProfile::Rate4, BlueprintSchedule::N26),
        gkr(RateProfile::Rate16, BlueprintSchedule::N25),
        LeanPcsMembership(RateProfile::Rate4).shape(),
        LeanVm.shape(),
    ] {
        let h = (1 << binary_schedule(shape).ok_or("binary shape")?.log_degree) / COLS;
        let zero = vec![Fp::ZERO; COLS * h];
        let mut fixed = zero.clone();
        fixed[40 * h..][..ROWS].fill(Fp::ONE);
        let masks = |fixed: &[Fp]| -> Result<_> {
            let job = Job::Late(shape, &r, [fixed, &zero, &[], &[]]);
            let input = Inputs::prepare(job, true)?.ok_or("rows")?;
            Ok(input.key.masks)
        };
        let live = masks(&fixed)?;
        assert_eq!(live.len(), h / (2 * BLOCK));
        assert_eq!(live[..3], [1 | LIVE; 3]);
        assert!(live[3..].iter().all(|&m| m == 0));
        // A lone multiplicity in the first row of block 7 also reaches block 6.
        fixed[17 * h + 7 * 2 * BLOCK] = Fp::ONE;
        let live = masks(&fixed)?;
        for (i, &m) in live.iter().enumerate().skip(3) {
            assert_eq!(m, if i == 6 || i == 7 { LIVE } else { 0 }, "block {i}");
        }
        let plan = Plan::for_masks(Job::Late(shape, &r, [&[]; 4]), h, live)?;
        assert_eq!(plan.blocks[3..6], [[0, 0]; 3]);
        assert_eq!(plan.interpret(4, &[], false), Ef::ZERO);
        // Every skipped row satisfies the relation for any main columns.
        let mut line = vec![Ef::ZERO; 4 * MAIN_OPENINGS];
        for (i, v) in line[MAIN_OPENINGS..2 * MAIN_OPENINGS]
            .iter_mut()
            .enumerate()
        {
            *v = challenge(i);
        }
        assert_eq!(native(Job::Late(shape, &r, [&[]; 4]), &line), Ef::ZERO);
    }
    r.alpha = Ef::ZERO;
    assert!(!vanishes_on_padding(Vadcop.shape(), &r));
    Ok(())
}

#[test]
fn n25_n26_masked_lines() -> Result<()> {
    assert_eq!(wave(1 << 20, usize::MAX), None);
    assert_eq!(wave(1 << 20, MAX_SLOTS + 1), None);
    assert_eq!(wave(1 << 20, 0), None);
    for (shape, height) in [
        (Shrink.shape(), 1 << 20),
        (LeanVm.shape(), 1 << 19),
        (gkr(RateProfile::Rate16, BlueprintSchedule::N25), 1 << 19),
        (gkr(RateProfile::Rate4, BlueprintSchedule::N25), 1 << 19),
        (gkr(RateProfile::Rate16, BlueprintSchedule::N26), 1 << 20),
        (gkr(RateProfile::Rate4, BlueprintSchedule::N26), 1 << 20),
        (LeanPcsMembership(RateProfile::Rate16).shape(), 1 << 19),
        (LeanPcsMembership(RateProfile::Rate4).shape(), 1 << 20),
    ] {
        let mut r = relation();
        let flags = flags(shape).unwrap();
        let all = (1 << flags.len()) - 1;
        assert_eq!(vanishes_on_padding(shape, &r), shape != Shrink.shape());
        for mask in [0, 1, 0x101, all].map(|mask| mask | LIVE) {
            let job = Job::Late(shape, &r, [&[]; 4]);
            let mut plan = Plan::for_masks(job, height, vec![mask])?;
            assert!(plan.scratch_words() * 8 <= WORK_BYTES);
            assert!(plan.slots <= MAX_SLOTS);
            if mask == all | LIVE {
                eprintln!(
                    "{} all selectors slots={} code={}",
                    String::from_utf8_lossy(shape),
                    plan.slots,
                    plan.code.len()
                );
            }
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

fn production_rows(
    shape: &'static [u8],
    exec: &dyn late::Prover,
    hash: [u8; 32],
    backend: Option<&dyn Accelerator>,
) -> Result<()> {
    use starkryoshka_rvm::proof::lanes;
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
    if gkr_air(shape).is_some() || membership_air(shape).is_some() {
        crate::mock::leanpcs_openings(binary_schedule(shape).unwrap(), tables)?;
    }
    lookup::tests::compare(shape, tables, &r, base.rows, exec.cell_count())?;
    let job = Job::Late(shape, &r, tables);
    // GPU lookups leave no host coefficients for the generated tables.
    let first_host = if binary_schedule(shape).is_some() {
        &[][..]
    } else {
        tables[2]
    };
    let resident = Job::Late(shape, &r, [tables[0], tables[1], first_host, &[]]);
    let input = Inputs::prepare(resident, true)?.ok_or("resident rows declined")?;
    assert!(input.key == Inputs::new(job)?.unwrap().key);
    assert!(Inputs::new(resident)?.is_none());
    // Exercise every distinct production selector support plus padding.
    let sim = Simulation::new(job)?;
    assert_eq!(
        sim.height,
        (1 << binary_schedule(shape)
            .unwrap_or_else(|| Shrink.schedule())
            .log_degree)
            / COLS
    );
    if let Some(air) = membership_air(shape) {
        let expected = match air.0 {
            RateProfile::Rate16 => (80, 44_006),
            RateProfile::Rate4 => (80, 49_431),
        };
        // These counts include the code of an all-zero selector mask, which
        // padding no longer needs.
        let idle = Plan::for_masks(job, sim.height, vec![LIVE])?.code.len();
        assert_eq!((sim.plan.slots, sim.plan.code.len() + idle), expected);
        eprintln!("{air:?} active rows={}", base.rows);
    }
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
            } else if let Some(air) = membership_air(shape) {
                air.samples(&mut Native, &mut at, delta, &r, omit)
            } else {
                LeanVm.samples(&mut Native, &mut at, delta, &r, omit)
            };
            for (t, value) in expected.into_iter().enumerate() {
                let skipped = if omit == 2 { t < 2 } else { t == omit };
                if !skipped {
                    let direct = native(job, &line);
                    assert_eq!(sim.plan.interpret(block, &line, true), direct);
                    assert_eq!(value, direct);
                }
                for (v, &d) in line.iter_mut().zip(&step) {
                    *v += d;
                }
            }
        }
    }
    drop(sim);
    check_rows(
        job,
        backend,
        exec.cell_count().map(|cells| (base.rows, cells)),
    )
}

fn gkr_production(backend: Option<&dyn Accelerator>) -> Result<()> {
    let exec = starkryoshka_rvm::gkr_keccak::fixture::execution()?;
    production_rows(exec.air().shape(), &exec, exec.pvh, backend)
}

#[test]
#[cfg_attr(debug_assertions, ignore = "materialize production n25 in release")]
fn gkr_keccak_resident_lookups_and_rows() -> Result<()> {
    gkr_production(None)
}

fn membership_production(backend: Option<&dyn Accelerator>) -> Result<()> {
    use starkryoshka_leanpcs::Poseidon2Rate4;
    use starkryoshka_membership::{Index, prove, statement::Secret};
    use starkryoshka_rvm::leanpcs::{Execution, fixture};

    let exec = fixture::execution()?;
    production_rows(exec.air().shape(), &exec, exec.pvh, backend)?;
    drop(exec);

    // A separate client transcript exercises the light profile at N26.
    let secret = Secret {
        x: [3; 32],
        siblings: vec![],
        directions: 0,
    };
    let public = secret.statement();
    let index = Index::<Poseidon2Rate4>::new(18, 0).map_err(|_| "Rate4 index")?;
    let proof = prove(&index, &public, &secret).map_err(|_| "Rate4 client proof")?;
    let exec = Execution::new(&index.verifying_key(), &public, &proof)?;
    drop(index);
    production_rows(exec.air().shape(), &exec, exec.pvh, backend)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "proves a Rate4 client and builds production tables, run in release"
)]
fn leanpcs_production_rows_lookups_and_cpu_mock() -> Result<()> {
    membership_production(None)
}

fn production(backend: Option<&dyn Accelerator>) -> Result<()> {
    use starkryoshka_leanvm_verifier::{sponge, vectors};
    use starkryoshka_rvm::leanvm::Execution;
    use starkryoshka_sp1_verifier as sp1;
    let exec = sp1::Execution::new(
        sp1::PROGRAM,
        include_bytes!("../../../../adapters/sp1-verifier/fixtures/shrink.words"),
    )?;
    production_rows(Shrink.shape(), &exec, exec.hash(), backend)?;
    let (head, opening) = vectors::OPENING.split_first_chunk().unwrap();
    let exec = Execution::new(
        vectors::PROOF,
        &vectors::claims().unwrap(),
        *vectors::GUEST_IV,
        sponge::digest(head).unwrap(),
        opening,
    )?;
    production_rows(LeanVm.shape(), &exec, exec.pvh, backend)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "builds four real tables per AIR, run in release"
)]
fn n25_n26_production() -> Result<()> {
    production(None)
}

// The fixed and outer machines pack their own copies, so the session can outlive Job.
pub(crate) fn packed_session(job: Job<'_>) -> Result<Box<dyn Rows>> {
    let sim = Simulation::new(job)?;
    let Base::Packed(data) = sim.base else {
        return Err("expected packed rows".into());
    };
    Ok(Box::new(Simulation {
        base: Base::Packed(data),
        ..sim
    }))
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "lowers all production bridge circuits, run in release"
)]
fn production_bridge_plans() -> Result<()> {
    use starkryoshka_adapter_common::PublicInputs;
    use starkryoshka_rvm::recursion::late::bridge;
    fn run(air: &impl Air) -> Result<()> {
        let key = late::Key {
            iv: [7; 32],
            bytecode: [Fp::ONE; 4],
            fixed: ([Fp::TWO; 4], Fp::ZERO),
        };
        let public = PublicInputs {
            zkvm_id: air.zkvm_id(),
            program_vkey: key.vk(air)?,
            public_values_hash: [0; 32],
        };
        let (_, circuit) = bridge(air, &key, public, None)?;
        let l = circuit.required_layout(16);
        let r = air::Relation {
            alpha: std::array::from_fn(challenge),
            beta: std::array::from_fn(challenge),
            gamma: challenge(3),
            program: std::array::from_fn(challenge),
            public: challenge(7),
        };
        let machine = Machine::Generic(l);
        let job = Job::Generic(&machine, &r, [&[]; 2]);
        let input = Inputs::prepare(job, true)?.unwrap();
        let mut plan = Plan::compile(job, &input)?;
        plan.constants = plan.bind(&input.params);
        eprintln!(
            "{} bridge slots={} code={}",
            String::from_utf8_lossy(air.shape().as_ref()),
            plan.slots,
            plan.code.len()
        );
        assert!(plan.scratch_words() * 8 <= WORK_BYTES);
        if let Some(membership) = membership_air(air.shape().as_ref()) {
            let expected = match membership.0 {
                RateProfile::Rate16 => (80, 37_927),
                RateProfile::Rate4 => (80, 40_241),
            };
            assert_eq!((plan.slots, plan.code.len()), expected);
        }
        let Base::Packed(flags) = input.base else {
            unreachable!()
        };
        let mut line: Vec<_> = (0..input.width)
            .map(|i| Ef::from_base(challenge(i).0[0]))
            .collect();
        for b in 0..l.rows() / (2 * BLOCK) {
            for (i, x) in line[GENERIC_FLAGS..].iter_mut().enumerate() {
                *x = Ef::from_u64(flags[i * l.rows() + 2 * BLOCK * b]);
            }
            assert_eq!(plan.interpret(b, &line, true), native(job, &line));
        }
        Ok(())
    }
    run(&Vadcop)?;
    run(&Shrink)?;
    run(&LeanVm)?;
    for size in BlueprintSchedule::ALL {
        run(&GkrKeccakMembership(RateProfile::Rate16, size))?;
    }
    run(&LeanPcsMembership(RateProfile::Rate16))?;
    run(&LeanPcsMembership(RateProfile::Rate4))
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "replays the full ZisK fixture, run in release"
)]
fn production_zisk_plan() -> Result<()> {
    use late::Prover;
    let exec = starkryoshka_zisk_verifier::Execution::new(
        [
            7_446_428_795_450_488_681,
            14_079_471_120_546_152_230,
            10_336_116_091_114_721_665,
            560_677_452_129_968_275,
        ],
        include_bytes!("../../../../adapters/zisk-verifier/fixtures/poseidon2_leaf.bin"),
    )?;
    let base = exec.base()?;
    let r = relation();
    let first = exec.first(&base, &r.point)?;
    let second = exec.second(&base, &r.point, &first, &r.bus)?;
    check(
        Job::Late(
            Vadcop.shape(),
            &r,
            [&base.columns[0], &base.columns[1], &first, &second],
        ),
        None,
    )
}
