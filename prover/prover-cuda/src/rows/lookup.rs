//! Witness layout shared by the CUDA driver and parity tests.
use super::*;
use starkryoshka_rvm::accelerator::Lookup;

// Use the same launch dimensions and bus challenges in the driver and
// the fixture simulator. h is the column stride, n is the scan length.
pub(crate) struct Launch {
    pub h: usize,
    pub n: usize,
    pub groups: usize,
    pub check: u32,
    pub params: [Ef; 7],
}

impl Launch {
    pub fn new(job: &Lookup<'_>) -> Option<Self> {
        let mut params = [Ef::ZERO; 7];
        // First has no shape tag. Only a binary Prover supplies a
        // cell count, and the fixed table determines its full stride.
        let binary_sizes = [late::N25, late::N26].map(|s| 1usize << s.log_degree);
        let (h, n, groups, check) = match job {
            Lookup::Auxiliary(m, _) if matches!(m.layout().row_log, 14 | 16) => {
                let h = m.layout().rows();
                (h, h, 12, 0)
            }
            Lookup::First(fixed, n, _, p) if binary_sizes.contains(&fixed.len()) => {
                let b = &p.early.bus;
                params = [
                    b.powers[1],
                    b.powers[192],
                    b.gamma,
                    p.z,
                    p.w,
                    p.early.rho,
                    Ef::ZERO - p.quotient,
                ];
                (fixed.len() / COLS, *n, 12, 1)
            }
            Lookup::Second(shape, n, p, b)
                if binary_schedule(shape).is_some() || *shape == Shrink.shape() =>
            {
                let sp1 = *shape == Shrink.shape();
                params[..5].copy_from_slice(&[
                    b.powers[1],
                    b.powers[if sp1 { 2 } else { 192 }],
                    b.gamma,
                    p.z,
                    p.w,
                ]);
                if sp1 {
                    let h = (1usize << Shrink.schedule().log_degree) / COLS;
                    (h, h, 18, 1)
                } else {
                    (
                        (1usize << binary_schedule(shape)?.log_degree) / COLS,
                        *n,
                        7,
                        1,
                    )
                }
            }
            _ => return None,
        };
        Some(Self {
            h,
            n,
            groups,
            check,
            params,
        })
    }
}

pub(crate) struct Aux {
    pub code: Vec<[u64; 2]>,
    pub constants: Vec<Ef>,
    pub order: Vec<u32>,
    pub blocks: Vec<[u64; 2]>,
    pub slots: usize,
}

pub(crate) fn auxiliary(m: &Machine, r: &air::Relation<Ef>) -> Result<Aux> {
    let mut groups = std::collections::BTreeMap::<u64, Vec<u32>>::new();
    for i in 0..m.layout().rows() {
        let mut mask = 0;
        for (j, &x) in m.selectors_at_row(i).iter().enumerate() {
            if j != sel::INDEX && x != Ef::ZERO {
                mask |= 1 << j;
            }
        }
        groups.entry(mask).or_default().push(i as u32);
    }
    let mut aux = Aux {
        code: vec![],
        constants: vec![],
        order: vec![],
        blocks: vec![],
        slots: 1,
    };
    for (_, ids) in groups {
        let graph = Graph::default();
        let input = |i| graph.input(i);
        let zero = |_| Value::from(Ef::ZERO);
        let row = Row::new(input, |i| input(COLS + i), zero, zero);
        let mut selectors = m.selectors_at_row(ids[0] as usize).map(Value::from);
        selectors[sel::INDEX] = input(MAIN_OPENINGS);
        let terms = m.terms(&mut &graph, &row, &selectors, &generic(r, Value::from));
        // Dependency chain preserves pair order through scheduling.
        let mut token = zero(0);
        for (num, den) in terms.num.into_iter().zip(terms.den) {
            token = graph.push(7, [num, den, token]);
        }
        let p = graph.compile(token, 48)?;
        if p.code.iter().filter(|v| v[0] as u16 == 7).count() != 2 * PAIRS
            || p.code.iter().any(|v| matches!(v[0] as u16,5|8..=15|101..))
        {
            return Err("invalid lookup program".into());
        }
        let d = [
            aux.code.len() as u64 | ((p.code.len() as u64) << 32),
            aux.constants.len() as u64,
        ];
        aux.slots = aux.slots.max(p.slots);
        aux.code.extend(p.code);
        aux.constants.extend(p.constants);
        aux.blocks.extend(std::iter::repeat_n(d, ids.len()));
        aux.order.extend(ids);
    }
    Ok(aux)
}

// The builder numbers cells in segment order. Only completed NODE
// segments advance rho. No witness values cross the bus for this index.
pub(crate) fn segments(fixed: &[Fp], rows: usize, cells: usize) -> Result<Vec<u32>> {
    let h = fixed.len() / COLS;
    if rows > h || cells > rows || cells == 0 {
        return Err("invalid segment dimensions".into());
    }
    let mut result = Vec::with_capacity(4 * cells);
    let mut start = 0;
    let mut power = 0;
    for i in 0..rows {
        if fixed[46 * h + i] == Fp::ONE {
            let node = fixed[42 * h + i] == Fp::ONE;
            if i - start >= 8 || (!node && fixed[41 * h + i] != Fp::ONE) {
                return Err("invalid cell".into());
            }
            result.extend([start as u32, i as u32, power, u32::from(node)]);
            start = i + 1;
            power += u32::from(node);
        }
    }
    if result.len() != 4 * cells {
        return Err("cell count".into());
    }
    Ok(result)
}

pub(crate) fn lut() -> &'static [Fp] {
    static LUT: std::sync::OnceLock<Vec<Fp>> = std::sync::OnceLock::new();
    LUT.get_or_init(|| {
        let mut v: Vec<_> = (1..=32512).rev().map(|i| -Fp::from_u64(i)).collect();
        Fp::batch_inv_in_place(&mut v, &mut vec![Fp::ZERO; 32512]).unwrap();
        v.push(Fp::ZERO);
        v
    })
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::simulator::Simulator;
    use std::io::Write;

    #[test]
    fn auxiliary_matches_cpu() -> Result<()> {
        use starkryoshka_rvm::{
            aggregate::{Aggregate, Aggregate4},
            layout::Layout,
            witness,
        };
        let coin = |i: usize| Ef([Fp::from_u64(11 + i as u64), Fp::TWO, Fp::MINUS_ONE]);
        let r = air::Relation {
            alpha: std::array::from_fn(coin),
            beta: std::array::from_fn(coin),
            gamma: coin(91),
            public: coin(2),
            program: std::array::from_fn(coin),
        };
        fn native<M: air::Air>(layout: M, r: &air::Relation<Ef>) -> Option<[Vec<Fp>; 2]> {
            let main = crate::reference::input(COLS << layout.row_log());
            let program = [Fp::ZERO; 4];
            let trace = witness::Trace {
                layout,
                main,
                program,
            };
            let aux = witness::auxiliary(&trace, r)?;
            Some([trace.main, aux])
        }
        let sized = |row_log| Layout {
            row_log,
            ..Layout::SHRINK_N20
        };
        for machine in [
            Machine::Generic(sized(14)),
            Machine::Generic(sized(16)),
            Machine::Aggregate(Aggregate::KEY.layout),
            Machine::Aggregate4(Aggregate4::KEY.layout),
        ] {
            let rows = machine.layout().rows();
            let launch = Launch::new(&Lookup::Auxiliary(&machine, &r)).unwrap();
            assert_eq!(
                (launch.h, launch.n, launch.groups, launch.check),
                (rows, rows, 12, 0)
            );
            let tables = match machine {
                Machine::Generic(layout) => native(layout, &r),
                Machine::Aggregate(air) => native(air, &r),
                Machine::Aggregate4(air) => native(air, &r),
            };
            let [main, expected] = tables.ok_or("unexpected pole")?;
            let a = auxiliary(&machine, &r)?;
            let mut sim = Simulator::new("lookup")?;
            let mut stream = std::io::BufWriter::new(sim.child.stdin.take().unwrap());
            for v in [
                u32::MAX,
                rows as u32,
                a.slots as u32,
                a.code.len() as u32,
                a.constants.len() as u32,
            ]
            .into_iter()
            .chain(a.order)
            {
                stream.write_all(&v.to_ne_bytes())?;
            }
            for v in a.blocks.into_iter().chain(a.code).flatten() {
                stream.write_all(&v.to_ne_bytes())?;
            }
            for x in a
                .constants
                .into_iter()
                .flat_map(|e| e.0)
                .chain(main)
                .chain(expected)
            {
                stream.write_all(&x.as_u64().to_ne_bytes())?;
            }
            stream.flush()?;
            drop(stream);
            sim.finish()?;
        }
        Ok(())
    }

    #[test]
    fn poles_zero_inverse_and_segments() -> Result<()> {
        Simulator::new("lookup")?.finish()?;
        assert_eq!(lut()[32512], Fp::ZERO);
        for (i, &x) in lut()[..32512].iter().enumerate() {
            assert_eq!(x * (Fp::from_u64(i as u64) - Fp::from_u64(32512)), Fp::ONE);
        }
        let mut f = vec![Fp::ZERO; 64 * 8];
        f[46 * 8 + 1] = Fp::ONE;
        f[41 * 8 + 1] = Fp::ONE;
        assert!(segments(&f, 8, 2).is_err());
        assert_eq!(segments(&f, 8, 1)?, [0, 1, 0, 0]);
        Ok(())
    }

    // Stream the actual column-major CPU tables, cutting only between
    // segments. Peak RAM stays close to that of the row simulator.
    pub(crate) fn compare(
        shape: &[u8],
        tables: [&[Fp]; 4],
        r: &late::Relation,
        rows: usize,
        cells: Option<usize>,
    ) -> Result<()> {
        let mut sim = Simulator::new("lookup")?;
        let mut stream = std::io::BufWriter::new(sim.child.stdin.take().unwrap());
        let h = tables[0].len() / COLS;
        assert_eq!(cells.is_some(), binary_schedule(shape).is_some());
        let schedule = binary_schedule(shape).unwrap_or_else(|| Shrink.schedule());
        assert_eq!(COLS * h, 1 << schedule.log_degree);
        assert!(tables.iter().all(|t| t.len() == COLS * h));
        let count = cells.unwrap_or_default();
        let n = if cells.is_some() { rows } else { h };
        let desc = if count > 0 {
            segments(tables[0], rows, count)?
        } else {
            vec![]
        };
        for t in &tables[2..] {
            assert!(
                t.chunks_exact(h)
                    .all(|c| c[n..].iter().all(|&x| x == Fp::ZERO))
            );
        }
        let mut word = |i: usize| stream.write_all(&(i as u32).to_ne_bytes());
        word(count)?;
        word(n)?;
        let p = &r.point;
        let first = if let Some(cells) = cells {
            let job = Lookup::First(tables[0], rows, cells, p);
            let launch = Launch::new(&job).ok_or("binary first lookup declined")?;
            assert_eq!(
                (launch.h, launch.n, launch.groups, launch.check),
                (h, n, 12, 1)
            );
            launch.params
        } else {
            [Ef::ZERO; 7] // SP1 supplies its first table.
        };
        let groups = if cells.is_some() { 7 } else { 18 };
        let second =
            Launch::new(&Lookup::Second(shape, rows, p, &r.bus)).ok_or("second lookup declined")?;
        assert_eq!(
            (second.h, second.n, second.groups, second.check),
            (h, n, groups, 1)
        );
        for e in first.into_iter().chain(second.params) {
            for x in e.0 {
                stream.write_all(&x.as_u64().to_ne_bytes())?;
            }
        }
        for x in lut() {
            stream.write_all(&x.as_u64().to_ne_bytes())?;
        }
        let (mut start, mut cell) = (0, 0);
        while start < n {
            let mut end = n.min(start + 4096);
            let mut last = cell;
            while last < count && (desc[4 * last + 1] as usize) < end {
                last += 1;
            }
            if last < count {
                end = desc[4 * last] as usize;
            }
            assert!(end > start);
            for x in [end - start, last - cell] {
                stream.write_all(&(x as u32).to_ne_bytes())?;
            }
            for c in desc[4 * cell..4 * last].as_chunks::<4>().0 {
                for v in [c[0] - start as u32, c[1] - start as u32, c[2], c[3]] {
                    stream.write_all(&v.to_ne_bytes())?;
                }
            }
            for table in tables {
                for col in table.chunks_exact(h) {
                    for x in &col[start..end] {
                        stream.write_all(&x.as_u64().to_ne_bytes())?;
                    }
                }
            }
            cell = last;
            start = end;
        }
        stream.flush()?;
        drop(stream);
        sim.finish()?;
        Ok(())
    }
}
