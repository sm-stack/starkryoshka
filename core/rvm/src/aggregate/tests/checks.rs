//! [`Checks`]: which cells and points each program constrains.

use super::*;
use crate::{
    circuit::Region,
    layout::{digits, subgroup},
    recursion,
};
use alloc::collections::BTreeSet;
use starkryoshka_whir::WhirParams;

const MODES: [Checks; 3] = [Checks::Legacy, Checks::Digits, Checks::Powers];

/// The mode is a function of the policy of the verified proof. The fixed core
/// verifies [`Policy::SHRINK_N20`].
#[test]
fn only_aggregation_policies_have_the_checks() {
    for policy in [
        Policy::BRIDGE_N22,
        Policy::SHRINK_N20,
        Policy::CORE_SHRINK_N19,
        POLICY,
    ] {
        assert_eq!(Checks::of_shrink(policy), Checks::Legacy);
    }
    for policy in [Policy::AGG_BRIDGE_N22, Policy::AGG_SHRINK_N20] {
        assert_eq!(Checks::of_shrink(policy), Checks::Powers);
    }
}

/// Results of the squarings that start with `x`, up to the last one.
fn squarings(c: &Circuit, mut x: Var) -> Vec<Var> {
    let next = |x| {
        let mut gates = c.gates.iter();
        gates.find(|g| g[..3] == [x, x, Var::ZERO]).map(|g| g[3])
    };
    let mut out = Vec::new();
    while let Some(y) = next(x) {
        out.push(y);
        x = y;
    }
    out
}

/// Cells of the tape that an arithmetic row reads. A fold reads its roots too,
/// but only the limbs that the tree has.
fn read(c: &Circuit) -> BTreeSet<Var> {
    let digits = c.digits.iter().map(|d| d.input);
    let wired = c.gates.iter().flatten().chain(c.dots.iter().flatten());
    let wired = wired.chain(c.sboxes.iter().flatten());
    let wired = wired.chain(c.equality.iter().flatten()).copied();
    wired.chain(digits).collect()
}

/// Cells that the native verifier decodes as base elements, from the circuit
/// without the checks: what no arithmetic row reads, except for three limbs of a
/// digest, and the first value of both tables.
fn decoded(c: &Circuit) -> BTreeSet<Var> {
    let read = read(c);
    let roots: BTreeSet<Var> = c
        .folds
        .iter()
        .flatten()
        .flat_map(|f| f.roots)
        .flatten()
        .collect();
    let roots: BTreeSet<Var> = roots
        .into_iter()
        .filter(|r| r.0 == Region::TapeIn)
        .collect();
    let cells = (0..4 * c.blocks.len()).map(|i| Var(Region::TapeIn, i));
    let unread = cells.filter(|v| !read.contains(v) && !roots.contains(v));
    let tables = c.folds[0][0].roots.into_iter().flatten().map(|r| r.at(2));
    unread.chain(tables).collect()
}

/// The program digest and the key in the statement of a transcript that starts
/// at the first cell.
fn statement_cells() -> impl Iterator<Item = Var> {
    (4..8).chain(9..13).map(|i| Var(Region::TapeIn, i))
}

/// Points out of the domain with the exponents of their filter, as `replay` in
/// `starkryoshka_whir` has them.
fn exponents(p: &WhirParams) -> Vec<(usize, usize)> {
    let mut degree = p.log_degree as usize;
    let mut domain = degree + p.log_inv_rate as usize;
    let mut out = Vec::new();
    for (&fold, &shrink) in p.folding_factors.iter().zip(p.domain_shrink) {
        degree -= usize::from(fold);
        domain -= usize::from(shrink);
        out.push((degree, domain));
    }
    out.pop();
    out
}

/// Every cell that the native verifier decodes is constrained and no other, in
/// the programs of the pinned keys and with both kinds of check.
#[test]
fn the_checks_cover_what_the_native_verifier_decodes() {
    fn circuits<M: Air>(key: &Key<M>) -> [Circuit; 3] {
        MODES.map(|checks| {
            let blank = &mut ProofReader::blank();
            ok(shrink_with(
                checks,
                key,
                public(ZkVmId::Aggregate, 1),
                blank,
            ))
            .1
        })
    }
    fn check<M: Air>(key: &Key<M>, points: &[(usize, usize)]) {
        let p = ok(key.policy.schedule());
        assert_eq!(exponents(&p), points);
        let [legacy, rows, powers] = circuits(key);
        let mut expected = decoded(&legacy);
        let rounds = p.num_queries.len();
        // Roots, first values, later roots and nonces.
        assert_eq!(expected.len(), 2 + 2 + (rounds - 1) + rounds);
        expected.extend(statement_cells());

        // The squarings of each mode, by the cells where they start.
        let starts = |c: &Circuit, region| -> BTreeSet<Var> {
            let squares = c.gates.iter().filter(|g| g[0] == g[1] && g[2] == Var::ZERO);
            squares.map(|g| g[0]).filter(|v| v.0 == region).collect()
        };
        // The relation squares some of the openings.
        let old = starts(&legacy, Region::TapeIn);
        assert_eq!(starts(&rows, Region::TapeIn), old);
        let new: BTreeSet<Var> = starts(&powers, Region::TapeIn)
            .difference(&old)
            .copied()
            .collect();
        assert_eq!(new, expected);
        for &x in &expected {
            let squares = squarings(&powers, x);
            assert_eq!(squares.len(), 64);
            let last = [squares[31], Var::ONE, Var::ZERO, squares[63]];
            assert!(powers.gates.contains(&last));
        }
        // Three digit rows each, and a gate that compares the cell.
        assert_eq!(rows.digits.len(), legacy.digits.len() + 3 * expected.len());
        assert_eq!(powers.digits.len(), legacy.digits.len());
        let compared = |c: &Circuit| -> BTreeSet<Var> {
            let own = c.gates.iter().filter(|g| g[1..3] == [Var::ONE, Var::ZERO]);
            let sums: BTreeSet<Var> = c.dots.iter().map(|d| d[7]).collect();
            let own = own.filter(|g| sums.contains(&g[3])).map(|g| g[0]);
            // Another mode moves the cells of the heap.
            own.filter(|v| v.0 == Region::TapeIn).collect()
        };
        let new: BTreeSet<Var> = compared(&rows)
            .difference(&compared(&legacy))
            .copied()
            .collect();
        assert_eq!(new, expected);

        // The points, in the order of their rounds. `eta` is squared as well.
        for c in [&rows, &powers] {
            let old = starts(&legacy, Region::TapeOut);
            let new = starts(c, Region::TapeOut);
            let new: Vec<Var> = new.difference(&old).copied().collect();
            assert_eq!(new.len(), points.len());
            let read = |x: Var| {
                c.dots
                    .iter()
                    .flatten()
                    .chain(c.gates.iter().flatten())
                    .filter(|&&v| v == x)
                    .count()
            };
            for (&point, &(degree, domain)) in new.iter().zip(points) {
                let squares = squarings(c, point);
                assert_eq!(squares.len(), domain);
                // The result of a gate, two inputs of the next, and the filter.
                for (i, &x) in squares.iter().enumerate() {
                    let others = if i + 1 < domain { 3 } else { 1 };
                    let filtered = i + 1 == degree || i + 1 == domain;
                    assert_eq!(read(x), others + usize::from(filtered), "{i}");
                }
            }
        }
    }
    check(&Aggregate::KEY, &[(18, 24), (14, 22), (10, 20)]);
    check(&Aggregate4::KEY, &[(18, 24), (14, 22), (10, 20)]);
    check(&Child::key([Fp::TWO; 4]), &[(16, 26), (12, 24)]);
}

/// The filter refuses both sets and nothing next to them.
#[test]
fn points_in_the_domain_are_rejected() {
    let failing = |point: Ef, degree, domain| {
        let (rows, l) = small_circuit(|c| {
            let point = c.witness(point);
            Checks::Powers.outside(c, point, degree, domain);
        });
        assert!(
            rows.iter()
                .all(|r| (l.gates_start()..l.memory_start()).contains(r))
        );
        !rows.is_empty()
    };
    for (degree, domain) in [(3, 7), (10, 20), (16, 26)] {
        let [root, next] = [degree, degree + 1].map(subgroup);
        let [coset, wider] = [domain, domain + 1].map(subgroup);
        let shift = Fp::COSET_SHIFT;
        let excluded = [
            Fp::ONE,
            root,
            root.pow(5),
            shift,
            shift * coset,
            shift * coset.pow(77),
            shift * root,
        ];
        for x in excluded {
            assert!(failing(Ef::from_base(x), degree, domain));
        }
        let allowed = [
            Fp::ZERO,
            next,
            coset,
            shift * wider,
            shift * shift * coset,
            shift.inv().unwrap_or_default(),
        ];
        for x in allowed.map(Ef::from_base).into_iter().chain([U, ext(5)]) {
            assert!(!failing(x, degree, domain), "{x:?}");
        }
    }
    // The legacy mode has no filter.
    let mut c = Circuit::new([Fp::ZERO; PUBLIC_WORDS]);
    Checks::Legacy.outside(&mut c, Var::ONE, 3, 7);
    assert_eq!(c.gates.len(), 0);
}

/// A real proof passes in every mode. With another limb in a cell that the
/// native verifier decodes, an arithmetic row fails in the two strict modes and
/// none in the legacy one, for all cells that only a hash reads.
#[test]
fn other_limbs_in_a_proof_are_rejected() {
    let p = prove_child(5, public(ZkVmId::Zisk, 1));
    let build = |checks| {
        let reader = &mut ProofReader::new(&p.bytes);
        ok(shrink_with(checks, &p.key, p.public, reader))
    };
    let (outer, legacy) = build(Checks::Legacy);
    let first = legacy.folds[0][0].roots.map(|r| some(r).at(2));
    for checks in MODES {
        let (_, honest) = build(checks);
        let rows = |forged: Option<(Var, usize)>| {
            let mut c = honest.clone();
            if let Some((cell, limb)) = forged {
                let mut value = c.get(cell);
                value.0[limb] += Fp::ONE;
                c.forge(cell, value);
            }
            let trace = some(c.finish(8)).trace();
            let l = trace.layout;
            let arithmetic = l.digits_start()..l.memory_start();
            let rows = failing(&trace, outer);
            assert_eq!(rows.is_empty(), forged.is_none());
            rows.iter().filter(|&r| arithmetic.contains(r)).count()
        };
        assert_eq!(rows(None), 0);
        for cell in decoded(&legacy) {
            for limb in 1..3 {
                let noticed = rows(Some((cell, limb))) > 0;
                let expected = checks != Checks::Legacy || first.contains(&cell);
                assert_eq!(noticed, expected, "{checks:?} {cell:?}");
            }
        }
    }
}

/// The children of an aggregate have the checks whatever their policy is.
#[test]
fn aggregates_check_their_children() {
    let blank = Child::blank();
    let shape = (Policy::AGG_SHRINK_N20, Layout::SHRINK_N20);
    let c = ok(circuit(shape, public(ZkVmId::Aggregate, 1), [blank; ARITY]));
    let p = ok(shape.0.schedule());
    let queries: usize = p.num_queries.iter().map(|&q| usize::from(q)).sum();
    let rounds = p.num_queries.len();
    // `leaf` checks nine cells of each child and the zkVM has one row.
    let child = queries + rounds + 3 * (4 + (rounds - 1) + rounds);
    assert_eq!(c.digits.len(), ARITY * (child + 3 * 13 + 1));

    let verifier = |checks| {
        let mut c = Circuit::new([Fp::ZERO; PUBLIC_WORDS]);
        let key = Child::key([Fp::ZERO; 4]);
        let head = (key.program, [Fp::ZERO; PUBLIC_WORDS]);
        let (layout, blank) = (key.layout, &mut ProofReader::blank());
        recursion::verify(
            &mut c,
            checks,
            layout,
            &p,
            ok(key.description()),
            head,
            blank,
        );
        c.digits.len()
    };
    assert_eq!(verifier(Checks::Digits), child);
    assert_eq!(verifier(Checks::Legacy), queries + rounds);
    const { assert!(4 * (digits::MIN + digits::FLAGS) + 2 * digits::MIN >= 64) };
}
