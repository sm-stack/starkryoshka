#![allow(
    clippy::cast_possible_truncation,
    reason = "at most 2^24 cells, permutation indices are u32"
)]
// Adapted from leanEthereum/leanPCS 67e63be3. MIT OR Apache-2.0.
//! The pole condition of v5z, the half-domain membership proof whose gate and pins are merged into the quotient with
//! the fixed constant `Y^3` (upstream `docs/membership.md`).
//!
//! **Labels** (upstream `docs/membership.md`). Cell `c` of a domain of `n = 2^m` cells sits at position `c >> 1` of the
//! column `ũ` or `ṽ` ([`column()`]) over `T' = span(β_0 .. β_{m-2})`, and its label is
//! [`label`]`(c) = point(c >> 1) + column(c) γ`, `γ = β_{m-1}`: a bijection of the cells onto
//! `span(β_0 .. β_{m-1})`. Row `r`'s cells `X, Y, C, V` (`4r .. 4r + 3`) are `ũ(y)`, `ṽ(y)`, `ṽ(y + 1)`, `ũ(y + 1)`
//! at `y = point(2r) ∈ R' = span(β_1 .. β_{m-2})`. The copy argument pairs, at each point `y` of `T'`, the cells
//! `ũ(y)` and `ṽ(y + 1)`: a row's `X` and `C` (the gate's product) at its own point.
//!
//! **The errors' part.** On `T'` the identity forces `Σ_{T'} h = A(α) + Y^3 B(α)`, with
//!
//!   `B(α) = Σ_r Z_{R'}(1) G_r / [D(X_r) D(C_r)] + Σ_p (Z'/Z_{P'})(p) (ũ(p) + v(p)) / D(p)`,
//!
//! `D(c) = (α + ℓ(c))(α + ℓ(σ c))`, `G_r` row `r`'s gate error, `p` the pinned cells. Each error term **owns**
//! the edges `c → σ c` of the cells in its denominator: a row's term its `X` and `C` cells' edges, a pin's its cell's
//! ([`owner`]). **Lemma** (upstream `docs/membership.md`): if at some cell exactly one term whose error is not yet known to be
//! zero owns one of the cell's two edges (in and out), that term's top coefficient at the cell's label is its error
//! times a nonzero constant, and nothing else has a pole there, so `B ≡ 0` forces that error to zero. [`peel`] applies
//! the lemma until nothing changes: when it leaves no term, `B ≡ 0` forces every gate and pin error to zero.
//! [`seeded`] states the same condition by cycles (upstream `docs/membership.md`), an independent computation of it.

use crate::K;

use crate::circuit::{Circuit, PUBLIC_ROWS, find, pinned_cell};
use crate::domain::point;

/// The column of cell `cell`: `0` (`ũ`) for roles `X, V`, `1` (`ṽ`) for roles `Y, C`.
pub const fn column(cell: usize) -> usize {
    (cell ^ (cell >> 1)) & 1
}

/// The cell at position `position` of column `column` (the inverse of [`label_index`]): row `position >> 1`, role
/// `X, Y` at an even position (`ũ`, `ṽ`), `V, C` at an odd one.
pub const fn cell_at(position: usize, column: usize) -> usize {
    2 * position + (column ^ (position & 1))
}

/// The index of cell `cell`'s label among `cells` cells: `(cell >> 1) | column(cell) << (m - 1)`, `cells = 2^m`.
pub fn label_index(cell: usize, cells: usize) -> usize {
    debug_assert!(cells.is_power_of_two() && cell < cells);
    (cell >> 1) | (column(cell) * (cells >> 1))
}

/// Cell `cell`'s label: `point(cell >> 1)`, plus `γ = β_{m-1}` for a `ṽ`-cell (roles `Y`, `C`).
pub fn label(cell: usize, cells: usize) -> K {
    point(label_index(cell, cells))
}

/// An error term of `B`: row `r`'s gate, or anchor `k`'s pin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Gate(usize),
    Pin(usize),
}

/// The cells whose edges `c → σ c` a term owns: a row's `X` and `C` cells (the copy slot at its point `y`:
/// `ũ(y)`, `ṽ(y + 1)`), a pin's cell.
pub fn edges(term: Term) -> Vec<usize> {
    match term {
        Term::Gate(r) => vec![4 * r, 4 * r + 2],
        Term::Pin(k) => vec![pinned_cell(k)],
    }
}

/// The term owning the edge out of `cell`, if any, for the pins [`pinned_cell`]`(0 .. PUBLIC_ROWS)`.
pub fn owner(cell: usize) -> Option<Term> {
    match cell % 4 {
        0 | 2 => Some(Term::Gate(cell / 4)),
        3 if cell / 4 < PUBLIC_ROWS => Some(Term::Pin(cell / 4)),
        _ => None,
    }
}

/// What [`peel`] found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Peeling {
    /// The error terms: one gate a row and one a pin.
    pub terms: usize,
    /// The terms the lemma forces to zero.
    pub resolved: usize,
    /// Of those, the ones forced at a double pole (a cell whose two edges the term owns, a fixed point included).
    pub at_double_poles: usize,
    /// The first terms left, if any.
    pub left: Vec<Term>,
}

impl Peeling {
    /// Whether `B ≡ 0` forces every error to zero by the lemma.
    pub fn complete(&self) -> bool {
        self.resolved == self.terms
    }
}

/// The terms numbered: the gates `0 .. rows`, then the pins.
fn term_id(term: Term, rows: usize) -> usize {
    match term {
        Term::Gate(r) => r,
        Term::Pin(k) => rows + k,
    }
}

fn term_of(id: usize, rows: usize) -> Term {
    if id < rows {
        Term::Gate(id)
    } else {
        Term::Pin(id - rows)
    }
}

/// Each cell's predecessor on its cycle of `sigma`.
fn predecessors(sigma: &[u32]) -> Vec<u32> {
    let mut pred = vec![0u32; sigma.len()];
    for (c, &s) in sigma.iter().enumerate() {
        pred[s as usize] = c as u32;
    }
    pred
}

/// The lemma applied until nothing changes, on the wiring `sigma` (cell `4 r + role`, roles `X, Y, C, V`; the pins
/// [`pinned_cell`]`(0 .. PUBLIC_ROWS)`). A cell whose edges (from its predecessor, to its successor) have exactly one
/// owner not yet resolved resolves it; resolving a term re-examines the ends of its edges.
pub fn peel(sigma: &[u32]) -> Peeling {
    let cells = sigma.len();
    assert!(cells.is_multiple_of(4) && cells / 4 >= PUBLIC_ROWS);
    let rows = cells / 4;
    let terms = rows + PUBLIC_ROWS;
    let pred = predecessors(sigma);
    let owner_id = |c: usize| owner(c).map(|t| term_id(t, rows));
    let mut resolved = vec![false; terms];
    let (mut count, mut doubles) = (0, 0);
    let mut work: Vec<u32> = (0..cells as u32).rev().collect();
    while let Some(c) = work.pop() {
        let c = c as usize;
        let open = |o: Option<usize>| o.filter(|&t| !resolved[t]);
        let (a, b) = (open(owner_id(pred[c] as usize)), open(owner_id(c)));
        let t = match (a, b) {
            (Some(a), Some(b)) if a == b => {
                doubles += 1;
                a
            }
            (Some(_), Some(_)) | (None, None) => continue,
            (Some(t), None) | (None, Some(t)) => t,
        };
        resolved[t] = true;
        count += 1;
        for e in edges(term_of(t, rows)) {
            work.push(e as u32);
            work.push(sigma[e]);
        }
    }
    let left = (0..terms)
        .filter(|&t| !resolved[t])
        .take(16)
        .map(|t| term_of(t, rows))
        .collect();
    Peeling {
        terms,
        resolved: count,
        at_double_poles: doubles,
        left,
    }
}

/// The same condition by cycles (upstream `docs/membership.md`): join each term to the cycles of the edges it owns; a component
/// is **seeded** if one of its cycles has an edge no term owns, or a cell whose two edges one term owns. Returns the
/// number of terms in unseeded components (zero exactly when [`peel`] is complete).
pub fn seeded(sigma: &[u32]) -> usize {
    let cells = sigma.len();
    let rows = cells / 4;
    let terms = rows + PUBLIC_ROWS;
    // Nodes: the cycles (named by their least cell, nodes `0 .. cells`), then the terms.
    let mut parent: Vec<u32> = (0..(cells + terms) as u32).collect();
    let mut cycle = vec![u32::MAX; cells];
    for start in 0..cells {
        let mut at = start;
        while cycle[at] == u32::MAX {
            cycle[at] = start as u32;
            at = sigma[at] as usize;
        }
    }
    let owner_id = |c: usize| owner(c).map(|t| term_id(t, rows));
    for (c, &id) in cycle.iter().enumerate() {
        if let Some(t) = owner_id(c) {
            let (a, b) = (find(&mut parent, id as usize), find(&mut parent, cells + t));
            parent[a] = b as u32;
        }
    }
    let mut seed = vec![false; cells + terms];
    for c in 0..cells {
        let s = sigma[c] as usize;
        // The edge `c → s` unowned, or the cell `s` with both its edges (`c → s`, `s → σ s`) of one term.
        let unowned = owner_id(c).is_none();
        let doubled = owner_id(c).is_some() && owner_id(c) == owner_id(s);
        if unowned || doubled {
            let root = find(&mut parent, cycle[c] as usize);
            seed[root] = true;
        }
    }
    (0..terms).filter(|&t| !seed[find(&mut parent, cells + t)]).count()
}

/// The labels where `B` may have a double pole: the cells whose two edges (in and out) one term owns, a fixed point
/// of a row's `X` or `C` cell included. The common denominator of `Σ_{T'} h` has degree at most `cells` plus this.
pub fn double_poles(sigma: &[u32]) -> usize {
    let pred = predecessors(sigma);
    (0..sigma.len())
        .filter(|&c| owner(c).is_some() && owner(c) == owner(pred[c] as usize))
        .count()
}

/// v5z's padding layout of a circuit: every row from `circuit.used_rows` on (the idle rows and the random rows'
/// places) made a padding row whose four cells are fixed points of the wiring, taken out of the cycles they were on
/// (the other cells keep their order).
pub fn padded_sigma(circuit: &Circuit) -> Vec<u32> {
    let mut sigma = circuit.sigma.clone();
    let mut pred = predecessors(&sigma);
    for c in 4 * circuit.used_rows..sigma.len() {
        let (p, s) = (pred[c] as usize, sigma[c] as usize);
        sigma[p] = s as u32;
        pred[s] = p as u32;
        sigma[c] = c as u32;
        pred[c] = c as u32;
    }
    sigma
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn half_labels_and_owned_edges_round_trip() {
        let cells = 1 << 10;
        for c in 0..cells {
            let i = label_index(c, cells);
            assert_eq!(cell_at(i % (cells / 2), i / (cells / 2)), c);
            assert_eq!(
                label(c, cells),
                point(c / 2) + if column(c) == 1 { point(cells / 2) } else { K::ZERO }
            );
            if let Some(term) = owner(c) {
                assert!(edges(term).contains(&c));
            }
        }
        for r in 0..cells / 4 {
            assert_eq!(edges(Term::Gate(r)), [cell_at(2 * r, 0), cell_at(2 * r + 1, 1)]);
        }
    }
}
