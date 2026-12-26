//! The arithmetic of the RVM verifier on the published values.
//!
//! This mirrors [`starkryoshka_rvm::verify`] and the algebraic WHIR replay
//! of `starkryoshka_whir` for the core schedule, without hashing. What it
//! cannot compute, the coset points of the queries, stays in the table: the
//! terminal identity becomes one linear claim on the term rows.
use crate::{Error, N, Publics, Q, Result, ZC, layout::DOMAIN};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{Key, air::PUBLIC_WORDS, proof::native};

/// Values the claims need from the native replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Replay {
    /// The statement message of the RVM transcript.
    pub statement: [Ef; 8 + PUBLIC_WORDS],
    /// Direct values of `aux` and `main`, absorbed by the WHIR session.
    pub values: (Ef, Ef),
    /// Coefficient of each round-zero term row in the terminal claim.
    pub terms0: [Ef; Q[0]],
    /// Coefficient of each round-one term row.
    pub terms1: [Ef; Q[1]],
    /// Value of the terminal claim.
    pub terminal: Ef,
}

fn interpolate(a: Ef, b: Ef, r: Ef) -> Ef {
    a + r * (b - a)
}

/// The weight of a WHIR term from `start` on, without the final value.
#[must_use]
pub fn term(coins: &[Ef], start: usize, point: Ef) -> Ef {
    let mut x = point;
    let mut w = Ef::ONE;
    for &v in &coins[start..] {
        w *= interpolate(Ef::ONE, x, v);
        x = x.square();
    }
    w
}

/// Reject the challenges that the native verifier would redraw: the
/// out-of-domain filter of round one.
fn admissible(p: &Publics) -> Result<()> {
    let degree = N - 5;
    let shift = Ef::BASE_GENERATOR.pow(1 << DOMAIN[1]);
    if p.ood.pow(1 << degree) == Ef::ONE || p.ood.pow(1 << DOMAIN[1]) == shift {
        return Err(Error::Statement);
    }
    Ok(())
}

/// Replay the RVM verifier on the published values.
///
/// # Errors
/// Rejects an unsupported key, inadmissible challenges, a failed zerocheck
/// or a constraint polynomial that does not vanish.
pub fn replay(key: &Key, words: &[Fp; PUBLIC_WORDS], p: &Publics) -> Result<Replay> {
    admissible(p)?;
    let statement = native::statement(key, words)?;
    // Zerocheck and the constraint polynomial.
    let mut claim = Ef::ZERO;
    for j in 0..ZC {
        claim = native::zerocheck_step(claim, &p.zc[j], p.rho[j], p.point[j]);
    }
    let air = native::air(key, words, p.bus, p.alpha, &p.point, &p.main, &p.aux)?;
    if air != claim {
        return Err(Error::Relation);
    }
    // WHIR: direct values, the sumcheck chain and the two mixes.
    let values = native::values(&p.main, &p.aux, p.eta);
    let (aux_first, main_first) = (Ef::from_base(p.first[1]), Ef::from_base(p.first[0]));
    let mut claim = (values.0 + p.wa * values.1) * p.wb + aux_first + p.wa * main_first;
    let fold = |claim: &mut Ef, i: usize| {
        let [h0, h2] = p.sc[i];
        let r = p.coins[i];
        let h1 = *claim - h0;
        *claim = interpolate(h0, h1, r) + r * (r - Ef::ONE) * (h0 + h2 - h1.double()) * Ef::HALF;
    };
    for i in 0..5 {
        fold(&mut claim, i);
    }
    let mut power = p.gamma0;
    claim += power * p.ood_answer;
    let ood = power * term(&p.coins, 5, p.ood);
    let mut terms0 = [Ef::ZERO; Q[0]];
    for (t, &a) in terms0.iter_mut().zip(&p.answers0) {
        power *= p.gamma0;
        claim += power * a;
        *t = power * p.v;
    }
    for i in 5..10 {
        fold(&mut claim, i);
    }
    let mut power = Ef::ONE;
    let mut terms1 = [Ef::ZERO; Q[1]];
    for (t, &a) in terms1.iter_mut().zip(&p.answers1) {
        power *= p.gamma1;
        claim += power * a;
        *t = power * p.v;
    }
    for i in 10..N {
        fold(&mut claim, i);
    }
    // Terminal: the zero point claim, the projection and the OOD term are
    // native; the query terms are the claim on the table.
    let zero: Ef = p.coins.iter().map(|&r| Ef::ONE - r).product();
    let projection = native::functional(&p.point, p.eta, &p.coins);
    let terminal = claim - p.v * (zero + p.wb * projection + ood);
    Ok(Replay {
        statement,
        values,
        terms0,
        terms1,
        terminal,
    })
}
