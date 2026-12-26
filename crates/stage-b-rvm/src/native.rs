//! The arithmetic of the RVM verifier on the published values.
//!
//! This mirrors [`starkryoshka_rvm::verify`] and the algebraic WHIR replay
//! of `starkryoshka_whir` for the core schedule, without hashing. The
//! constraint polynomial at the openings is native. The prover values that
//! stay in the table enter linearly once the challenges are fixed, so the
//! replay returns their coefficients:
//!
//! - lookup argument: only its public sum and the weight of its last claim
//!   are native;
//! - zerocheck: each step adds `sum_k m_k r^(k+1)` to the claim and takes
//!   off `rho sum_k m_k`, a product that the table holds because `rho` is
//!   private. The last claim must equal the constraint polynomial;
//! - WHIR: each fold maps `(claim, h0, h2)` to `a claim + b h0 + e h2`, and
//!   each mix adds `gamma^k` times an answer, so the final claim is an
//!   affine form. The terminal identity becomes one linear claim on the term
//!   rows and those values.
use crate::{Error, N, Publics, Q, Result, ZC, ZC_DEGREE, layout::DOMAIN};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{Key, air::PUBLIC_WORDS, proof::native};

/// Values the claims need from the native replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Replay {
    /// The statement message of the RVM transcript.
    pub statement: [Ef; 8 + PUBLIC_WORDS],
    /// Direct value of `main`, absorbed by the WHIR session.
    pub value: Ef,
    /// The public terms of the lookup argument.
    pub sum: Ef,
    /// Coefficient of the last claim of the lookup argument in the last
    /// zerocheck claim.
    pub leaf: Ef,
    /// Coefficient of each zerocheck message coefficient in the last claim.
    pub zc: [[Ef; ZC_DEGREE]; ZC],
    /// The constraint polynomial at the openings: the last zerocheck claim.
    pub air: Ef,
    /// Coefficient of each WHIR sumcheck value in the final claim.
    pub sc: [[Ef; 2]; N],
    /// Coefficient of the out-of-domain answer.
    pub ood: Ef,
    /// Coefficient of each query answer.
    pub answers: [[Ef; Q[0]]; 2],
    /// Coefficient of each round-zero term row in the terminal claim.
    pub terms0: [Ef; Q[0]],
    /// Coefficient of each round-one term row.
    pub terms1: [Ef; Q[1]],
    /// Value of the terminal claim: the public part of the final claim less
    /// the native terminal terms.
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

/// Coefficients of one WHIR fold `claim' = a claim + b h0 + e h2`, from
/// `h1 = claim - h0` and
/// `claim' = h0 + r (h1 - h0) + r (r - 1) (h0 + h2 - 2 h1) / 2`.
#[must_use]
pub fn fold(r: Ef) -> [Ef; 3] {
    let q = r * (r - Ef::ONE) * Ef::HALF;
    [r - q.double(), Ef::ONE - r.double() + q.double() + q, q]
}

/// Replay the RVM verifier on the published values.
///
/// # Errors
/// Rejects an unsupported key, inadmissible challenges or degenerate bus
/// challenges.
pub fn replay(key: &Key, words: &[Fp; PUBLIC_WORDS], p: &Publics) -> Result<Replay> {
    admissible(p)?;
    let statement = native::statement(key, words)?;
    let sum = native::public_sum(key, words, p.bus)?;
    // Zerocheck: the coefficients of the last claim, and the constraint
    // polynomial it must equal.
    let mut zc = [[Ef::ZERO; ZC_DEGREE]; ZC];
    for (row, &r) in zc.iter_mut().zip(&p.point) {
        let mut power = Ef::ONE;
        for c in row {
            power *= r;
            *c = power;
        }
    }
    let air = native::air(
        key, words, p.bus, p.alpha, &p.term, p.lambda, &p.point, &p.main,
    )?;
    // WHIR: `suffix[i]` scales a term that enters before fold `i`.
    let mut suffix = [Ef::ONE; N + 1];
    for i in (0..N).rev() {
        suffix[i] = suffix[i + 1] * fold(p.coins[i])[0];
    }
    let mut sc = [[Ef::ZERO; 2]; N];
    for (i, c) in sc.iter_mut().enumerate() {
        let [_, b, e] = fold(p.coins[i]);
        *c = [b * suffix[i + 1], e * suffix[i + 1]];
    }
    let value = native::value(&p.main, p.eta);
    let start = value * p.beta + Ef::from_base(p.first);
    let mut answers = [[Ef::ZERO; Q[0]]; 2];
    let mut power = p.gamma0;
    let ood = power * suffix[5];
    let ood_term = power * term(&p.coins, 5, p.ood);
    let mut terms0 = [Ef::ZERO; Q[0]];
    for (t, a) in terms0.iter_mut().zip(&mut answers[0]) {
        power *= p.gamma0;
        *a = power * suffix[5];
        *t = power * p.v;
    }
    let mut power = Ef::ONE;
    let mut terms1 = [Ef::ZERO; Q[1]];
    for (t, a) in terms1.iter_mut().zip(&mut answers[1]) {
        power *= p.gamma1;
        *a = power * suffix[10];
        *t = power * p.v;
    }
    // Terminal: the zero point claim, the projection and the OOD term are
    // native; the query terms and the private values are the claim.
    let zero: Ef = p.coins.iter().map(|&r| Ef::ONE - r).product();
    let projection = native::functional(&p.point, p.eta, &p.coins);
    let terminal = suffix[0] * start - p.v * (zero + p.beta * projection + ood_term);
    Ok(Replay {
        statement,
        value,
        sum,
        leaf: native::leaf_weight(p.alpha),
        zc,
        air,
        sc,
        ood,
        answers,
        terms0,
        terms1,
        terminal,
    })
}
