//! Allocation-free verifier of the outer proof.
//!
//! Wire format: BEEP root, the published RVM values ([`Publics::LEN`]), the
//! BEEP row answers at the round-zero out-of-domain points, twelve zerocheck
//! messages of eight coefficients, 90 openings and the BEEP opening of one
//! batched functional.
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: publics, transcript, point"
)]
use crate::{
    DEGREE, Error, MAX_BYTES, PRODUCTION, Publics, ROUNDS, Result,
    air::{self, Consts},
    claims::{self, Pattern, Sink},
    layout::{COLS, NEXT, OPENINGS, ROW_LOG, SHIFT},
    native,
    script::Positions,
    select,
};
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_beep::{self as beep, DEEP_BYTES, FINAL, eq_fill};
use starkryoshka_field::Ef;
use starkryoshka_rvm::{Key, proof::public_words};
use starkryoshka_transcript::{Domain, Hasher, Keccak256Hasher as KH, Transcript};

/// Bytes of the zerocheck messages and openings.
pub const ZERO_BYTES: usize = (ROUNDS * DEGREE + OPENINGS) * 24;

/// Folded low row bits: the BEEP coins of both rounds.
const COINS: usize = Outer::K0 + beep::FOLD;
/// Rows per folded block.
const BLOCK: usize = 1 << COINS;

pub(crate) struct Outer;

impl Outer {
    /// Round-zero row bits of the BEEP table.
    pub(crate) const K0: usize = 6;

    pub(crate) fn transcript(
        params: &beep::Params,
        public: PublicInputs,
        root: &[u8; 32],
        publics: &[u8],
    ) -> Result<Transcript<KH>> {
        let key = Key::CORE_SHRINK;
        let mut statement = [0; 65];
        statement[0] = public.zkvm_id as u8;
        statement[1..33].copy_from_slice(&public.program_vkey);
        statement[33..].copy_from_slice(&public.public_values_hash);
        let schedule = [
            params.domain_log[0].to_be_bytes(),
            params.domain_log[1].to_be_bytes(),
            params.work[0].to_be_bytes(),
            params.work[1].to_be_bytes(),
        ];
        let queries = [
            u8::try_from(params.queries[0]).map_err(|_| Error::Statement)?,
            u8::try_from(params.queries[1]).map_err(|_| Error::Statement)?,
        ];
        let description = starkryoshka_transcript::poseidon2::encode(key.description()?);
        let program = starkryoshka_transcript::poseidon2::encode(key.program);
        let context = KH::hash(
            Domain::Init,
            &[
                b"starkryoshka/stage-b-rvm/v2/beep",
                &statement,
                schedule.as_flattened(),
                &queries,
                &description,
                &program,
                root,
            ],
        )?;
        let mut t = Transcript::<KH>::init_with_mode(0, 0, 0, context, [0; 32], b"stage-b-rvm")?;
        t.absorb(b"publics", 0, publics)?;
        Ok(t)
    }

    pub(crate) fn challenges(t: &mut Transcript<KH>) -> Result<(Ef, [Ef; ROUNDS])> {
        let alpha = t.challenge_field(b"alpha", 0)?;
        let mut rho = [Ef::ZERO; ROUNDS];
        for (j, x) in (0u32..).zip(&mut rho) {
            *x = t.challenge_field(b"rho", j)?;
        }
        Ok((alpha, rho))
    }
}

struct Values(Ef);
impl Sink for Values {
    fn term(&mut self, _: usize, _: Pattern, _: Ef) {}
    fn value(&mut self, v: Ef) {
        self.0 += v;
    }
}

/// `eq(coins, i)` for `i < 2^11` as two tables.
struct Eq11([Ef; 64], [Ef; 32]);
impl Eq11 {
    fn new(coins: &[Ef; COINS]) -> Self {
        let mut lo = [Ef::ZERO; 64];
        let mut hi = [Ef::ZERO; 32];
        eq_fill(&coins[..Outer::K0], &mut lo);
        eq_fill(&coins[Outer::K0..], &mut hi);
        Self(lo, hi)
    }
    fn at(&self, i: usize) -> Ef {
        self.0[i % 64] * self.1[(i / 64) % 32]
    }
}

// Row terms against the final polynomial: eq over the eleven low row bits
// times the final coefficient at `row / 2048 + 2 col`.
struct Folded<'a> {
    eq: Eq11,
    poly: &'a [Ef],
    total: Ef,
}
impl Sink for Folded<'_> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        let hi = row / BLOCK;
        let mut sum = Ef::ZERO;
        pattern.each(|col, w| sum += w * self.poly[hi + 2 * col]);
        self.total += coef * self.eq.at(row % BLOCK) * sum;
    }
    fn value(&mut self, _: Ef) {}
}

fn bit(r: Ef, b: usize) -> Ef {
    if b == 1 { r } else { Ef::ONE - r }
}

pub(crate) struct Kernel;
impl Kernel {
    /// Column and row offset of each opening.
    pub(crate) fn offsets() -> impl Iterator<Item = (usize, usize)> {
        (0..COLS)
            .map(|c| (c, 0))
            .chain(NEXT.iter().map(|&c| (c, 1)))
            .chain(SHIFT.iter().map(|&c| (c, 3)))
    }
    /// `sum_y eq(r, y) eq(coins, y + k)` over the rows of each high block.
    fn at(r: &[Ef; ROW_LOG], coins: &[Ef; COINS], k: usize) -> [Ef; 2] {
        let mut d = [Ef::ONE, Ef::ZERO];
        for b in 0..COINS {
            let kb = k >> b & 1;
            let mut next = [Ef::ZERO; 2];
            for (carry, &v) in d.iter().enumerate() {
                for y in 0..2 {
                    let s = y + kb + carry;
                    next[s >> 1] += v * bit(r[b], y) * bit(coins[b], s & 1);
                }
            }
            d = next;
        }
        let hi = |h: usize| bit(r[COINS], h);
        [hi(0) * d[0], hi(1) * d[0] + hi(0) * d[1]]
    }
}

/// Verify the outer proof for the core machine at the [`PRODUCTION`]
/// schedule and return the published RVM values. A proof of
/// [`MAX_BYTES`] bytes or more is refused before it is read, as L1 refuses
/// it.
///
/// # Errors
/// Rejects a proof that is too long, invalid public inputs, a failed native
/// replay, zerocheck, claims or opening.
pub fn verify(public: PublicInputs, bytes: &[u8]) -> Result<Publics> {
    if bytes.len() >= MAX_BYTES {
        return Err(Error::ProofTooLarge {
            len: bytes.len(),
            max: MAX_BYTES,
        });
    }
    verify_with(&PRODUCTION, public, bytes)
}

/// Observer of the intermediate values of [`verify_probed`], so that a port
/// of the verifier can be compared with it stage by stage. The unit probe
/// records nothing.
pub(crate) trait Probe {
    /// Extension elements computed under `name`.
    fn fields(&mut self, _name: &'static str, _values: &[Ef]) {}
    /// Bytes computed under `name`.
    fn bytes(&mut self, _name: &'static str, _values: &[u8]) {}
}

impl Probe for () {}

/// [`verify`] at any schedule, for tests with cheap parameters.
pub(crate) fn verify_with(
    params: &beep::Params,
    public: PublicInputs,
    bytes: &[u8],
) -> Result<Publics> {
    verify_probed(params, public, bytes, &mut ())
}

/// [`verify_with`], reporting intermediate values to `probe`.
#[expect(clippy::too_many_lines, reason = "one fixed verification order")]
pub(crate) fn verify_probed(
    params: &beep::Params,
    public: PublicInputs,
    bytes: &[u8],
    probe: &mut impl Probe,
) -> Result<Publics> {
    let key = Key::CORE_SHRINK;
    let (root, tail) = bytes.split_first_chunk::<32>().ok_or(Error::Encoding)?;
    let (raw, tail) = tail.split_at_checked(Publics::LEN).ok_or(Error::Encoding)?;
    let (y0, tail) = tail
        .split_first_chunk::<DEEP_BYTES>()
        .ok_or(Error::Encoding)?;
    let (zero, pcs) = tail.split_at_checked(ZERO_BYTES).ok_or(Error::Encoding)?;
    let p = Publics::decode(raw)?;
    let words = public_words(public);
    let replay = native::replay(&key, &words, &p)?;
    probe.fields("replay.statement", &replay.statement);
    probe.fields("replay.value", &[replay.value]);
    probe.fields("replay.sum", &[replay.sum]);
    probe.fields("replay.leaf", &[replay.leaf]);
    probe.fields("replay.zc", replay.zc.as_flattened());
    probe.fields("replay.air", &[replay.air]);
    probe.fields("replay.sc", replay.sc.as_flattened());
    probe.fields("replay.ood", &[replay.ood]);
    probe.fields("replay.answers", replay.answers.as_flattened());
    probe.fields("replay.terms0", &replay.terms0);
    probe.fields("replay.terms1", &replay.terms1);
    probe.fields("replay.terminal", &[replay.terminal]);
    let mut t = Outer::transcript(params, public, root, raw)?;
    probe.bytes("transcript.publics", &t.state());
    let deep = beep::read_deep_rows::<KH, { Outer::K0 }>(&mut t, y0)?;
    probe.bytes("transcript.deep", &t.state());
    let (alpha, rho) = Outer::challenges(&mut t)?;
    probe.fields("alpha", &[alpha]);
    probe.fields("rho", &rho);
    let mut fields = zero
        .as_chunks::<24>()
        .0
        .iter()
        .map(|w| Ef::from_be_bytes(w).ok_or(Error::Encoding));
    let mut claim = Ef::ZERO;
    let mut point = [Ef::ZERO; ROUNDS];
    for (j, (x, &e)) in (0u32..).zip(point.iter_mut().zip(&rho)) {
        let mut msg = [Ef::ZERO; DEGREE];
        for m in &mut msg {
            *m = fields.next().ok_or(Error::Encoding)??;
        }
        t.absorb_fields(b"round", j, &msg)?;
        let r = t.challenge_field(b"coin", j)?;
        let mut power = Ef::ONE;
        for &c in &msg {
            power *= r;
            claim += c * (power - e);
        }
        *x = r;
    }
    let mut open = [Ef::ZERO; OPENINGS];
    for x in &mut open {
        *x = fields.next().ok_or(Error::Encoding)??;
    }
    let cur: &[Ef; COLS] = open.first_chunk().ok_or(Error::Encoding)?;
    let next: [Ef; NEXT.len()] = core::array::from_fn(|i| open[COLS + i]);
    let shift: [Ef; SHIFT.len()] = core::array::from_fn(|i| open[COLS + NEXT.len() + i]);
    probe.fields("point", &point);
    probe.fields("claim", &[claim]);
    let s = select::evaluate(&point);
    probe.fields("selectors", &s);
    let consts = Consts::new(p.coins, p.roots);
    let relation = air::evaluate(cur, &next, &shift, &s, &consts, alpha);
    probe.fields("relation", &[relation]);
    if relation != claim {
        return Err(Error::Relation);
    }
    t.absorb_fields(b"stage-b-rvm/opening", 0, &open)?;
    let delta = t.challenge_field(b"delta", 0)?;
    probe.fields("delta", &[delta]);
    let mut value = Ef::ZERO;
    let mut power = Ef::ONE;
    for &x in &open {
        value += power * x;
        power *= delta;
    }
    let w0 = power;
    let pos = Positions::new();
    let mut values = Values(Ef::ZERO);
    claims::emit(&pos, &replay, &p, w0, delta, &mut values);
    probe.fields("openings.value", &[value]);
    probe.fields("claims.value", &[values.0]);
    value += values.0;
    probe.bytes("transcript.beep", &t.state());
    let mut kernel = None;
    beep::verify_rows::<KH, { Outer::K0 }, COINS>(
        params,
        &mut t,
        root,
        &deep,
        value,
        pcs,
        |coins: &[Ef; COINS], poly: &[Ef; FINAL]| {
            let k = [0, 1, 3].map(|k| Kernel::at(&point, coins, k));
            let mut total = Ef::ZERO;
            let mut power = Ef::ONE;
            for (col, off) in Kernel::offsets() {
                let kernel = &k[if off == 0 {
                    0
                } else if off == 1 {
                    1
                } else {
                    2
                }];
                let v: Ef = (0..2).map(|h| poly[h + 2 * col] * kernel[h]).sum();
                total += power * v;
                power *= delta;
            }
            let mut sink = Folded {
                eq: Eq11::new(coins),
                poly,
                total,
            };
            let rows = sink.total;
            claims::emit(&pos, &replay, &p, w0, delta, &mut sink);
            kernel = Some((*coins, *poly, rows, sink.total));
            Ok(sink.total)
        },
    )?;
    if let Some((coins, poly, rows, total)) = kernel {
        probe.fields("kernel.coins", &coins);
        probe.fields("kernel.poly", &poly);
        probe.fields("kernel.rows", &[rows]);
        probe.fields("kernel.total", &[total]);
    }
    Ok(p)
}

#[cfg(all(test, feature = "prover"))]
mod arithmetic;
