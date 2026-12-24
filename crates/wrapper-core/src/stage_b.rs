//! Single-tree Keccak proof of the narrow Stage A verifier trace.
//!
//! Wire format: witness root, published Stage A values, the BEEP row answers
//! at the round-0 out-of-domain points, eleven zerocheck messages of eight
//! coefficients, 89 openings and the BEEP opening of one batched functional.
use super::{Digest, PublicInputs, WrapMode, ZkVmId, mini::Error, stage_a};
use starkryoshka_beep::{self as beep, COINS, DEEP_BYTES, FINAL};
use starkryoshka_circuit_dsl::{
    decode,
    stage_b::{
        DEGREE, Publics, ROUNDS,
        air::{self, Consts},
        claims::{self, Pattern, Sink, Statement},
        layout::{COLS, NEXT, OPENINGS, ROW_LOG, SHIFT, Shape},
        select,
    },
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::{Domain, Hasher, Keccak256Hasher as K, Transcript};
type Result<T> = core::result::Result<T, Error>;

/// Bytes of the zerocheck messages and openings.
pub const ZERO_BYTES: usize = (ROUNDS * DEGREE + OPENINGS) * 24;

/// Power of the batching coin on the slot-zero claim `T[0] = words[0]`:
/// one past the largest power of the openings and linear claims
/// (`functionalDegree + 1` in `tarn/stage-b/src/Params.lean`).
pub const SLOT_ZERO_POWER: u64 = 1768;

/// Folded low row bits: ten BEEP coins.
const BLOCK: usize = 1 << COINS;

/// Verifier-selected inner policy. The outer layer is always public.
#[derive(Clone, Copy)]
pub struct Policy {
    inner: stage_a::Policy,
    mode: WrapMode,
    fast: bool,
}

/// Canonical program key and output words of the fixed demonstration.
///
/// # Errors
/// Rejects other adapters and noncanonical words.
pub fn words(public: PublicInputs) -> Result<[Fp; 8]> {
    if public.zkvm_id != ZkVmId::Zisk {
        return Err(Error::Statement);
    }
    let key = decode(&public.program_vkey).ok_or(Error::Statement)?;
    let output = decode(&public.public_values_hash).ok_or(Error::Statement)?;
    let mut out = [Fp::ZERO; 8];
    out[..4].copy_from_slice(&key);
    out[4..].copy_from_slice(&output);
    Ok(out)
}

#[cfg(feature = "prover")]
struct Dense<'a>(&'a mut [Ef], Ef);
#[cfg(feature = "prover")]
impl Sink for Dense<'_> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        use starkryoshka_circuit_dsl::stage_b::layout::slot;
        pattern.each(|col, w| self.0[slot(row, col)] += coef * w);
    }
    fn value(&mut self, v: Ef) {
        self.1 += v;
    }
}

struct Values(Ef);
impl Sink for Values {
    fn term(&mut self, _: usize, _: Pattern, _: Ef) {}
    fn value(&mut self, v: Ef) {
        self.0 += v;
    }
}

// Evaluate row terms against the final polynomial: eq over the ten low row
// bits times the final coefficient at `row / 1024 + 2 col`.
struct Folded<'a> {
    eq: Eq10,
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

/// `eq(coins, i)` for `i < 2^10` as two tables over five bits each.
struct Eq10([Ef; 32], [Ef; 32]);
impl Eq10 {
    fn new(coins: &[Ef; COINS]) -> Self {
        let lo: [Ef; 5] = core::array::from_fn(|i| coins[i]);
        let hi: [Ef; 5] = core::array::from_fn(|i| coins[5 + i]);
        Self(beep::eq_table(&lo), beep::eq_table(&hi))
    }
    fn at(&self, i: usize) -> Ef {
        self.0[i % 32] * self.1[(i / 32) % 32]
    }
}

fn bit(r: Ef, b: usize) -> Ef {
    if b == 1 { r } else { Ef::ONE - r }
}

/// `sum_y eq(r, y) eq(coins, y + k)` over the rows of each high block.
fn kernel(r: &[Ef; ROW_LOG], coins: &[Ef; COINS], k: usize) -> [Ef; 2] {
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

impl Policy {
    /// Select production parameters for both stages.
    #[must_use]
    pub const fn new(inner: WrapMode) -> Self {
        Self {
            inner: stage_a::Policy::new(inner),
            mode: inner,
            fast: false,
        }
    }
    /// Test-only reduced schedules for both stages.
    #[cfg(feature = "test-vectors")]
    #[must_use]
    pub const fn test_only(inner: WrapMode) -> Self {
        Self {
            inner: stage_a::Policy::test_only(inner),
            mode: inner,
            fast: true,
        }
    }
    /// Inner policy whose proofs this policy wraps.
    #[must_use]
    pub const fn inner(self) -> stage_a::Policy {
        self.inner
    }
    /// BEEP schedule of the outer proof.
    #[must_use]
    pub const fn schedule(self) -> beep::Params {
        if self.fast {
            beep::Params::TEST
        } else {
            beep::Params::PRODUCTION
        }
    }
    /// Fixed layout of the inner schedule.
    /// # Errors
    /// Rejects an unsupported inner schedule.
    pub fn shape(self) -> Result<Shape> {
        Shape::new(self.inner.schedule()).map_err(|_| Error::Statement)
    }
    fn statement(self, public: PublicInputs) -> Result<Statement<'static>> {
        Ok(Statement {
            params: self.inner.schedule(),
            capacity: self.inner.capacity()?,
            words: words(public)?,
        })
    }
    fn transcript(
        self,
        public: PublicInputs,
        root: &Digest,
        publics: &[u8],
    ) -> Result<Transcript<K>> {
        let p = self.schedule();
        let a = self.inner.schedule();
        let mut bytes = [0; 65];
        bytes[0] = public.zkvm_id as u8;
        bytes[1..33].copy_from_slice(&public.program_vkey);
        bytes[33..].copy_from_slice(&public.public_values_hash);
        let schedule = [
            p.domain_log[0].to_be_bytes(),
            p.domain_log[1].to_be_bytes(),
            p.work[0].to_be_bytes(),
            p.work[1].to_be_bytes(),
        ];
        let queries = [
            u8::try_from(p.queries[0]).map_err(|_| Error::Statement)?,
            u8::try_from(p.queries[1]).map_err(|_| Error::Statement)?,
        ];
        let context = K::hash(
            Domain::Init,
            &[
                b"starkryoshka/stage-b/air/v2/beep",
                &[self.mode as u8, u8::from(self.fast)],
                &bytes,
                schedule.as_flattened(),
                &queries,
                &a.log_inv_rate.to_be_bytes(),
                a.num_queries,
                a.grinding_bits_queries,
                root,
            ],
        )?;
        let mut t = Transcript::<K>::init_with_mode(0, 0, 0, context, [0; 32], b"stage-b/air")?;
        t.absorb(b"publics", 0, publics)?;
        Ok(t)
    }
    // Reject degenerate challenges exactly as the native Stage A verifier.
    fn admissible(shape: &Shape, p: &Publics) -> Result<()> {
        let shift = Ef::BASE_GENERATOR.pow(1 << shape.domain[1]);
        let bad = p.ood.pow(1 << (shape.n - 5)) == Ef::ONE
            || p.ood.pow(1 << shape.domain[1]) == shift
            || (shape.zk
                && (p.rho == Ef::ZERO
                    || p.eta == Ef::ZERO
                    || p.coins[0] == Ef::ZERO
                    || p.coins[0] == Ef::ONE));
        if bad {
            return Err(Error::Statement);
        }
        Ok(())
    }
    /// Verify the outer proof without allocating or receiving the inner proof.
    /// # Errors
    /// Rejects invalid public inputs, reductions, claims or PCS proofs.
    pub fn verify(self, public: PublicInputs, bytes: &[u8]) -> Result<()> {
        let shape = self.shape()?;
        let st = self.statement(public)?;
        let (root, tail) = bytes.split_first_chunk::<32>().ok_or(Error::Encoding)?;
        let (raw, tail) = tail
            .split_at_checked(Publics::len(shape.zk, shape.n))
            .ok_or(Error::Encoding)?;
        let (y0, tail) = tail
            .split_first_chunk::<DEEP_BYTES>()
            .ok_or(Error::Encoding)?;
        let (zero, pcs) = tail.split_at_checked(ZERO_BYTES).ok_or(Error::Encoding)?;
        let publics = Publics::decode(shape.zk, shape.n, raw).map_err(|_| Error::Encoding)?;
        Self::admissible(&shape, &publics)?;
        let mut t = self.transcript(public, root, raw)?;
        let deep = beep::read_deep(&mut t, y0)?;
        let alpha = t.challenge_field(b"alpha", 0)?;
        let mut rho = [Ef::ZERO; ROUNDS];
        for (j, x) in (0u32..).zip(&mut rho) {
            *x = t.challenge_field(b"rho", j)?;
        }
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
        let s = select::evaluate(&shape, &point);
        let consts = Consts::new(&shape, publics.coins, publics.roots);
        if air::evaluate(cur, &next, &shift, &s, &consts, alpha) != claim {
            return Err(Error::Statement);
        }
        t.absorb_fields(b"stage-b/opening", 0, &open)?;
        let delta = t.challenge_field(b"delta", 0)?;
        let mut value = Ef::ZERO;
        let mut power = Ef::ONE;
        for &x in &open {
            value += power * x;
            power *= delta;
        }
        let w0 = power;
        let mut values = Values(Ef::ZERO);
        claims::emit(&shape, &st, &publics, w0, delta, &mut values);
        value += values.0;
        let slot = delta.pow(SLOT_ZERO_POWER);
        value += slot * Ef::from_base(st.words[0]);
        Ok(beep::verify(
            &self.schedule(),
            &mut t,
            root,
            &deep,
            value,
            pcs,
            |coins: &[Ef; COINS], poly: &[Ef; FINAL]| {
                let k = [0, 1, 3].map(|k| kernel(&point, coins, k));
                let eq = Eq10::new(coins);
                let mut total = slot * eq.at(0) * poly[0];
                let mut power = Ef::ONE;
                let mut add = |col: usize, kernel: &[Ef; 2]| {
                    let v: Ef = (0..2).map(|h| poly[h + 2 * col] * kernel[h]).sum();
                    total += power * v;
                    power *= delta;
                };
                for col in 0..COLS {
                    add(col, &k[0]);
                }
                for &col in &NEXT {
                    add(col, &k[1]);
                }
                for &col in &SHIFT {
                    add(col, &k[2]);
                }
                let mut sink = Folded { eq, poly, total };
                claims::emit(&shape, &st, &publics, w0, delta, &mut sink);
                Ok(sink.total)
            },
        )?)
    }
    /// Assign, constrain and wrap a compact Stage A proof.
    /// # Errors
    /// Rejects invalid inner proofs, unsatisfied traces and failed openings.
    #[cfg(feature = "prover")]
    pub fn prove(self, public: PublicInputs, inner: &[u8]) -> Result<Vec<u8>> {
        use starkryoshka_circuit_dsl::stage_b::{build, eq_table, layout::slot, prove_zerocheck};
        self.inner.verify(public, inner)?;
        let shape = self.shape()?;
        let st = self.statement(public)?;
        let witness = build(&shape, &st, inner).map_err(|_| Error::Statement)?;
        let publics = witness.publics;
        let oracle = beep::Committed::<K>::new(self.schedule(), &witness.table)?;
        let root = oracle.root();
        let mut raw = Vec::new();
        publics.encode(shape.zk, shape.n, &mut raw);
        let mut t = self.transcript(public, &root, &raw)?;
        let (deep, y0) = oracle.deep(&mut t)?;
        let alpha = t.challenge_field(b"alpha", 0)?;
        let mut rho = [Ef::ZERO; ROUNDS];
        for (j, x) in (0u32..).zip(&mut rho) {
            *x = t.challenge_field(b"rho", j)?;
        }
        let consts = Consts::new(&shape, publics.coins, publics.roots);
        let mut j = 0u32;
        let mut failed = None;
        let z = prove_zerocheck(&witness.table, &shape, &consts, alpha, &rho, |msg| {
            let r = t
                .absorb_fields(b"round", j, msg)
                .and_then(|()| t.challenge_field(b"coin", j));
            j += 1;
            r.unwrap_or_else(|e| {
                failed = Some(e);
                Ef::ZERO
            })
        })
        .map_err(|_| Error::Statement)?;
        if let Some(e) = failed {
            return Err(e.into());
        }
        t.absorb_fields(b"stage-b/opening", 0, &z.openings)?;
        let delta = t.challenge_field(b"delta", 0)?;
        let eq = eq_table(&z.point);
        let mut weights = vec![Ef::ZERO; 1 << 17];
        let mut value = Ef::ZERO;
        let mut power = Ef::ONE;
        let offsets = (0..COLS)
            .map(|c| (c, 0))
            .chain(NEXT.iter().map(|&c| (c, 1)))
            .chain(SHIFT.iter().map(|&c| (c, 3)));
        for ((col, k), &x) in offsets.zip(&z.openings) {
            for row in k..eq.len() {
                weights[slot(row, col)] += power * eq[row - k];
            }
            value += power * x;
            power *= delta;
        }
        let mut dense = Dense(&mut weights, Ef::ZERO);
        claims::emit(&shape, &st, &publics, power, delta, &mut dense);
        value += dense.1;
        let slot0 = delta.pow(SLOT_ZERO_POWER);
        weights[0] += slot0;
        value += slot0 * Ef::from_base(st.words[0]);
        let pcs = oracle.open(&mut t, &deep, &weights, value)?;
        let mut out = root.to_vec();
        out.extend(raw);
        out.extend(y0);
        for m in &z.messages {
            for x in m {
                out.extend(x.to_be_bytes());
            }
        }
        for x in &z.openings {
            out.extend(x.to_be_bytes());
        }
        out.extend(pcs);
        Ok(out)
    }
    /// Assign the table of a compact Stage A proof without proving.
    /// # Errors
    /// Rejects malformed inner proofs.
    #[cfg(feature = "prover")]
    #[doc(hidden)]
    pub fn witness(
        self,
        public: PublicInputs,
        inner: &[u8],
    ) -> Result<(
        Shape,
        Statement<'static>,
        starkryoshka_circuit_dsl::stage_b::Witness,
    )> {
        let shape = self.shape()?;
        let st = self.statement(public)?;
        let w = starkryoshka_circuit_dsl::stage_b::build(&shape, &st, inner)
            .map_err(|_| Error::Statement)?;
        Ok((shape, st, w))
    }
}
