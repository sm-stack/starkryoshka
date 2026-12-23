//! Single-tree Keccak proof of the narrow Stage A verifier trace.
//!
//! Wire format: witness root, published Stage A values, eleven zerocheck
//! messages of eight coefficients, 89 openings and one direct WHIR opening.
use super::{Digest, PublicInputs, WhirParams, WrapMode, ZkVmId, mini::Error, stage_a};
use starkryoshka_circuit_dsl::{
    decode,
    stage_b::{
        DEGREE, Publics, ROUNDS,
        air::{self, Consts},
        claims::{self, Pattern, Sink, Statement},
        layout::{BLOCK, COLS, NEXT, OPENINGS, ROW_LOG, SHIFT, Shape},
        select,
    },
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::{Domain, Hasher, Keccak256Hasher as K, Transcript};
use starkryoshka_whir::WhirVerifier;
type Result<T> = core::result::Result<T, Error>;

/// Bytes of the zerocheck messages and openings.
pub const ZERO_BYTES: usize = (ROUNDS * DEGREE + OPENINGS) * 24;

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

// Evaluate row terms against the folded table: eq over the nine low row
// bits times the residual table at `row / 512 + 4 col`.
struct Folded<'a> {
    eq: [Ef; BLOCK],
    poly: &'a [Ef],
    total: Ef,
}
impl Sink for Folded<'_> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        let hi = row / BLOCK;
        let mut sum = Ef::ZERO;
        pattern.each(|col, w| sum += w * self.poly[hi + 4 * col]);
        self.total += coef * self.eq[row % BLOCK] * sum;
    }
    fn value(&mut self, _: Ef) {}
}

fn eq9(coins: &[Ef]) -> [Ef; BLOCK] {
    let mut t = [Ef::ZERO; BLOCK];
    t[0] = Ef::ONE;
    let mut size = 1;
    for &x in coins {
        for i in 0..size {
            let e = t[i] * x;
            t[i + size] = e;
            t[i] -= e;
        }
        size *= 2;
    }
    t
}

fn bit(r: Ef, b: usize) -> Ef {
    if b == 1 { r } else { Ef::ONE - r }
}

/// `sum_y eq(r, y) eq(coins, y + k)` over the rows of each high block.
fn kernel(r: &[Ef; ROW_LOG], coins: &[Ef], k: usize) -> [Ef; 4] {
    let mut d = [Ef::ONE, Ef::ZERO];
    for b in 0..9 {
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
    let hi = |h: usize| bit(r[9], h & 1) * bit(r[10], h >> 1);
    core::array::from_fn(|h| hi(h) * d[0] + if h > 0 { hi(h - 1) * d[1] } else { Ef::ZERO })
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
    /// Generated single-tree schedule.
    #[must_use]
    pub fn schedule(self) -> WhirParams<'static> {
        let mut p = stage_a::generated::OUTER;
        if self.fast {
            p.log_inv_rate = 4;
            p.num_queries = &[4, 3];
            p.grinding_bits_queries = &[8; 2];
        }
        p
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
        let context = K::hash(
            Domain::Init,
            &[
                b"starkryoshka/stage-b/air/v1/goldilocks3",
                &[self.mode as u8, u8::from(self.fast)],
                &bytes,
                &p.log_inv_rate.to_be_bytes(),
                p.folding_factors,
                p.num_queries,
                p.grinding_bits_queries,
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
        let (zero, pcs) = tail.split_at_checked(ZERO_BYTES).ok_or(Error::Encoding)?;
        let publics = Publics::decode(shape.zk, shape.n, raw).map_err(|_| Error::Encoding)?;
        Self::admissible(&shape, &publics)?;
        let mut t = self.transcript(public, root, raw)?;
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
        Ok(WhirVerifier::<K>::verify_direct_prefix(
            self.schedule(),
            t.state(),
            *root,
            Ef::from_base(st.words[0]),
            value,
            pcs,
            None,
            |coins, poly| {
                let k = [0, 1, 3].map(|k| kernel(&point, coins, k));
                let mut total = Ef::ZERO;
                let mut power = Ef::ONE;
                let mut add = |col: usize, kernel: &[Ef; 4]| {
                    let v: Ef = (0..4).map(|h| poly[h + 4 * col] * kernel[h]).sum();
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
                let mut sink = Folded {
                    eq: eq9(coins),
                    poly,
                    total,
                };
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
        use starkryoshka_whir::Committed;
        self.inner.verify(public, inner)?;
        let shape = self.shape()?;
        let st = self.statement(public)?;
        let witness = build(&shape, &st, inner).map_err(|_| Error::Statement)?;
        let publics = witness.publics;
        let oracle = Committed::<K>::new(self.schedule(), &witness.table, None)?;
        let root = oracle.roots().0;
        let mut raw = Vec::new();
        publics.encode(shape.zk, shape.n, &mut raw);
        let mut t = self.transcript(public, &root, &raw)?;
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
        let pcs = oracle
            .prove_direct_prefix(t.state(), &weights, Ef::from_base(st.words[0]), value, None)?
            .encode();
        let mut out = root.to_vec();
        out.extend(raw);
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
