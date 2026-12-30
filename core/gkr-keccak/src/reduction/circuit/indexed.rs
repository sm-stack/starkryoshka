//! The static incidence table is public. Its two sumchecks operate only on
//! addresses, selectors and transcript challenges. No wire values enter them.
use super::{
    Blueprint, Channel, Claim, Duplex, E, ENDPOINT, Game, HashSuite, PcsClaim, Result, WIDTH,
    check, dot, eq_kernel, finish, powers, sample, shared, wire_sum,
};
use crate::{
    Proof,
    reduction::{Reader, record_claim},
};
use alloc::vec::Vec;
use starkryoshka_leanpcs::{K, PcsError, eq_eval, shake320};
#[cfg(feature = "prover")]
mod index;
#[cfg(feature = "prover")]
mod packed;
#[cfg(feature = "prover")]
pub use index::BlueprintKey;
mod sum;
use core::array::from_fn;
use sum::{Gate, equal, public_sum};

const DOMAIN: u64 = 0x4c45_414e_0000_0008;

/// Trusted public parameters. Keep these independently of the proof.
#[derive(Clone, Copy, Debug)]
pub struct BlueprintVk<H: HashSuite> {
    key: [u8; 40],
    root: H::Root,
    log_batch: usize,
    extra: usize,
    public: usize,
    index_n: usize,
}

/// A fresh masked proof with a single paired opening of both commitments.
#[derive(Clone)]
pub struct SuccinctProof<H: HashSuite> {
    /// The two reductions share this transcript.
    pub proof: Proof<H>,
}
impl<H: HashSuite> BlueprintVk<H> {
    /// Domain-separated SHAKE256-320 commitment to the program, shape and index root.
    #[must_use]
    pub fn commitment(&self) -> [u8; 40] {
        self.key
    }
    /// Public WHIR root, fixed across proofs.
    pub fn index_root(&self) -> H::Root {
        self.root
    }
    /// Logarithm of the logical public table size before embedding.
    pub fn index_n(&self) -> usize {
        self.index_n
    }
    /// Common WHIR dimension. Reserve at least one disjoint selector bit.
    pub fn committed_n(&self) -> usize {
        let log = crate::packed_len(1 << self.log_batch).ilog2() as usize;
        (log + 4 - usize::from(crate::half_share(log))).max(self.index_n + 1)
    }
    /// Fixed metadata absorbed after the key.
    pub fn header(&self) -> E {
        E::new(
            self.public as u64,
            self.committed_n() as u64,
            self.index_n as u64,
        )
    }
    /// Reconstruct a trusted key from public parameters. Compare the resulting
    /// commitment against the independently pinned one before verification.
    /// # Errors
    /// Rejects unsupported shapes.
    pub fn from_parts(
        program: [u8; 40],
        root: H::Root,
        batch: usize,
        extra: usize,
        public: usize,
        index_n: usize,
    ) -> Result<Self> {
        check(
            (64..=4096).contains(&batch)
                && batch.is_power_of_two()
                && extra <= batch
                && public <= 32 * batch
                && (16..=26).contains(&index_n),
            PcsError::InvalidCircuitShape,
        )?;
        let mut data = b"binary-circuit/index/v2".to_vec();
        data.extend(program);
        for x in [H::LOG_INV_RATE, batch, extra, public, index_n] {
            data.extend((x as u64).to_le_bytes());
        }
        data.extend(H::Sponge::encode(root).as_ref());
        Ok(Self {
            key: shake320(&data),
            root,
            log_batch: batch.ilog2() as usize,
            extra,
            public,
            index_n,
        })
    }
    /// Check the program and index openings without loading the blueprint.
    /// # Errors
    /// Rejects incorrect statements, invalid reductions and non-exact proof framing.
    pub fn verify_succinct(&self, public: &[u64], proof: &SuccinctProof<H>) -> Result<()> {
        let mut reader = Reader(&proof.proof.stream);
        let (masked, index) = self.reduce(public, proof.proof.root, &mut reader, None, &[])?;
        check(reader.0.is_empty(), PcsError::ProofNotConsumed)?;
        starkryoshka_leanpcs::verify_batched(
            [&record_claim(masked), &record_claim(index)],
            &proof.proof.opening,
        )
    }

    fn reduce(
        &self,
        public: &[u64],
        root: H::Root,
        io: &mut impl Channel,
        bp: Option<&Blueprint>,
        words: &[u64],
    ) -> Result<(PcsClaim<H>, PcsClaim<H>)> {
        check(public.len() == self.public, PcsError::PublicInputCount)?;
        let mut sponge = H::tagged(DOMAIN, (1 << 32) | H::LOG_INV_RATE as u64)?;
        for &chunk in self.key.as_chunks().0 {
            sponge.observe(E::from(K(u64::from_le_bytes(chunk))));
        }
        sponge.observe(self.header());
        let public: Vec<_> = public
            .iter()
            .map(|&v| {
                let k = K(v);
                #[cfg(feature = "witness")]
                let k = starkryoshka_leanpcs::witness::public(k);
                sponge.observe(E::from(k));
                k
            })
            .collect();
        #[cfg(feature = "witness")]
        if let Some(d) = H::Sponge::outer(root) {
            starkryoshka_leanpcs::witness::digest(d);
        }
        sponge.observe_root(root);
        let mut index = None;
        let masked = shared::<H, _>(
            self.log_batch + 6,
            root,
            io,
            sponge,
            self.extra,
            true,
            |game, output, lanes| {
                let (w, claim) = self.wiring(game, output, lanes, &public, bp, words)?;
                index = Some(claim);
                Ok(w)
            },
            &super::circuit_triples(),
        )?;
        let mut index = index.ok_or(PcsError::UncommittedColumn)?;
        let mut masked = masked;
        let n = self.committed_n();
        let extra = n - masked.n();
        let at = masked.n() - 7;
        masked
            .point
            .splice(at..at, core::iter::repeat_n(E::ZERO, extra));
        extend_point(&mut index.point, n);
        Ok((masked, index))
    }

    fn wiring<C: Channel, S: Duplex>(
        &self,
        game: &mut Game<'_, C, S>,
        output: &Claim,
        lanes: &[E],
        public: &[K],
        bp: Option<&Blueprint>,
        words: &[u64],
    ) -> Result<(Claim, PcsClaim<H>)> {
        let z_point = if self.extra == 0 {
            game.draw(6)
        } else {
            output.point[..6].to_vec()
        };
        let mut z = eq_kernel(&z_point);
        let alpha = sample(&mut game.sponge);
        let pin = sample(&mut game.sponge);
        let scale = if self.extra == 0 {
            E::ZERO
        } else {
            sample(&mut game.sponge)
        };
        let (mut weights, literal) = bp.map_or_else(
            || (Vec::new(), E::ZERO),
            |bp| super::transpose(bp, &[], &z, alpha, Some(pin)),
        );
        // Commit the constant term before sampling any wiring coordinates.
        let [literal] = game.send_public([literal])?;
        let pins = public
            .iter()
            .rev()
            .fold(E::ZERO, |a, &v| a * alpha + E::from(v));
        let mut target = literal + pin * pins;
        if self.extra > 0 {
            target += scale * output.value;
            game.ledger.pending.add(&output.delta, scale);
            if let Some(bp) = bp {
                super::add_outputs(bp, &mut weights, output, scale);
            }
        }
        z.extend((0..64).map(|i| E::from(K(1 << i))));
        let (point, end, row) = wire_sum(game, target, self.log_batch + 6, &weights, &z)?;
        let v = game.masked::<32>(ENDPOINT, &row)?;
        let coefficients = from_fn(|i| row[32 + i]);
        // The ideal transcript has no witness rows. Reproduce the public
        // endpoint directly from the layout and sampled point.
        #[cfg(all(test, feature = "prover"))]
        let coefficients = if bp.is_some() && game.io.table().is_empty() {
            super::endpoint(&point, &weights, &z)
        } else {
            coefficients
        };
        let w = game.send_public::<WIDTH>(coefficients)?;
        let beta = sample(&mut game.sponge);
        let mix = sample(&mut game.sponge);
        let width = if self.log_batch >= 8 { 30 } else { 32 };
        let ez = eq_kernel(&point[..6]);
        let factor = dot(&ez, &z);
        let slot = &point[6..];
        let zero: E = slot.iter().map(|&x| E::ONE + x).product();
        // The bitness diagonal is a geometric series over the slot bits.
        let mut step = alpha.pow(width as u64);
        let mut diagonal = factor;
        for &r in slot {
            diagonal *= E::ONE + r + r * step;
            step = step.square();
        }
        let mut sparse = w;
        for (i, a) in powers::<32>(alpha).into_iter().take(width).enumerate() {
            sparse[i] += a * diagonal;
            sparse[32 + i] += a * diagonal;
        }
        if self.extra > 0 {
            let k = scale * factor * eq_eval(slot, &output.point[6..])?;
            for i in 0..4 {
                sparse[26 + i] += k * output.lanes[i];
            }
        }
        let claim = zero * (dot(&sparse, &powers::<WIDTH>(beta)) + mix * literal);
        let byte = zero * eq_eval(&point[..3], &z_point[..3])?;
        let params = Factors::new(
            alpha,
            beta,
            slot,
            &output.point[6..],
            lanes,
            &point[..6],
            &z_point,
            &[
                zero * factor,
                zero * ez[0],
                zero * ez[63],
                zero * dot(&ez, &z[1..64]),
                zero * pin * dot(&ez, &z[64..]),
                zero,
                zero,
                byte,
                mix,
                zero * scale * factor,
                byte * (E::ONE + point[3] + z_point[3]),
                byte * (point[3] + z_point[3]),
            ],
        );
        let index = params.prove::<H>(game, words, self.index_n, claim, self.root)?;
        Ok((finish(game, width, point, end, &v, &w), index))
    }
}

// Coordinates are LSB first. Skip the high row bit (quadrant parity)
// and, when possible, also the low lane bit. Missing high bits are zero.
fn extend_point(point: &mut Vec<E>, n: usize) {
    let selectors = (n - point.len()).min(2);
    point.resize(n - selectors, E::ZERO);
    point.splice(n - 7..n - 7, core::iter::repeat_n(E::ZERO, selectors));
}

// Products of at most seven affine functions of address bits. The first
// sumcheck uses the MLE of each product. The second reduces all those MLEs
// to one common evaluation of the bit columns of the index.
const GROUPS: usize = 23;
const RANGES: [(usize, usize); 13] = [
    (0, 7),
    (7, 14),
    (14, 20), // alpha
    (20, 26),
    (26, 32),
    (32, 39), // slot and lane
    (39, 42),
    (42, 45),
    (45, 48),
    (48, 51), // low/high source and destination
    (51, 57),
    (57, 63),
    (63, 68), // extra output address
];
const COLS: usize = 77; // 68 factors, seven projection selectors, byte value and equality
struct Factors {
    affine: [(E, E); 68],
    coeff: [E; 12],
    byte: [E; 8],
}
fn incidence<A: Gate>(v: &[E; GROUPS]) -> E {
    let m = A::mul;
    let a = A::add;
    let alpha = m(m(v[0], v[1]), v[2]);
    let slot = m(m(v[3], v[4]), v[5]);
    let src = || m(v[6], v[7]);
    let word = a(v[13], A::selected(v[14], src));
    let patch = a(
        A::selected(v[15], || m(src(), m(v[8], v[9]))),
        A::selected(v[16], || m(v[7], v[9])),
    );
    let pair = A::selected(v[19], || m(v[21], v[22]));
    let literal = A::selected(v[17], || m(v[9], v[20]));
    let value = a(a(word, patch), a(pair, literal));
    let output = A::selected(v[18], || m(m(v[10], v[11]), v[12]));
    m(slot, a(m(alpha, value), output))
}
fn products<A: Gate>(row: &[E; COLS]) -> [E; GROUPS] {
    from_fn(|i| {
        if i < 13 {
            let (start, end) = RANGES[i];
            row[start + 1..end].iter().copied().fold(row[start], A::mul)
        } else if i == 21 {
            A::mul(row[43], row[44])
        } else if i == 22 {
            A::mul(row[49], row[50])
        } else {
            row[68 + i - 13]
        }
    })
}
fn combine<A: Gate>(row: &[E; COLS], scales: &[E; GROUPS]) -> E {
    let p = products::<A>(row);
    A::mul(
        row[76],
        (0..GROUPS).fold(E::ZERO, |a, i| A::add(a, A::mul(scales[i], p[i]))),
    )
}

impl Factors {
    #[allow(
        clippy::too_many_arguments,
        reason = "the independent transcript coordinates of the incidence tensor"
    )]
    fn new(
        alpha: E,
        beta: E,
        slot: &[E],
        batch: &[E],
        lanes: &[E],
        src: &[E],
        dst: &[E],
        coeff: &[E; 12],
    ) -> Self {
        let mut affine = [(E::ONE, E::ONE); 68];
        for (range, mut power) in [(0..20, alpha), (32..39, beta)] {
            for i in range {
                affine[i] = (E::ONE, power);
                power = power.square();
            }
        }
        for (offset, p) in [(20, slot), (39, src), (45, dst), (51, batch), (63, lanes)] {
            for (i, &x) in p.iter().enumerate() {
                affine[offset + i] = (E::ONE + x, x);
            }
        }
        let low = eq_kernel(&dst[..3]);
        Self {
            affine,
            coeff: *coeff,
            byte: from_fn(|i| low[i]),
        }
    }
    fn terminal(&self, bits: &[E; 64], eq: E) -> [E; COLS] {
        let mut row = [E::ZERO; COLS];
        for (i, &(a, b)) in self.affine.iter().enumerate() {
            row[i] = a + (a + b) * bits[if i < 51 { i } else { i - 51 }];
        }
        for (i, &k) in self.coeff.iter().enumerate() {
            row[68 + i.saturating_sub(4).min(6)] += k * bits[51 + i];
        }
        row[75] = dot(&self.byte, &bits[39..47]);
        row[76] = eq;
        row
    }
    fn prove<H: HashSuite>(
        &self,
        game: &mut Game<'_, impl Channel, impl Duplex>,
        words: &[u64],
        n: usize,
        claim: E,
        root: H::Root,
    ) -> Result<PcsClaim<H>> {
        #[cfg(not(feature = "prover"))]
        let _ = words;
        #[cfg(feature = "prover")]
        use {crate::prover::kernels, rayon::prelude::*, sum::Fast};
        #[cfg(feature = "prover")]
        let (mut r, claim, rows) = self.incidence_prefix(game, words, claim)?;
        #[cfg(not(feature = "prover"))]
        let (mut r, rows) = (Vec::new(), Vec::new());
        #[cfg(feature = "prover")]
        let evaluate = incidence::<Fast>;
        #[cfg(not(feature = "prover"))]
        let evaluate = incidence::<sum::Native>;
        let (suffix, end, row) =
            public_sum::<GROUPS, 11>(game, n - r.len(), claim, rows, evaluate)?;
        r.extend(suffix);
        let v = game.send_public(row)?;
        equal(end, incidence::<sum::Native>(&v))?;
        let scales = powers::<GROUPS>(sample(&mut game.sponge));
        let claim = dot(&scales, &v);
        #[cfg(feature = "prover")]
        let (mut p, claim, rows) = self.prefix(game, words, &r, &scales, claim)?;
        #[cfg(not(feature = "prover"))]
        let (mut p, rows) = (Vec::new(), Vec::new());
        #[cfg(feature = "prover")]
        let evaluate = |row: &[E; COLS]| combine::<Fast>(row, &scales);
        #[cfg(not(feature = "prover"))]
        let evaluate = |row: &[E; COLS]| combine::<sum::Native>(row, &scales);
        let (suffix, end, _) = public_sum::<COLS, 8>(game, n - p.len(), claim, rows, evaluate)?;
        p.extend(suffix);
        #[cfg(feature = "prover")]
        let bits = if words.is_empty() {
            [E::ZERO; 64]
        } else {
            words
                .par_iter()
                .zip(kernels::kernel(&p))
                .fold(
                    || [E::ZERO; 64],
                    |mut acc, (&word, e)| {
                        let mut x = word;
                        while x != 0 {
                            let i = x.trailing_zeros() as usize;
                            acc[i] = kernels::xor(acc[i], e);
                            x &= x - 1;
                        }
                        acc
                    },
                )
                .reduce(
                    || [E::ZERO; 64],
                    |a, b| from_fn(|i| kernels::xor(a[i], b[i])),
                )
        };
        #[cfg(not(feature = "prover"))]
        let bits = [E::ZERO; 64];
        let bits = game.send_public(bits)?;
        equal(
            end,
            combine::<sum::Native>(&self.terminal(&bits, eq_eval(&r, &p)?), &scales),
        )?;
        let coins = from_fn(|_| sample(&mut game.sponge));
        let (target, weight) =
            starkryoshka_leanvm_verifier::ring_switch_challenges(p.clone(), &bits, &coins);
        #[cfg(feature = "prover")]
        let (mut point, target, rows) = if words.is_empty() {
            (Vec::new(), target, Vec::new())
        } else {
            let mut claim = target;
            let (first, rows) =
                sum::ring_prefix(game, words, &kernels::ring_weights(&p, &coins), &mut claim)?;
            (alloc::vec![first], claim, rows)
        };
        #[cfg(not(feature = "prover"))]
        let (mut point, rows) = (Vec::new(), Vec::new());
        #[cfg(feature = "prover")]
        let product = kernels::mul;
        #[cfg(not(feature = "prover"))]
        let product = sum::Native::mul;
        let (suffix, end, row) =
            public_sum::<2, 2>(game, n - point.len(), target, rows, |v| product(v[0], v[1]))?;
        point.extend(suffix);
        let [value] = game.send_public([row[0]])?;
        equal(end, value * weight(&point)?)?;
        Ok(PcsClaim { root, point, value })
    }
}
