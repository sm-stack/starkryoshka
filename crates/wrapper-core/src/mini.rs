//! Fixed n16 Goldilocks mini-circuit, independent of zkVM proof adapters.
use super::{
    Digest, Hasher, PublicInputs, SetupMode, Transcript, WhirParams, WhirVerifier, WrapMode,
    ZkVmId, n16,
};
use starkryoshka_circuit_dsl::{self as dsl, ROWS, WIDTH, WIRES};
use starkryoshka_field::Fp;
use starkryoshka_gkr::{Config, GkrVerifier, zerocheck::Gates};
use starkryoshka_transcript::protocol::{Coins, Suite};
use starkryoshka_transcript::{Keccak256Hasher as K, TranscriptError};
use starkryoshka_whir::{Claim, LinearClaim, Statement};
const MASK: usize = 283;
const TERMINALS: usize = WIDTH + 1;
// Aligned zero subcubes (free low bits, fixed high bits) covering
// blocks 27..31, columns 4..15, and the prefix before the mask.
const UNUSED: [(usize, usize); 4] = [(8, 27), (10, 7), (14, 1), (15, 1)];
const PREFIX: [(usize, usize); 8] = [
    (11, 0),
    (10, 2),
    (9, 6),
    (7, 28),
    (6, 58),
    (5, 118),
    (2, 952),
    (0, 3812),
];
const COUNT: usize = TERMINALS + UNUSED.len() + PREFIX.len();
const VERSION: &[u8] =
    b"starkryoshka/mini/v3/gl4-rf8-rp22-m4-d1234/12x16/3813/keccak256/n16-26-24-24";

/// Trusted policy. The circuit reserves adapter ID zero for this demo.
#[derive(Clone, Copy)]
pub struct Policy {
    /// Privacy policy.
    pub mode: WrapMode,
    /// Fixed data representation.
    pub setup: SetupMode,
    fast: bool,
}
/// Pre-authenticated fixed data supplied by the verifier.
#[derive(Clone, Copy, Default)]
pub struct Fixed<'a> {
    /// Zero for `DirectEval`.
    pub root: Digest,
    /// Exactly 512 nodes in tree mode, absent for `DirectEval`.
    pub frontier: Option<&'a [Digest]>,
}
/// Rejection at a particular layer of the wrapper.
#[derive(Debug)]
pub enum Error {
    /// Wrong adapter, noncanonical public value or wrong fixed evaluation.
    Statement,
    /// Truncated wire data.
    Encoding,
    /// Fiat-Shamir failure.
    Transcript(TranscriptError),
    /// GKR reduction failure.
    Gkr(starkryoshka_gkr::Error),
    /// WHIR authentication failure.
    Whir(starkryoshka_whir::Error),
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "mini wrapper {self:?}")
    }
}
impl core::error::Error for Error {}
impl From<TranscriptError> for Error {
    fn from(e: TranscriptError) -> Self {
        Self::Transcript(e)
    }
}
impl From<starkryoshka_gkr::Error> for Error {
    fn from(e: starkryoshka_gkr::Error) -> Self {
        Self::Gkr(e)
    }
}
impl From<starkryoshka_whir::Error> for Error {
    fn from(e: starkryoshka_whir::Error) -> Self {
        Self::Whir(e)
    }
}
type Result<T> = core::result::Result<T, Error>;

pub(crate) struct Opening<D = Digest> {
    points: [[Fp; 16]; COUNT],
    values: [Fp; COUNT],
    fixed: [Fp; COUNT],
    pub(crate) context: D,
    weights: [Fp; MASK + WIRES],
    value: Fp,
}
impl<D> Opening<D> {
    pub(crate) fn claims(&self) -> [Claim<'_>; COUNT] {
        core::array::from_fn(|i| Claim {
            point: &self.points[i],
            value: self.values[i],
            setup: self.fixed[i],
        })
    }
    pub(crate) fn count(mode: WrapMode) -> usize {
        if mode == WrapMode::Zk {
            COUNT
        } else {
            TERMINALS + UNUSED.len() + 1
        }
    }
    pub(crate) fn linear(&self, mode: WrapMode) -> LinearClaim<'_> {
        let skip = if mode == WrapMode::Zk { 0 } else { MASK };
        LinearClaim {
            offset: ROWS - MASK + skip,
            weights: &self.weights[skip..],
            value: self.value,
        }
    }
    fn set(&mut self, i: usize, point: &[Fp], block: usize, value: Fp) {
        let p = &mut self.points[i];
        p[..point.len()].copy_from_slice(point);
        for (j, x) in p[point.len()..].iter_mut().enumerate() {
            *x = if block >> j & 1 == 1 {
                Fp::ONE
            } else {
                Fp::ZERO
            };
        }
        self.values[i] = value;
    }
}
impl Policy {
    /// Pin the production schedule.
    #[must_use]
    pub const fn new(mode: WrapMode, setup: SetupMode) -> Self {
        Self {
            mode,
            setup,
            fast: false,
        }
    }
    /// Insecure fixture-only schedule. Unavailable in default verifier builds.
    #[cfg(feature = "test-vectors")]
    #[must_use]
    pub const fn test_only(mode: WrapMode, setup: SetupMode) -> Self {
        Self {
            mode,
            setup,
            fast: true,
        }
    }
    fn schedule(self) -> WhirParams<'static> {
        let mut p = self.setup.schedule(n16(self.mode, true));
        if self.fast {
            p.num_queries = &[4, 3, 2];
            p.grinding_bits_queries = &[8; 3];
            p.min_zk_blinding_dof = if self.mode == WrapMode::Zk { 412 } else { 284 };
        }
        p
    }
    /// Bind the versioned circuit description, schedule and both policies.
    ///
    /// # Errors
    /// Propagates transcript framing errors.
    pub fn param_digest(self) -> Result<Digest> {
        let mut h = K::default();
        h.update(VERSION);
        if self.fast {
            h.update(b"/test-only-8");
        }
        Ok(self.setup.param_digest::<K>(self.mode, h.finalize())?)
    }
    /// Zerocheck and lookup body lengths, excluding the root and WHIR.
    #[must_use]
    pub const fn lengths(self) -> (usize, usize) {
        (
            24 * (36 + WIDTH + 2 * self.mode as usize),
            6912 + 576 * self.mode as usize,
        )
    }
    /// Fixed commitment to the mini-circuit setup. The private schedule
    /// interleaves zeros, so it has a distinct, deterministic root.
    #[must_use]
    pub const fn setup_root(self) -> Digest {
        match (self.setup, self.mode) {
            (SetupMode::DirectEval, _) => [0; 32],
            (SetupMode::CommittedTree, WrapMode::NonZk) => hex_literal::hex!(
                "4b5962142243eeb7141a30f2ed24ead2bbc44ec26bc47eae08fa874c38bf93bb"
            ),
            (SetupMode::CommittedTree, WrapMode::Zk) => hex_literal::hex!(
                "15dd67ba45a4dffc64dca57b16302b31910722418404faf7923ede08ad2cc29c"
            ),
        }
    }
    fn config(self, public: PublicInputs, root: Digest, setup: Digest) -> Result<Config> {
        if public.zkvm_id != ZkVmId::Zisk || setup != self.setup_root() {
            return Err(Error::Statement);
        }
        let mut bytes = [0; 65];
        bytes[0] = public.zkvm_id as u8;
        bytes[1..33].copy_from_slice(&public.program_vkey);
        bytes[33..].copy_from_slice(&public.public_values_hash);
        let mut t = Transcript::<K>::init_with_mode(
            0,
            0,
            self.mode as u8,
            self.param_digest()?,
            setup,
            &bytes,
        )?;
        t.absorb_digest(b"witness", 0, &root)?;
        Ok(Config {
            n: 12,
            mode: self.mode,
            context: t.state(),
        })
    }
    pub(crate) fn opening<H: Suite>(
        self,
        c: Config<H::Digest>,
        public: PublicInputs,
        zero: &[u8],
        lookup: &[u8],
    ) -> Result<Opening<H::Digest>> {
        let input = dsl::decode(public.program_vkey).ok_or(Error::Statement)?;
        let output = dsl::decode(public.public_values_hash).ok_or(Error::Statement)?;
        let gates = Gates {
            width: 28,
            terms: &dsl::terms(),
        };
        let z = GkrVerifier::<H>::verify_zerocheck(c, gates, zero)?;
        let l = GkrVerifier::<H>::verify_logup_gkr(c, lookup)?;
        #[expect(
            clippy::large_stack_arrays,
            reason = "bounded 43,656-byte scratch for allocation-free WASM verification"
        )]
        let mut out = Opening {
            points: [[Fp::ZERO; 16]; COUNT],
            values: [Fp::ZERO; COUNT],
            fixed: [Fp::ZERO; COUNT],
            context: H::Digest::default(),
            weights: [Fp::ZERO; MASK + WIRES],
            value: Fp::ZERO,
        };
        for i in 0..27 {
            let block = if i < 16 { 32 + i } else { i };
            out.set(i, &z.point()[..8], block, z.values()[i]);
        }
        out.set(27, l.point(), 3, l.values()[0]);
        out.set(28, l.point(), 2, l.values()[2]);
        let fixed = [z.values()[27], z.values()[21]];
        if self.setup == SetupMode::DirectEval {
            if fixed != dsl::fixed(z.point()) || dsl::identity(l.point()) != l.values()[1] {
                return Err(Error::Statement);
            }
        } else {
            out.fixed[16] = fixed[0];
            out.fixed[21] = fixed[1];
            out.fixed[27] = l.values()[1];
        }
        let (len, offset) = if self.mode == WrapMode::Zk {
            (MASK, ROWS - MASK)
        } else {
            (0, 0)
        };
        let batch = GkrVerifier::<H>::batch_reductions(
            self.mode,
            &[&z, &l],
            offset,
            &mut out.weights[..len],
        )?;
        let mut t = H::session(self.mode as u8, batch.context, b"mini/wiring/v1")?;
        let coin = t.challenge_field(b"wire", 0)?;
        if coin == Fp::ZERO {
            return Err(Error::Statement);
        }
        out.value = batch.linear.map_or(Fp::ZERO, |m| m.value);
        let mut pad = [Fp::ZERO; 15];
        t.challenge_fields(b"padding", 0, &mut pad)?;
        let prefix: &[_] = if self.mode == WrapMode::Zk {
            &PREFIX
        } else {
            &[(12, 0)]
        };
        for (i, &(bits, block)) in UNUSED.iter().chain(prefix).enumerate() {
            out.set(TERMINALS + i, &pad[..bits], block, Fp::ZERO);
        }
        out.context = t.state();
        out.value += dsl::wiring(
            input,
            output,
            coin,
            out.weights
                .last_chunk_mut::<WIRES>()
                .ok_or(Error::Encoding)?,
        );
        Ok(out)
    }
    /// Authenticate the compact proof with the exact trusted setup.
    ///
    /// # Errors
    /// Rejects malformed data, wrong policies, false relations or failed openings.
    pub fn verify(self, public: PublicInputs, fixed: Fixed, proof: &[u8]) -> Result<()> {
        if fixed.frontier.is_some() != (self.setup == SetupMode::CommittedTree) {
            return Err(Error::Statement);
        }
        let (root, tail) = proof.split_first_chunk::<32>().ok_or(Error::Encoding)?;
        let (a, b) = self.lengths();
        let (zero, tail) = tail.split_at_checked(a).ok_or(Error::Encoding)?;
        let (lookup, pcs) = tail.split_at_checked(b).ok_or(Error::Encoding)?;
        let o = self.opening::<K>(
            self.config(public, *root, fixed.root)?,
            public,
            zero,
            lookup,
        )?;
        let s = Statement {
            context: o.context,
            witness_root: *root,
            setup_root: fixed.root,
            claims: &o.claims()[..Opening::<Digest>::count(self.mode)],
            linear: Some(o.linear(self.mode)),
        };
        Ok(WhirVerifier::<K>::verify(
            self.schedule(),
            s,
            fixed.frontier,
            pcs,
        )?)
    }
}

/// Host output. Deploy setup data independently and transmit only the proof.
#[cfg(feature = "prover")]
pub struct Proof {
    /// Single compact proof.
    pub bytes: Vec<u8>,
    /// Fixed setup root.
    pub root: Digest,
    /// Level-nine setup nodes, empty in direct mode.
    pub frontier: Vec<Digest>,
}
#[cfg(feature = "prover")]
impl Policy {
    pub(crate) fn trace(
        self,
        public: PublicInputs,
    ) -> Result<(
        dsl::Trace,
        starkryoshka_gkr::ProverMasks,
        starkryoshka_gkr::ProverMasks,
    )> {
        use starkryoshka_gkr::Statement as Relation;

        let input = dsl::decode(public.program_vkey).ok_or(Error::Statement)?;
        let mut trace = dsl::Trace::build(input);
        if dsl::encode(trace.output) != public.public_values_hash || public.zkvm_id != ZkVmId::Zisk
        {
            return Err(Error::Statement);
        }
        let gates = Gates {
            width: 28,
            terms: &dsl::terms(),
        };
        let z = Relation::Gates(gates);
        let n = z.mask_len(12, self.mode)?;
        let len = n + Relation::Lookup.mask_len(12, self.mode)?;
        let (zs, ls) = trace.witness[ROWS - len..ROWS].split_at_mut(n);
        let zm = z.pack_masks(12, self.mode, zs)?;
        let lm = Relation::Lookup.pack_masks(12, self.mode, ls)?;

        Ok((trace, zm, lm))
    }
    pub(crate) fn reductions<H: Suite>(
        c: Config<H::Digest>,
        trace: &dsl::Trace,
        zm: starkryoshka_gkr::ProverMasks,
        lm: starkryoshka_gkr::ProverMasks,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        use starkryoshka_gkr::{logup, zerocheck};
        let gates = Gates {
            width: 28,
            terms: &dsl::terms(),
        };
        let columns = trace.columns();
        let refs: Vec<_> = columns.iter().map(Vec::as_slice).collect();
        let zero = zerocheck::prove::<H>(c, gates, &refs, zm)?.encode();
        let lookup = logup::prove::<H>(
            c,
            &trace.witness[dsl::MULT..dsl::MULT + ROWS],
            &dsl::Trace::table(),
            &trace.witness[dsl::QUERY..dsl::QUERY + ROWS],
            lm,
        )?
        .encode();

        Ok((zero, lookup))
    }
    /// Generate one proof with fresh, independent private masks.
    ///
    /// # Errors
    /// Fails on inconsistent public input, entropy failure or invalid reductions.
    pub fn prove(self, public: PublicInputs) -> Result<Proof> {
        use starkryoshka_whir::Committed;
        let (trace, zm, lm) = self.trace(public)?;
        let setup = (self.setup == SetupMode::CommittedTree).then(dsl::Trace::setup);
        let oracle = Committed::<K>::new(self.schedule(), &trace.witness, setup.as_deref())?;
        let (witness, root) = oracle.roots();
        let frontier = oracle.frontier()?.unwrap_or_default();
        let c = self.config(public, witness, root)?;
        let (zero, lookup) = Self::reductions::<K>(c, &trace, zm, lm)?;
        let o = self.opening::<K>(c, public, &zero, &lookup)?;
        let pcs = oracle
            .prove_batch(
                o.context,
                &o.claims()[..Opening::<Digest>::count(self.mode)],
                Some(o.linear(self.mode)),
            )?
            .encode();
        Ok(Proof {
            bytes: [witness.as_slice(), &zero, &lookup, &pcs].concat(),
            root,
            frontier,
        })
    }
}

#[cfg(all(test, feature = "test-vectors"))]
mod tests {
    use super::*;

    // The sparse weights are derived, so zero_len wire mutation alone cannot
    // exercise the boundary between the two reductions and WHIR.
    #[test]
    fn altered_mask_weight() -> Result<()> {
        for (setup, json) in [
            (
                SetupMode::DirectEval,
                include_str!("../../../contracts/test/fixtures/e2e-fast-direct-zk.json"),
            ),
            (
                SetupMode::CommittedTree,
                include_str!("../../../contracts/test/fixtures/e2e-fast-tree-zk.json"),
            ),
        ] {
            let policy = Policy::test_only(WrapMode::Zk, setup);
            let fixture: serde_json::Value =
                serde_json::from_str(json).map_err(|_| Error::Encoding)?;
            let get = |key: &str| {
                let text = fixture[key]
                    .as_str()
                    .and_then(|s| s.strip_prefix("0x"))
                    .ok_or(Error::Encoding)?;
                hex::decode(text).map_err(|_| Error::Encoding)
            };
            let public = PublicInputs {
                zkvm_id: ZkVmId::Zisk,
                program_vkey: get("programVkey")?
                    .try_into()
                    .map_err(|_| Error::Encoding)?,
                public_values_hash: get("publicValuesHash")?
                    .try_into()
                    .map_err(|_| Error::Encoding)?,
            };
            let proof = get("proof")?;
            let (root, tail) = proof.split_first_chunk::<32>().ok_or(Error::Encoding)?;
            let (zero_len, lookup_len) = policy.lengths();
            let config = policy.config(public, *root, policy.setup_root())?;
            let mut opening = policy.opening::<K>(
                config,
                public,
                &tail[..zero_len],
                &tail[zero_len..zero_len + lookup_len],
            )?;
            let frontier = get("frontier")?;
            let nodes = frontier.as_chunks::<32>().0;
            let verify = |opening: &Opening| {
                WhirVerifier::<K>::verify(
                    policy.schedule(),
                    Statement {
                        context: opening.context,
                        witness_root: *root,
                        setup_root: policy.setup_root(),
                        claims: &opening.claims(),
                        linear: Some(opening.linear(policy.mode)),
                    },
                    (!nodes.is_empty()).then_some(nodes),
                    &tail[zero_len + lookup_len..],
                )
            };
            verify(&opening)?;
            for i in [0, 37, MASK - 1] {
                let original = opening.weights[i];
                let mut bytes = original.to_be_bytes();
                bytes[23] ^= 1;
                opening.weights[i] = Fp::from_be_bytes(&bytes).ok_or(Error::Encoding)?;
                assert!(verify(&opening).is_err());
                opening.weights[i] = original;
            }
        }
        Ok(())
    }
}
