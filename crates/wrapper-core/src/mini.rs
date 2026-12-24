//! Fixed n16 Goldilocks mini-circuit, independent of zkVM proof adapters.
use super::{
    Digest, Hasher, PublicInputs, SetupMode, Transcript, WhirParams, WhirVerifier, WrapMode,
    ZkVmId, n16,
};
use starkryoshka_circuit_dsl::{self as dsl, BLOCK, MASK, WIDTH, WIRES};
use starkryoshka_field::Ef;
use starkryoshka_gkr::{Config, GkrVerifier, zerocheck::Gates};
use starkryoshka_transcript::protocol::{Coins, Suite};
use starkryoshka_transcript::{Keccak256Hasher as K, TranscriptError};
use starkryoshka_whir::{Claim, LinearClaim, Statement};
const VERSION: &[u8] =
    b"starkryoshka/mini/v4/goldilocks-t12-d7-rf8-rp22/x7/12x8/keccak256/n16-q26.18-w26.24";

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
    /// BEEP opening failure.
    Beep(starkryoshka_beep::Error),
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
impl From<starkryoshka_beep::Error> for Error {
    fn from(e: starkryoshka_beep::Error) -> Self {
        Self::Beep(e)
    }
}
impl From<starkryoshka_whir::Error> for Error {
    fn from(e: starkryoshka_whir::Error) -> Self {
        Self::Whir(e)
    }
}
type Result<T> = core::result::Result<T, Error>;

pub(crate) struct Opening<D = Digest> {
    points: [[Ef; 16]; WIDTH],
    values: [Ef; WIDTH],
    fixed: Ef,
    pub(crate) context: D,
    weights: [Ef; BLOCK + WIRES],
    value: Ef,
}
impl<D> Opening<D> {
    pub(crate) fn claims(&self) -> [Claim<'_>; WIDTH] {
        core::array::from_fn(|i| Claim {
            point: &self.points[i],
            value: self.values[i],
            setup: if i == 0 { self.fixed } else { Ef::ZERO },
        })
    }
    pub(crate) fn linear(&self, mode: WrapMode) -> LinearClaim<'_> {
        let skip = if mode == WrapMode::Zk { 0 } else { BLOCK };
        LinearClaim {
            offset: MASK + skip,
            weights: &self.weights[skip..],
            value: self.value,
        }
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
            p.num_queries = &[4, 3];
            p.grinding_bits_queries = &[8, 8];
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
    /// Zerocheck length, excluding the root and WHIR.
    #[must_use]
    pub const fn zero_len(self) -> usize {
        24 * (8 * dsl::ROW_LOG as usize + WIDTH + self.setup as usize + 2 * self.mode as usize)
    }
    // The tree policy appends the fixed column as a ninth terminal.
    fn width(self) -> u8 {
        8 + self.setup as u8
    }
    /// Fixed commitment to the mini-circuit setup. The private schedule
    /// interleaves zeros, so it has a distinct, deterministic root.
    #[must_use]
    pub const fn setup_root(self) -> Digest {
        match (self.setup, self.mode) {
            (SetupMode::DirectEval, _) => [0; 32],
            (SetupMode::CommittedTree, WrapMode::NonZk) => hex_literal::hex!(
                "aef61f2eeb30268063cf1e6f119d0086c090e7d002a48b310ad401d44d2009e0"
            ),
            (SetupMode::CommittedTree, WrapMode::Zk) => hex_literal::hex!(
                "acb3ef833bf53ea5aea51bbf684ee8ecc313b6a37043954afad8457595c18b1b"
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
            n: dsl::ROW_LOG,
            mode: self.mode,
            context: t.state(),
        })
    }
    // The tree policy takes the fixed inner product from the PCS message.
    #[expect(
        clippy::large_stack_arrays,
        reason = "fixed 36 KiB opening keeps no_std replay allocation-free"
    )]
    pub(crate) fn opening<H: Suite>(
        self,
        c: Config<H::Digest>,
        public: PublicInputs,
        zero: &[u8],
        fixed: Option<Ef>,
    ) -> Result<Opening<H::Digest>> {
        let input = dsl::decode(&public.program_vkey).ok_or(Error::Statement)?;
        let output = dsl::decode(&public.public_values_hash).ok_or(Error::Statement)?;
        let gates = Gates {
            width: self.width(),
            terms: &dsl::terms(),
        };
        let z = GkrVerifier::<H>::verify_zerocheck(c, gates, zero)?;
        let mut out = Opening {
            points: [[Ef::ZERO; 16]; WIDTH],
            values: [Ef::ZERO; WIDTH],
            fixed: z.values().get(WIDTH).copied().unwrap_or_default(),
            context: H::Digest::default(),
            weights: [Ef::ZERO; BLOCK + WIRES],
            value: Ef::ZERO,
        };
        let (low, high) = z.point().split_at(9);
        for (i, (p, v)) in out.points.iter_mut().zip(&mut out.values).enumerate() {
            p[..9].copy_from_slice(low);
            for (j, x) in p[9..12].iter_mut().enumerate() {
                *x = Ef::from_u64((i >> j & 1) as u64);
            }
            p[12..15].copy_from_slice(high);
            p[15] = Ef::ONE;
            *v = z.values()[i];
        }
        let (mask, wires) = out.weights.split_at_mut(BLOCK);
        if let Some(m) = &z.mask {
            let slots = m.slots();
            out.value = m.claim(MASK, &mut mask[..slots])?.value;
        }
        // The mask functional keeps unit weight. Every wire has a positive
        // power of the first coin.
        let mut t = H::session(self.mode as u8, z.context, b"mini/wiring/v2")?;
        let mut coins = [Ef::ZERO; 2];
        t.challenge_fields(b"wire", 0, &mut coins)?;
        out.context = t.state();
        let wires = wires.first_chunk_mut().ok_or(Error::Encoding)?;
        let [constants, public] = dsl::wiring(input, output, coins, wires);
        out.value += public + fixed.unwrap_or(constants);
        Ok(out)
    }
    /// Authenticate the compact proof with the exact trusted setup.
    ///
    /// # Errors
    /// Rejects malformed data, wrong policies, false relations or failed openings.
    pub fn verify(self, public: PublicInputs, fixed: Fixed, proof: &[u8]) -> Result<()> {
        let tree = self.setup == SetupMode::CommittedTree;
        if fixed.frontier.is_some() != tree {
            return Err(Error::Statement);
        }
        let (root, tail) = proof.split_first_chunk::<32>().ok_or(Error::Encoding)?;
        let (zero, pcs) = tail
            .split_at_checked(self.zero_len())
            .ok_or(Error::Encoding)?;
        let constants = if tree {
            let word = pcs.first_chunk().ok_or(Error::Encoding)?;
            Some(Ef::from_be_bytes(word).ok_or(Error::Encoding)?)
        } else {
            None
        };
        let c = self.config(public, *root, fixed.root)?;
        let o = self.opening::<K>(c, public, zero, constants)?;
        let s = Statement {
            context: o.context,
            witness_root: *root,
            setup_root: fixed.root,
            claims: &o.claims(),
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
    ) -> Result<(dsl::Trace, starkryoshka_gkr::ProverMasks)> {
        let input = dsl::decode(&public.program_vkey).ok_or(Error::Statement)?;
        let mut trace = dsl::Trace::build(input);
        if dsl::encode(trace.output) != public.public_values_hash || public.zkvm_id != ZkVmId::Zisk
        {
            return Err(Error::Statement);
        }
        let gates = starkryoshka_gkr::Statement::Gates(Gates {
            width: self.width(),
            terms: &dsl::terms(),
        });
        let len = gates.mask_len(dsl::ROW_LOG, self.mode)?;
        let masks = gates.pack_masks(
            dsl::ROW_LOG,
            self.mode,
            &mut trace.witness[MASK..MASK + len],
        )?;
        Ok((trace, masks))
    }
    pub(crate) fn reduction<H: Suite>(
        self,
        c: Config<H::Digest>,
        trace: &dsl::Trace,
        masks: starkryoshka_gkr::ProverMasks,
    ) -> Result<Vec<u8>> {
        let gates = Gates {
            width: self.width(),
            terms: &dsl::terms(),
        };
        let mut columns = trace.columns();
        if self.setup == SetupMode::CommittedTree {
            columns.push(dsl::Trace::column(&dsl::Trace::setup(), 0));
        }
        let refs: Vec<_> = columns.iter().map(Vec::as_slice).collect();
        Ok(starkryoshka_gkr::zerocheck::prove::<H>(c, gates, &refs, masks)?.encode())
    }
    /// Generate one proof with fresh, independent private masks.
    ///
    /// # Errors
    /// Fails on inconsistent public input, entropy failure or invalid reductions.
    pub fn prove(self, public: PublicInputs) -> Result<Proof> {
        use starkryoshka_whir::Committed;
        let (trace, masks) = self.trace(public)?;
        let setup = (self.setup == SetupMode::CommittedTree).then(dsl::Trace::setup);
        let oracle = Committed::<K>::new(self.schedule(), &trace.witness, setup.as_deref())?;
        let (witness, root) = oracle.roots();
        let frontier = oracle.frontier()?.unwrap_or_default();
        let c = self.config(public, witness, root)?;
        let zero = self.reduction::<K>(c, &trace, masks)?;
        let o = self.opening::<K>(c, public, &zero, None)?;
        let pcs = oracle
            .prove_batch(o.context, &o.claims(), Some(o.linear(self.mode)))?
            .encode();
        Ok(Proof {
            bytes: [witness.as_slice(), &zero, &pcs].concat(),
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
            let zero_len = policy.zero_len();
            let word = tail[zero_len..].first_chunk().ok_or(Error::Encoding)?;
            let constants = (setup == SetupMode::CommittedTree)
                .then(|| Ef::from_be_bytes(word).ok_or(Error::Encoding))
                .transpose()?;
            let config = policy.config(public, *root, policy.setup_root())?;
            let mut opening = policy.opening::<K>(config, public, &tail[..zero_len], constants)?;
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
                    &tail[zero_len..],
                )
            };
            verify(&opening)?;
            for i in [0, 37, 386] {
                let original = opening.weights[i];
                opening.weights[i] += Ef::ONE;
                assert!(verify(&opening).is_err());
                opening.weights[i] = original;
            }
        }
        Ok(())
    }
}
