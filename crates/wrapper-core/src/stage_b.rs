//! Single-tree Keccak opening of the native Stage A verifier circuit.
mod projection;
use super::{Digest, PublicInputs, WhirParams, WrapMode, ZkVmId, mini::Error, stage_a};
use starkryoshka_circuit_dsl::{
    decode,
    stage_b::{LOG, Program, WIDTH, gates},
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_gkr::{Config, GkrVerifier};
use starkryoshka_transcript::{Domain, Hasher, Keccak256Hasher as K, Transcript};
use starkryoshka_whir::WhirVerifier;
type Result<T> = core::result::Result<T, Error>;

/// Size of the sole degree-eight reduction, including its four terminal values.
pub const ZERO_BYTES: usize = (LOG as usize * 8 + WIDTH) * 24;

/// Verifier-selected inner privacy policy. The outer layer is always public.
#[derive(Clone, Copy)]
pub struct Policy {
    inner: WrapMode,
    fast: bool,
}
struct Opening {
    point: [Ef; LOG as usize],
    mix: [Ef; WIDTH],
    value: Ef,
    context: Digest,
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
impl Policy {
    /// Select production parameters for both stages.
    #[must_use]
    pub const fn new(inner: WrapMode) -> Self {
        Self { inner, fast: false }
    }
    /// Test-only outer schedule. The inner circuit still verifies production proofs.
    #[cfg(feature = "test-vectors")]
    #[must_use]
    pub const fn test_only(inner: WrapMode) -> Self {
        Self { inner, fast: true }
    }
    /// Number of occupied 512-slot blocks in the fixed layout.
    #[must_use]
    pub const fn active_blocks(self) -> usize {
        match self.inner {
            WrapMode::NonZk => stage_a::generated::NONZK_BLOCKS,
            WrapMode::Zk => stage_a::generated::ZK_BLOCKS,
        }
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
    /// Fixed native circuit and its public constants.
    ///
    /// # Errors
    /// Rejects other adapters and noncanonical public words.
    pub fn program(self, public: PublicInputs) -> Result<Program> {
        Ok(Program {
            params: stage_a::Policy::new(self.inner).schedule(),
            fast: false,
            public: words(public)?,
        })
    }
    fn config(self, public: PublicInputs, root: Digest) -> Result<Config> {
        let p = self.schedule();
        let mut bytes = [0; 65];
        bytes[0] = public.zkvm_id as u8;
        bytes[1..33].copy_from_slice(&public.program_vkey);
        bytes[33..].copy_from_slice(&public.public_values_hash);
        let context = K::hash(
            Domain::Init,
            &[
                b"starkryoshka/stage-b/n17/v5/goldilocks",
                &[self.inner as u8, u8::from(self.fast)],
                &bytes,
                &p.log_inv_rate.to_be_bytes(),
                p.folding_factors,
                p.num_queries,
                p.grinding_bits_queries,
                &root,
            ],
        )?;
        Ok(Config {
            context,
            mode: WrapMode::NonZk,
            n: LOG,
        })
    }
    fn opening(config: Config, zero: &[u8]) -> Result<Opening> {
        let z = GkrVerifier::<K>::verify_zerocheck(config, gates(), zero)?;
        let mut t =
            Transcript::<K>::init_with_mode(0, 0, 0, z.context, [0; 32], b"stage-b/wiring/v2")?;
        let a = t.challenge_field(b"columns", 0)?;
        let mix = [Ef::ONE, a, a.square(), a.square() * a];
        let value = z.values().iter().zip(mix).map(|(&x, c)| x * c).sum();
        Ok(Opening {
            point: z.point().try_into().map_err(|_| Error::Encoding)?,
            mix,
            value,
            context: t.state(),
        })
    }
    /// Verify the outer proof without allocating or receiving the inner proof.
    /// # Errors
    /// Rejects invalid public inputs, reductions, projections or PCS proofs.
    pub fn verify(self, public: PublicInputs, bytes: &[u8]) -> Result<()> {
        let words = words(public)?;
        self.verify_with(public, bytes, |point, mix, coins, poly| {
            projection::evaluate(self.inner, words, point, mix, coins, poly)
        })
    }
    /// Verify against any evaluator of the fixed wiring projection.
    /// # Errors
    /// Rejects invalid public inputs, reductions, projections or PCS proofs.
    #[doc(hidden)]
    pub fn verify_with(
        self,
        public: PublicInputs,
        bytes: &[u8],
        project: impl Fn(&[Ef; LOG as usize], [Ef; WIDTH], &[Ef], &[Ef]) -> Option<Ef>,
    ) -> Result<()> {
        words(public)?;
        let (root, tail) = bytes.split_first_chunk().ok_or(Error::Encoding)?;
        let (zero, pcs) = tail.split_at_checked(ZERO_BYTES).ok_or(Error::Encoding)?;
        let o = Self::opening(self.config(public, *root)?, zero)?;
        Ok(WhirVerifier::<K>::verify_direct_prefix(
            self.schedule(),
            o.context,
            *root,
            o.value,
            pcs,
            Some(self.active_blocks()),
            |coins, poly| {
                project(&o.point, o.mix, coins, poly).ok_or(starkryoshka_whir::Error::Relation)
            },
        )?)
    }
    /// Assign, constrain and wrap a compact production Stage A proof.
    /// # Errors
    /// Rejects malformed or unsatisfied traces and failed reductions or openings.
    #[cfg(feature = "prover")]
    pub fn prove(self, public: PublicInputs, inner: &[u8]) -> Result<Vec<u8>> {
        let program = self.program(public)?;
        self.prove_program(public, program, inner)
    }
    /// Wrap a Stage A proof under an explicit inner program.
    /// # Errors
    /// Rejects malformed or unsatisfied traces and failed reductions or openings.
    #[cfg(feature = "prover")]
    #[doc(hidden)]
    pub fn prove_program(
        self,
        public: PublicInputs,
        program: Program,
        inner: &[u8],
    ) -> Result<Vec<u8>> {
        use starkryoshka_gkr::{Statement, zerocheck};
        use starkryoshka_whir::Committed;
        let trace = program.trace(inner).map_err(|_| Error::Encoding)?;
        let columns = trace.columns().map_err(|_| Error::Statement)?;
        if trace.counts.blocks > self.active_blocks() {
            return Err(Error::Statement);
        }
        let oracle = Committed::<K>::new(self.schedule(), &trace.witness, None)?;
        let root = oracle.roots().0;
        let config = self.config(public, root)?;
        let masks = Statement::Gates(gates()).pack_masks(LOG, WrapMode::NonZk, &mut [])?;
        let zero = zerocheck::prove::<K>(
            config,
            gates(),
            &columns.each_ref().map(Vec::as_slice),
            masks,
        )?
        .encode();
        let o = Self::opening(config, &zero)?;
        let weights = trace
            .weights(&o.point, o.mix)
            .map_err(|_| Error::Statement)?;
        let pcs = oracle
            .prove_direct_prefix(o.context, &weights, o.value, Some(self.active_blocks()))?
            .encode();
        Ok([root.as_slice(), &zero, &pcs].concat())
    }
}
