//! Field-native inner wrapper for the public Goldilocks demonstration.
pub(crate) mod generated;
use super::{
    PublicInputs, SetupMode, WhirParams, WrapMode, ZkVmId,
    mini::{Error, Policy as Mini},
};
use starkryoshka_field::Fp;
use starkryoshka_gkr::Config;
use starkryoshka_transcript::{
    poseidon2::{self, Digest, StageATranscript},
    protocol::Coins,
};
use starkryoshka_whir::{StageA, Statement, WhirVerifier};
type Result<T> = core::result::Result<T, Error>;

/// Direct-evaluation inner policy. Never deserialize this from the proof.
#[derive(Clone, Copy)]
pub struct Policy {
    mode: WrapMode,
    fast: bool,
}
impl Policy {
    /// Pin the two-round production schedule.
    #[must_use]
    pub const fn new(mode: WrapMode) -> Self {
        Self { mode, fast: false }
    }
    /// Insecure, reduced blowup and work for local testing.
    #[cfg(feature = "test-vectors")]
    #[must_use]
    pub const fn test_only(mode: WrapMode) -> Self {
        Self { mode, fast: true }
    }
    fn mini(self) -> Mini {
        Mini::new(self.mode, SetupMode::DirectEval)
    }
    /// The private expansion consumes an extra initial fold bit.
    #[must_use]
    pub fn schedule(self) -> WhirParams<'static> {
        let mut params = match self.mode {
            WrapMode::NonZk => generated::NONZK,
            WrapMode::Zk => generated::ZK,
        };
        if self.fast {
            params.log_inv_rate -= 8;
            params.num_queries = &[4, 3];
            params.grinding_bits_queries = &[8, 8];
        }
        params
    }
    /// Initial capacity. It binds the circuit, gates, schedule and policy,
    /// which fix every later message and draw of the transcript.
    /// # Errors
    /// Propagates framing errors.
    pub fn capacity(self) -> Result<Digest> {
        let p = self.schedule();
        let mut gates = [0; 27 * starkryoshka_circuit_dsl::WIDTH];
        for (dst, a) in gates
            .as_chunks_mut::<27>()
            .0
            .iter_mut()
            .zip(starkryoshka_circuit_dsl::terms())
        {
            dst[..3].copy_from_slice(&[a.gate, a.left, a.right]);
            dst[3..].copy_from_slice(&a.coefficient.to_be_bytes());
        }
        Ok(StageATranscript::description(&[
            starkryoshka_circuit_dsl::STAGE_A_VERSION,
            &[
                self.mode as u8,
                SetupMode::DirectEval as u8,
                u8::from(self.fast),
                ZkVmId::Zisk as u8,
                starkryoshka_circuit_dsl::ROW_LOG,
            ],
            &gates,
            &p.log_degree.to_be_bytes(),
            &p.log_inv_rate.to_be_bytes(),
            &p.min_zk_blinding_dof.to_be_bytes(),
            p.folding_factors,
            p.domain_shrink,
            p.num_queries,
            p.grinding_bits_queries,
        ])?)
    }
    fn config(self, public: PublicInputs, root: Digest) -> Result<Config<Digest>> {
        if public.zkvm_id != ZkVmId::Zisk {
            return Err(Error::Statement);
        }
        let mut words = [Fp::ZERO; 8];
        words[..4]
            .copy_from_slice(&poseidon2::decode(&public.program_vkey).ok_or(Error::Statement)?);
        words[4..].copy_from_slice(
            &poseidon2::decode(&public.public_values_hash).ok_or(Error::Statement)?,
        );
        let mut t = StageATranscript::new(self.capacity()?);
        t.absorb_base_fields(&words);
        t.absorb_digest(b"witness", 0, &root)?;
        Ok(Config {
            n: starkryoshka_circuit_dsl::ROW_LOG,
            mode: self.mode,
            context: t.state(),
        })
    }
    /// Verify one compact Stage A proof without allocation.
    /// # Errors
    /// Rejects wrong policies, malformed bytes, failed relations and invalid paths.
    pub fn verify(self, public: PublicInputs, proof: &[u8]) -> Result<()> {
        let (word, tail) = proof.split_first_chunk().ok_or(Error::Encoding)?;
        let root = poseidon2::decode(word).ok_or(Error::Encoding)?;
        let (zero, pcs) = tail
            .split_at_checked(self.mini().zero_len())
            .ok_or(Error::Encoding)?;
        let c = self.config(public, root)?;
        let o = self.mini().opening::<StageA>(c, public, zero, None)?;
        let statement = Statement {
            context: o.context,
            setup_root: Digest::default(),
            witness_root: root,
            claims: &o.claims(),
            linear: Some(o.linear(self.mode)),
        };
        Ok(WhirVerifier::<StageA>::verify(
            self.schedule(),
            statement,
            None,
            pcs,
        )?)
    }
    /// Commit, prove both reductions and open the shared witness once.
    /// # Errors
    /// Fails on invalid public data, entropy, rank or proving errors.
    #[cfg(feature = "prover")]
    pub fn prove(self, public: PublicInputs) -> Result<Vec<u8>> {
        use starkryoshka_whir::Committed;
        let (trace, masks) = self.mini().trace(public)?;
        let oracle = Committed::<StageA>::new(self.schedule(), &trace.witness, None)?;
        let root = oracle.roots().0;
        let c = self.config(public, root)?;
        let zero = self.mini().reduction::<StageA>(c, &trace, masks)?;
        let o = self.mini().opening::<StageA>(c, public, &zero, None)?;
        let pcs = oracle
            .prove_batch(o.context, &o.claims(), Some(o.linear(self.mode)))?
            .encode();
        Ok([poseidon2::encode(root).as_slice(), &zero, &pcs].concat())
    }
}

/// Exact permutation counts for one successful replay.
#[cfg(feature = "metrics")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageAStats {
    /// All Fiat–Shamir sessions, including work checks.
    pub transcript: u64,
    /// Rate-twelve permutations on unique cosets.
    pub leaves: u64,
    /// Unique internal four-way nodes.
    pub parents: u64,
}
#[cfg(feature = "metrics")]
impl StageAStats {
    /// Complete permutation count.
    #[must_use]
    pub const fn permutations(self) -> u64 {
        self.transcript + self.leaves + self.parents
    }
}

#[cfg(feature = "metrics")]
impl Policy {
    /// Measure the actual single-threaded verifier, including retries.
    /// # Errors
    /// Returns the same failures as [`Self::verify`].
    pub fn verify_with_stats(self, public: PublicInputs, proof: &[u8]) -> Result<StageAStats> {
        use starkryoshka_merkle::quaternary;
        let snapshot = || {
            [
                poseidon2::permutations(),
                quaternary::leaves(),
                quaternary::parents(),
            ]
        };
        let start = snapshot();
        self.verify(public, proof)?;
        let end = snapshot();
        let [all, leaves, parents] = core::array::from_fn(|i| end[i].wrapping_sub(start[i]));
        Ok(StageAStats {
            transcript: all - leaves - parents,
            leaves,
            parents,
        })
    }
}
