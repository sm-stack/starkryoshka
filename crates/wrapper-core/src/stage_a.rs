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
    fn config(self, public: PublicInputs, root: Digest) -> Result<Config<Digest>> {
        if public.zkvm_id != ZkVmId::Zisk {
            return Err(Error::Statement);
        }
        let key = poseidon2::decode(&public.program_vkey).ok_or(Error::Statement)?;
        let output = poseidon2::decode(&public.public_values_hash).ok_or(Error::Statement)?;
        // Everything up to the statement is a constant sponge prefix.
        let mut t = StageATranscript::new(0);
        t.absorb(b"mini/v4", 0, starkryoshka_circuit_dsl::STAGE_A_VERSION)?;
        let p = self.schedule();
        t.absorb(
            b"policy",
            0,
            &[
                self.mode as u8,
                SetupMode::DirectEval as u8,
                u8::from(self.fast),
                public.zkvm_id as u8,
            ],
        )?;
        t.absorb(b"folds", p.log_inv_rate, p.folding_factors)?;
        t.absorb(b"shrink", p.log_degree, p.domain_shrink)?;
        t.absorb(b"queries", p.min_zk_blinding_dof, p.num_queries)?;
        t.absorb(b"work", 0, p.grinding_bits_queries)?;
        let mut words = [Fp::ZERO; 8];
        words[..4].copy_from_slice(&key);
        words[4..].copy_from_slice(&output);
        t.absorb_base_fields(b"public", 0, &words)?;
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
