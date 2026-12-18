//! Field-native inner wrapper for the public Goldilocks demonstration.
pub(crate) mod generated;
use super::{
    PublicInputs, SetupMode, WhirParams, WrapMode, ZkVmId,
    mini::{Error, Opening, Policy as Mini},
};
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
            params.log_inv_rate = 4;
            params.num_queries = &[4, 3];
            params.grinding_bits_queries = &[8, 8];
        }
        params
    }
    fn config(self, public: PublicInputs, root: Digest) -> Result<Config<Digest>> {
        if public.zkvm_id != ZkVmId::Zisk {
            return Err(Error::Statement);
        }
        let mut t = StageATranscript::new(0);
        t.absorb(
            b"mini/v3",
            0,
            b"gl4-rf8-rp22-m4-d1234/12x16/3813/p191-t8-rf8-rp57/4ary/v2",
        )?;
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
        let p = self.schedule();
        t.absorb(b"folds", p.log_inv_rate, p.folding_factors)?;
        t.absorb(b"shrink", p.log_degree, p.domain_shrink)?;
        t.absorb(b"queries", p.min_zk_blinding_dof, p.num_queries)?;
        t.absorb(b"work", 0, p.grinding_bits_queries)?;
        t.absorb(b"key", 0, &public.program_vkey)?;
        t.absorb(b"output", 0, &public.public_values_hash)?;
        t.absorb_digest(b"witness", 0, &root)?;
        Ok(Config {
            n: 12,
            mode: self.mode,
            context: t.state(),
        })
    }
    /// Verify one compact Stage A proof without allocation.
    /// # Errors
    /// Rejects wrong policies, malformed bytes, failed relations and invalid paths.
    pub fn verify(self, public: PublicInputs, proof: &[u8]) -> Result<()> {
        self.replay(public, proof, || {})
    }
    fn replay(self, public: PublicInputs, proof: &[u8], after_gkr: impl FnOnce()) -> Result<()> {
        let (word, tail) = proof.split_first_chunk().ok_or(Error::Encoding)?;
        let root = poseidon2::decode(word).ok_or(Error::Encoding)?;
        let (a, b) = self.mini().lengths();
        let (zero, tail) = tail.split_at_checked(a).ok_or(Error::Encoding)?;
        let (lookup, pcs) = tail.split_at_checked(b).ok_or(Error::Encoding)?;
        let o = self
            .mini()
            .opening::<StageA>(self.config(public, root)?, public, zero, lookup)?;
        after_gkr();
        let statement = Statement {
            context: o.context,
            setup_root: Digest::default(),
            witness_root: root,
            claims: &o.claims()[..Opening::<Digest>::count(self.mode)],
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
        let (trace, zm, lm) = self.mini().trace(public)?;
        let oracle = Committed::<StageA>::new(self.schedule(), &trace.witness, None)?;
        let root = oracle.roots().0;
        let c = self.config(public, root)?;
        let (zero, lookup) = Mini::reductions::<StageA>(c, &trace, zm, lm)?;
        let o = self.mini().opening::<StageA>(c, public, &zero, &lookup)?;
        let pcs = oracle
            .prove_batch(
                o.context,
                &o.claims()[..Opening::<Digest>::count(self.mode)],
                Some(o.linear(self.mode)),
            )?
            .encode();
        Ok([poseidon2::encode(root).as_slice(), &zero, &lookup, &pcs].concat())
    }
}

/// Exact operation counts for one successful replay. Products include
/// squarings and constant products, excluding representation conversions
/// and the products internal to the separately counted permutation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageAStats {
    /// All Fiat–Shamir sessions, including work checks.
    pub transcript: u64,
    /// Rate-six permutations on unique cosets.
    pub leaves: u64,
    /// Unique internal four-way nodes.
    pub parents: u64,
    /// GKR, fixed evaluations and wiring.
    pub gkr_products: u64,
    /// WHIR verification including NTTs, inversions and terminal checks.
    pub whir_products: u64,
}
impl StageAStats {
    /// Complete permutation count.
    #[must_use]
    pub const fn permutations(self) -> u64 {
        self.transcript + self.leaves + self.parents
    }
    /// One witness cell per fifth power. Excludes all other work.
    #[must_use]
    pub const fn sbox_cells(self) -> u64 {
        self.permutations() * poseidon2::SBOXES as u64
    }
    /// Direct arithmetic trace with one cell per product or fifth power.
    /// Includes neither wiring nor bit decomposition.
    #[must_use]
    pub const fn arithmetic_cells(self) -> u64 {
        self.sbox_cells() + self.gkr_products + self.whir_products
    }
    /// Necessary capacity check for that direct trace, before other constraints.
    #[must_use]
    pub const fn fits_n14(self) -> bool {
        self.arithmetic_cells() <= 1 << 14
    }
}

#[cfg(feature = "metrics")]
impl Policy {
    /// Measure the actual single-threaded verifier, including retries.
    /// # Errors
    /// Returns the same failures as [`Self::verify`].
    pub fn verify_with_stats(self, public: PublicInputs, proof: &[u8]) -> Result<StageAStats> {
        use starkryoshka_field::Fp;
        use starkryoshka_merkle::quaternary;
        let snapshot = || (Fp::products(), poseidon2::permutations());
        let products = |(x, p): (u64, u64), (y, q): (u64, u64)| {
            y.wrapping_sub(x) - q.wrapping_sub(p) * 3 * poseidon2::SBOXES as u64
        };
        let start = snapshot();
        let mut middle = start;
        let leaves = quaternary::leaves();
        let parents = quaternary::parents();
        self.replay(public, proof, || middle = snapshot())?;
        let end = snapshot();
        let leaves = quaternary::leaves().wrapping_sub(leaves);
        let parents = quaternary::parents().wrapping_sub(parents);
        Ok(StageAStats {
            transcript: end.1.wrapping_sub(start.1) - leaves - parents,
            leaves,
            parents,
            gkr_products: products(start, middle),
            whir_products: products(middle, end),
        })
    }
}
