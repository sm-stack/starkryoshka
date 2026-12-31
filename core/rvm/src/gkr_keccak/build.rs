//! Record the reduction and its WHIR openings in one graph.
use super::{Air, BlueprintSchedule, GkrKeccakMembership, RateProfile};
use crate::leanpcs::build::{arithmetic, digest, openings};
use crate::{
    leanvm::{
        PUBLIC,
        build::{
            Binary, Builder, Port, Program,
            hashes::{inputs, keccak_rows},
        },
    },
    proof::{
        Result, RvmError,
        late::{Commitment, Key},
    },
};
use alloc::vec::Vec;
use starkryoshka_gkr_keccak::{
    self as gkr, BLUEPRINT_KECCAK_DOMAIN, KeccakMode, Proof, Statement, blueprint_keccak_hash,
};
use starkryoshka_leanpcs::{
    self as pcs, Poseidon2,
    witness::{self, Input},
};

use starkryoshka_field::Fp;
const DOMAIN: [u8; 23] = *b"gkr-keccak/statement/v2";
fn suffix(s: &Statement) -> u8 {
    match s.mode {
        KeccakMode::Keccak256 => 1,
        KeccakMode::Shake256_320 => 31,
    }
}
/// Keccak-256 of the domain, padding suffix, depth and both digests.
#[must_use]
pub fn public_hash(s: &Statement) -> [u8; 32] {
    starkryoshka_leanvm_verifier::keccak_hash(
        &[&DOMAIN[..], &[suffix(s), s.depth], &s.root, &s.nullifier].concat(),
    )
    .0
}
/// Fixed shape and public inputs for this execution.
pub struct Parameters {
    air: GkrKeccakMembership,
    public: Statement,
}
/// Verified client and its recorded arithmetic.
pub type Execution = Binary<Parameters>;
impl Execution {
    /// Record a real verification, rejecting skipped duplex lanes.
    /// # Errors
    /// Returns an error for an invalid statement or proof.
    pub fn new<const LIGHT: bool>(
        public: &Statement,
        proof: &Proof<Poseidon2<LIGHT>>,
    ) -> Result<Self> {
        let w = witness::generate_leanpcs(false, || gkr::verify(public, proof))
            .map_err(|_| RvmError::Relation)?;
        Ok(Self {
            w,
            app: Parameters {
                air: GkrKeccakMembership(
                    Poseidon2::<LIGHT>::PROFILE.into(),
                    BlueprintSchedule::N25,
                ),
                public: *public,
            },
            pvh: public_hash(public),
        })
    }
    /// No external index or guest image is needed.
    #[must_use]
    pub fn key(&self, fixed: Commitment) -> Key {
        let mut iv = pcs::tag32(&DOMAIN);
        iv[DOMAIN.len()] = suffix(&self.app.public);
        iv[DOMAIN.len() + 1] = self.app.public.depth;
        Key {
            bytecode: [Fp::ZERO; 4],
            iv,
            fixed,
        }
    }
    /// The rate fixed by the client verifier.
    #[must_use]
    pub fn air(&self) -> GkrKeccakMembership {
        self.app.air
    }
}

impl Program for Parameters {
    fn height(exec: &Execution) -> usize {
        1 << (exec.air().schedule().log_degree - 6)
    }
    fn emit(exec: &Execution, b: &mut Builder) -> Result<()> {
        let sources = arithmetic(b, &exec.w);
        statement(b, exec, &sources)?;
        match exec.air().0 {
            RateProfile::Rate16 => hashes::<false>(b, exec, &sources),
            RateProfile::Rate4 => hashes::<true>(b, exec, &sources),
        }
    }
}

fn statement(b: &mut Builder, exec: &Execution, sources: &[Vec<Port>]) -> Result<()> {
    let s = &exec.app.public;
    let mut data = b.literal(DOMAIN).to_vec();
    data.extend(b.literal([suffix(s), s.depth]));
    let mut public = inputs(&exec.w, sources, Input::Public);
    for _ in 0..8 {
        let word = public.next().ok_or(RvmError::Statement)?;
        if word.len() != 8 {
            return Err(RvmError::Statement);
        }
        data.extend_from_slice(word);
    }
    // Wiring evaluates nullifier first, then root. Constrain each K
    // selector to exactly one extracted bit, including its seven high bytes.
    for start in [DOMAIN.len() + 34, DOMAIN.len() + 2] {
        for &byte in &data[start..start + 32] {
            for shift in 0..8 {
                let mut bit = [b.zero; 8];
                bit[0] = b.rotate([[byte, byte], [b.zero; 2]], (8 - shift) % 8, 1)[0];
                let source = public.next().ok_or(RvmError::Statement)?;
                if source.len() != 8 {
                    return Err(RvmError::Statement);
                }
                b.same(source, &bit);
            }
        }
    }
    if public.next().is_some() {
        return Err(RvmError::Statement);
    }
    keccak_public(b, data);
    Ok(())
}
// Expose the Keccak-256 digest of the data as the public values hash.
fn keccak_public(b: &mut Builder, data: Vec<Port>) {
    let hash = b.keccak(data);
    for (i, bytes) in hash.as_chunks::<8>().0.iter().enumerate() {
        let row = b.row(PUBLIC);
        b.flag(row, 32 + i);
        for (j, &p) in bytes.iter().enumerate() {
            b.get(row, j, p);
        }
    }
}
fn hashes<const LIGHT: bool>(
    b: &mut Builder,
    exec: &Execution,
    sources: &[Vec<Port>],
) -> Result<()> {
    let w = &exec.w;
    let app = &exec.app;
    let mut digests = w
        .digests
        .iter()
        .map(|&d| digest(b, d))
        .collect::<Vec<_>>()
        .into_iter();
    let witness = digests.next().ok_or(RvmError::Statement)?;

    let meta = pcs::E::new(
        u64::from(app.public.depth),
        u64::from(suffix(&app.public)),
        16,
    );
    let mut literals = witness.1.to_vec();
    literals.push(b.literal(meta.to_bytes()));
    openings::<LIGHT>(b, w, sources, literals, digests, [(16, witness, None)])
}

use gkr::{BlueprintVk, SuccinctProof};
use starkryoshka_leanvm_verifier::sponge::hash_leaf;
use starkryoshka_transcript::poseidon2::encode;

const STATEMENT_TAG: u64 = u64::from_le_bytes(*b"index/v1");

/// Canonical Poseidon2 leaf of the domain word and ordered public K inputs.
#[must_use]
pub fn blueprint_hash(public: &[u64]) -> [u8; 32] {
    let words = core::iter::once(STATEMENT_TAG)
        .chain(public.iter().copied())
        .map(pcs::K)
        .collect::<Vec<_>>();
    encode(hash_leaf(&words))
}

/// Digest of the public words exposed as the public values hash. The choice
/// is part of the fixed program, so each mode has its own program key.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PublicHash {
    /// Canonical Poseidon2 leaf, see [`blueprint_hash`].
    #[default]
    Poseidon2,
    /// Ethereum Keccak-256, see [`blueprint_keccak_hash`].
    Keccak256,
}
impl PublicHash {
    /// Digest of the ordered public words.
    #[must_use]
    pub fn digest(self, public: &[u64]) -> [u8; 32] {
        match self {
            Self::Poseidon2 => blueprint_hash(public),
            Self::Keccak256 => blueprint_keccak_hash(public),
        }
    }
    // The count includes the Poseidon2 statement tag.
    fn rows(self, words: usize) -> usize {
        match self {
            // Tag, leaf header, feed, four canonical lanes, four public checks.
            Self::Poseidon2 => 12 + 3 * words.div_ceil(9) + (8 * words).div_ceil(12),
            // Domain, sponge, four public checks.
            Self::Keccak256 => {
                let domain = BLUEPRINT_KECCAK_DOMAIN.len();
                domain / 8 + keccak_rows(domain + 8 * (words - 1)) + 4
            }
        }
    }
}

/// Immutable verifier program for the indexed Poseidon2 reduction.
pub struct BlueprintProgram<const LIGHT: bool> {
    vk: BlueprintVk<Poseidon2<LIGHT>>,
    hash: PublicHash,
    schedule: BlueprintSchedule,
}
/// A verified indexed client on the binary AIR at N25 or N26.
pub type BlueprintExecution<const LIGHT: bool = false> = Binary<BlueprintProgram<LIGHT>>;

impl<const LIGHT: bool> BlueprintExecution<LIGHT> {
    /// Record the paired opening and the shared public and masked reductions.
    /// # Errors
    /// Rejects invalid proofs, unsupported transcripts and oversized tables.
    pub fn new(
        vk: BlueprintVk<Poseidon2<LIGHT>>,
        public: &[u64],
        proof: &SuccinctProof<Poseidon2<LIGHT>>,
    ) -> Result<Self> {
        Self::with_public_hash(vk, public, proof, PublicHash::Poseidon2)
    }

    /// Same relation as [`Self::new`] with a public values hash that contracts
    /// can recompute cheaply, see [`blueprint_keccak_hash`].
    /// # Errors
    /// Same as [`Self::new`].
    pub fn new_keccak(
        vk: BlueprintVk<Poseidon2<LIGHT>>,
        public: &[u64],
        proof: &SuccinctProof<Poseidon2<LIGHT>>,
    ) -> Result<Self> {
        Self::with_public_hash(vk, public, proof, PublicHash::Keccak256)
    }

    /// Record the client verification under the selected public hash at N25.
    /// # Errors
    /// Same as [`Self::new`].
    pub fn with_public_hash(
        vk: BlueprintVk<Poseidon2<LIGHT>>,
        public: &[u64],
        proof: &SuccinctProof<Poseidon2<LIGHT>>,
        hash: PublicHash,
    ) -> Result<Self> {
        Self::with_schedule(vk, public, proof, hash, Some(BlueprintSchedule::N25))
    }

    /// Record the client verification for the given first proof size, or for
    /// the smallest one that holds every row. Rows depend only on the
    /// verifying key and hash, so all proofs of a circuit get the same size.
    /// # Errors
    /// Same as [`Self::new`].
    pub fn with_schedule(
        vk: BlueprintVk<Poseidon2<LIGHT>>,
        public: &[u64],
        proof: &SuccinctProof<Poseidon2<LIGHT>>,
        hash: PublicHash,
        schedule: Option<BlueprintSchedule>,
    ) -> Result<Self> {
        let w = witness::generate_compact(|| vk.verify_succinct(public, proof))
            .map_err(|_| RvmError::Relation)?;
        let mut exec = Self {
            w,
            app: BlueprintProgram {
                vk,
                hash,
                schedule: BlueprintSchedule::N25,
            },
            pvh: hash.digest(public),
        };
        let rows = exec.rows()?;
        exec.app.schedule = schedule
            .or_else(|| BlueprintSchedule::for_rows(rows))
            .filter(|s| rows <= s.height())
            .ok_or(RvmError::Statement)?;
        Ok(exec)
    }

    /// Public index root and circuit identity, also bound in the fixed columns.
    #[must_use]
    pub fn key(&self, fixed: Commitment) -> Key {
        let mut iv = [0; 32];
        iv.copy_from_slice(&self.app.vk.commitment()[..32]);
        Key {
            bytecode: self.app.vk.index_root(),
            iv,
            fixed,
        }
    }

    /// Reuse the registered verifier AIR and schedule with a distinct fixed program.
    #[must_use]
    pub fn air(&self) -> GkrKeccakMembership {
        GkrKeccakMembership(Poseidon2::<LIGHT>::PROFILE.into(), self.app.schedule)
    }

    /// First proof size of this execution.
    #[must_use]
    pub fn schedule(&self) -> BlueprintSchedule {
        self.app.schedule
    }

    /// Number of check pairs in the binary arithmetic graph.
    #[must_use]
    pub fn equalities(&self) -> usize {
        self.w.checks.len()
    }

    /// Count the exact instruction stream before allocating the tables.
    /// # Errors
    /// Rejects witnesses that do not match the verifying key.
    pub fn rows(&self) -> Result<usize> {
        use witness::Message;
        let w = &self.w;
        let mut rows =
            witness::lift::RANGE + 1 + w.wires.len().div_ceil(4) + w.checks.len().div_ceil(4);
        let mut words = 1usize;
        for c in &w.cells {
            if c.input == Some(Input::Public) {
                words += 1;
            }
            rows += if let Some(carry) = &c.carries {
                carry.len().div_ceil(24)
            } else if c.input.is_none() {
                4 * c.width
            } else {
                c.width
            };
        }
        // The statement tag accounts for the first word.
        if words - 1 != self.app.vk.public_count() {
            return Err(RvmError::Statement);
        }
        rows += self.app.hash.rows(words);
        // Application key and header, fixed index root and its canonical copy.
        rows += 18 + 6 + 4 * w.digests.len() + 2 + 2 * w.tags.len() + 2 * w.draws.len();
        for message in &w.messages {
            rows += match message {
                Message::Start => return Err(RvmError::Statement),
                Message::Duplex(block) => 3 + 2 * block.len(),
                Message::Nonce(_) => 6,
            };
        }
        let config = pcs::schedule::<Poseidon2<LIGHT>>(self.app.vk.committed_n())
            .map_err(|_| RvmError::Statement)?;
        for (bits, folds) in config.fold_grind.into_iter().zip(config.folds) {
            if bits != 0 && bits != 17 {
                rows += folds * ((bits as usize / 8).div_ceil(4) + 2 * usize::from(bits % 8 != 0));
            }
        }
        for &(_, _, depth) in &w.queries {
            rows += 2 + depth.div_ceil(8);
        }
        for path in &w.paths {
            let depth = path.siblings.len();
            let size = 8 * path.words.len();
            rows += 5 + 5 * depth + 3 * size.div_ceil(72) + size.div_ceil(12);
        }
        Ok(rows)
    }
}

impl<const LIGHT: bool> Program for BlueprintProgram<LIGHT> {
    fn height(exec: &BlueprintExecution<LIGHT>) -> usize {
        exec.app.schedule.height()
    }
    fn emit(exec: &BlueprintExecution<LIGHT>, b: &mut Builder) -> Result<()> {
        let w = &exec.w;
        let vk = &exec.app.vk;
        let sources = arithmetic(b, w);
        let mut bytes = match exec.app.hash {
            PublicHash::Poseidon2 => b.literal(STATEMENT_TAG.to_le_bytes()).to_vec(),
            PublicHash::Keccak256 => b.literal(*BLUEPRINT_KECCAK_DOMAIN).to_vec(),
        };
        for word in inputs(w, &sources, Input::Public) {
            if word.len() != 8 {
                return Err(RvmError::Statement);
            }
            bytes.extend_from_slice(word);
        }
        match exec.app.hash {
            PublicHash::Poseidon2 => {
                for (i, p) in b.leaf(&bytes).into_iter().enumerate() {
                    let (_, lane) = b.canonical(p.value, Some(p), false, false);
                    let row = b.row(PUBLIC);
                    b.flag(row, 32 + i);
                    for (j, &v) in lane.iter().rev().enumerate() {
                        b.get(row, j, v);
                    }
                }
            }
            PublicHash::Keccak256 => keccak_public(b, bytes),
        }

        let mut digests = w
            .digests
            .iter()
            .map(|&d| digest(b, d))
            .collect::<Vec<_>>()
            .into_iter();
        let witness = digests.next().ok_or(RvmError::Statement)?;
        let index = digest(b, vk.index_root());
        let fixed = b.constants(vk.index_root());
        b.same(&index.0, &fixed);
        let mut literals = Vec::new();
        for &chunk in vk.commitment().as_chunks().0 {
            literals.push(b.literal(pcs::E::from(pcs::K(u64::from_le_bytes(chunk))).to_bytes()));
        }
        literals.push(b.literal(vk.header().to_bytes()));
        literals.extend(witness.1);
        openings::<LIGHT>(
            b,
            w,
            &sources,
            literals,
            digests,
            [(vk.committed_n(), witness, Some(index))],
        )?;
        if b.rows() != exec.rows()? {
            return Err(RvmError::Statement);
        }
        Ok(())
    }
}
