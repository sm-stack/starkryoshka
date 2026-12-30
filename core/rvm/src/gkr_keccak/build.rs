//! Record the reduction and its WHIR openings in one graph.
use super::{Air, GkrKeccakMembership, RateProfile};
use crate::leanpcs::build::{digest, duplex};
use crate::{
    leanvm::{
        PUBLIC,
        build::{Base, Binary, Builder, Port, Program, hashes::inputs},
    },
    proof::{
        Result, RvmError,
        late::{Commitment, Key},
    },
};
use alloc::vec::Vec;
use starkryoshka_gkr_keccak::{self as gkr, KeccakMode, Proof, Statement};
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
                air: GkrKeccakMembership(Poseidon2::<LIGHT>::PROFILE.into()),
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
    fn compile(exec: &Execution) -> Result<(Base, usize)> {
        let height = 1 << (exec.air().schedule().log_degree - 6);
        let mut b = Builder::new(height);
        let sources = arithmetic(&mut b, &exec.w);
        statement(&mut b, exec, &sources)?;
        match exec.air().0 {
            RateProfile::Rate16 => hashes::<false>(&mut b, exec, &sources)?,
            RateProfile::Rate4 => hashes::<true>(&mut b, exec, &sources)?,
        }
        Ok(b.finish())
    }
}

fn arithmetic(b: &mut Builder, w: &witness::Witness) -> Vec<Vec<Port>> {
    let sources = b.sources(w);
    b.edges(w);
    b.zero = b.constant(0);
    for (cell, bytes) in w.cells.iter().zip(&sources) {
        if cell.input.is_none() {
            for (limb, chunk) in cell.word.iter().zip(bytes.chunks(8)) {
                let constant = b.literal(limb.to_le_bytes());
                b.same(chunk, &constant);
            }
        }
    }

    sources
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
    let hash = b.keccak(data);
    for (i, bytes) in hash.as_chunks::<8>().0.iter().enumerate() {
        let row = b.row(PUBLIC);
        b.flag(row, 32 + i);
        for (j, &p) in bytes.iter().enumerate() {
            b.get(row, j, p);
        }
    }
    Ok(())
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
    openings::<LIGHT>(b, w, sources, literals, digests, [(16, witness)])
}

type Root = (crate::leanvm::build::Hash, [[Port; 24]; 2]);
fn openings<const LIGHT: bool>(
    b: &mut Builder,
    w: &witness::Witness,
    sources: &[Vec<Port>],
    mut literals: Vec<[Port; 24]>,
    mut digests: impl Iterator<Item = Root>,
    tables: impl IntoIterator<Item = (usize, Root)>,
) -> Result<()> {
    let mut tags = 1;
    let mut roots = Vec::new();
    let mut work = Vec::new();
    for (n, initial) in tables {
        let config = pcs::schedule::<Poseidon2<LIGHT>>(n).map_err(|_| RvmError::Statement)?;
        let mut remaining = n;
        for (level, &queries) in config.queries.iter().enumerate() {
            let (root, halves) = if level == 0 {
                initial
            } else {
                digests.next().ok_or(RvmError::Statement)?
            };
            literals.extend(halves);
            let folds = config.folds[level];
            remaining -= folds;
            let depth = remaining + config.log_inv_rates[level];
            let words = if level == 0 { 1 << folds } else { 3 << folds };
            roots.push((root, queries, depth, words));
            let bits = config.fold_grind[level];
            if bits != 0 {
                work.extend(core::iter::repeat_n(bits, config.folds[level]));
            }
            work.push(config.shape.grind);
        }
        tags += 1;
    }
    if digests.next().is_some() {
        return Err(RvmError::Statement);
    }
    duplex(b, w, sources, literals, work, tags)?;
    if w.paths.len() != w.queries.len() {
        return Err(RvmError::Statement);
    }
    let mut leaves = inputs(w, sources, Input::Leaf);
    let mut queries = inputs(w, sources, Input::Query);
    let mut paths = w.paths.iter().zip(&w.queries);
    for (root, count, expected_depth, expected_words) in roots {
        for i in 0..count {
            let (path, &(id, offset, depth)) = paths.next().ok_or(RvmError::Statement)?;
            if path.zeros != 0
                || path.siblings.len() != depth
                || depth != expected_depth
                || path.words.len() != expected_words
                || offset != (i % (192 / depth)) * depth
                || w.cells.get(id).and_then(|c| c.input) != Some(Input::Challenge)
                || sources[id].len() != 24
            {
                return Err(RvmError::Statement);
            }
            let index = queries.next().ok_or(RvmError::Statement)?;
            b.query(&sources[id], offset, depth, index);
            // Both the level-zero lanes and the extension triples are ascending.
            let mut words = Vec::new();
            while words.len() < 8 * path.words.len() {
                words.extend_from_slice(leaves.next().ok_or(RvmError::Statement)?);
            }
            if words.len() != 8 * path.words.len() {
                return Err(RvmError::Statement);
            }
            b.merkle(&words, index, path, &root);
        }
    }
    if leaves.next().is_some() || queries.next().is_some() || paths.next().is_some() {
        return Err(RvmError::Statement);
    }
    Ok(())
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

/// Immutable verifier program for the indexed Poseidon2 reduction.
pub struct BlueprintProgram<const LIGHT: bool>(BlueprintVk<Poseidon2<LIGHT>>);
/// A verified indexed client on the existing binary N25 AIR.
pub type BlueprintExecution<const LIGHT: bool = false> = Binary<BlueprintProgram<LIGHT>>;

impl<const LIGHT: bool> BlueprintExecution<LIGHT> {
    /// Record both openings and the shared public and masked reductions.
    /// # Errors
    /// Rejects invalid proofs, unsupported transcripts and oversized tables.
    pub fn new(
        vk: BlueprintVk<Poseidon2<LIGHT>>,
        public: &[u64],
        proof: &SuccinctProof<Poseidon2<LIGHT>>,
    ) -> Result<Self> {
        let w = witness::generate_compact(|| vk.verify_succinct(public, proof))
            .map_err(|_| RvmError::Relation)?;
        let exec = Self {
            w,
            app: BlueprintProgram(vk),
            pvh: blueprint_hash(public),
        };
        if exec.rows()? > crate::leanvm::build::HEIGHT {
            return Err(RvmError::Statement);
        }
        Ok(exec)
    }

    /// Public index root and circuit identity, also bound in the fixed columns.
    #[must_use]
    pub fn key(&self, fixed: Commitment) -> Key {
        let mut iv = [0; 32];
        iv.copy_from_slice(&self.app.0.commitment()[..32]);
        Key {
            bytecode: self.app.0.index_root(),
            iv,
            fixed,
        }
    }

    /// Reuse the registered verifier AIR and schedule with a distinct fixed program.
    #[must_use]
    #[allow(
        clippy::unused_self,
        reason = "same accessor as the membership execution"
    )]
    pub fn air(&self) -> GkrKeccakMembership {
        GkrKeccakMembership(Poseidon2::<LIGHT>::PROFILE.into())
    }

    /// Number of check pairs in the binary arithmetic graph.
    #[must_use]
    pub fn equalities(&self) -> usize {
        self.w.checks.len()
    }

    // Count the exact instruction stream before allocating the fixed-height tables.
    fn rows(&self) -> Result<usize> {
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
        // Tag, leaf header, feed, four canonical lanes, four public checks.
        rows += 12 + 3 * words.div_ceil(9) + (8 * words).div_ceil(12);
        // Application key and header, fixed index root and its canonical copy.
        rows += 18 + 6 + 4 * w.digests.len() + 2 + 2 * w.tags.len() + 2 * w.draws.len();
        for message in &w.messages {
            rows += match message {
                Message::Start => return Err(RvmError::Statement),
                Message::Duplex(block) => 3 + 2 * block.len(),
                Message::Nonce(_) => 6,
            };
        }
        for n in [self.app.0.committed_n(), self.app.0.index_n()] {
            let config = pcs::schedule::<Poseidon2<LIGHT>>(n).map_err(|_| RvmError::Statement)?;
            for (bits, folds) in config.fold_grind.into_iter().zip(config.folds) {
                if bits != 0 && bits != 17 {
                    rows +=
                        folds * ((bits as usize / 8).div_ceil(4) + 2 * usize::from(bits % 8 != 0));
                }
            }
        }
        for path in &w.paths {
            let depth = path.siblings.len();
            let size = 8 * path.words.len();
            rows += 7 + depth.div_ceil(8) + 5 * depth + 3 * size.div_ceil(72) + size.div_ceil(12);
        }
        Ok(rows)
    }
}

impl<const LIGHT: bool> Program for BlueprintProgram<LIGHT> {
    fn compile(exec: &BlueprintExecution<LIGHT>) -> Result<(Base, usize)> {
        let mut b = Builder::new(crate::leanvm::build::HEIGHT);
        let w = &exec.w;
        let vk = &exec.app.0;
        let sources = arithmetic(&mut b, w);
        let mut bytes = b.literal(STATEMENT_TAG.to_le_bytes()).to_vec();
        for word in inputs(w, &sources, Input::Public) {
            if word.len() != 8 {
                return Err(RvmError::Statement);
            }
            bytes.extend_from_slice(word);
        }
        for (i, p) in b.leaf(&bytes).into_iter().enumerate() {
            let (_, lane) = b.canonical(p.value, Some(p), false, false);
            let row = b.row(PUBLIC);
            b.flag(row, 32 + i);
            for (j, &v) in lane.iter().rev().enumerate() {
                b.get(row, j, v);
            }
        }

        let mut digests = w
            .digests
            .iter()
            .map(|&d| digest(&mut b, d))
            .collect::<Vec<_>>()
            .into_iter();
        let witness = digests.next().ok_or(RvmError::Statement)?;
        let index = digest(&mut b, vk.index_root());
        let fixed = b.constants(vk.index_root());
        b.same(&index.0, &fixed);
        let mut literals = Vec::new();
        for &chunk in vk.commitment().as_chunks().0 {
            literals.push(b.literal(pcs::E::from(pcs::K(u64::from_le_bytes(chunk))).to_bytes()));
        }
        literals.push(b.literal(vk.header().to_bytes()));
        literals.extend(witness.1);
        openings::<LIGHT>(
            &mut b,
            w,
            &sources,
            literals,
            digests,
            [(vk.committed_n(), witness), (vk.index_n(), index)],
        )?;
        let (tables, rows) = b.finish();
        if rows != exec.rows()? {
            return Err(RvmError::Statement);
        }
        Ok((tables, rows))
    }
}
