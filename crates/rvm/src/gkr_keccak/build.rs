//! Record the reduction and its single WHIR opening in one graph.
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
        let sources = b.sources(&exec.w);
        b.edges(&exec.w);
        b.zero = b.constant(0);
        for (cell, bytes) in exec.w.cells.iter().zip(&sources) {
            if cell.input.is_none() {
                for (limb, chunk) in cell.word.iter().zip(bytes.chunks(8)) {
                    let constant = b.literal(limb.to_le_bytes());
                    b.same(chunk, &constant);
                }
            }
        }

        statement(&mut b, exec, &sources)?;
        match exec.air().0 {
            RateProfile::Rate16 => hashes::<false>(&mut b, exec, &sources)?,
            RateProfile::Rate4 => hashes::<true>(&mut b, exec, &sources)?,
        }
        Ok(b.finish())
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
    let mut roots = Vec::new();
    let mut work = Vec::new();
    let config = pcs::schedule::<Poseidon2<LIGHT>>(16).map_err(|_| RvmError::Statement)?;
    let mut remaining = 16;
    for (level, &queries) in config.queries.iter().enumerate() {
        let (root, halves) = if level == 0 {
            witness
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
    if digests.next().is_some() {
        return Err(RvmError::Statement);
    }
    duplex(b, w, sources, literals, work, 2)?;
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
