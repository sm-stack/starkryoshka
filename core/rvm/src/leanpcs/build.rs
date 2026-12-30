//! Compile all three openings in the same graph as the PIOP reduction.
//! Only indices and trusted circuit parameters can affect fixed columns.
use super::{Air, LeanPcsMembership, RateProfile};
use crate::{
    leanvm::{
        PUBLIC,
        build::{Base, Binary, Builder, Hash, Port, Program, hashes::inputs},
    },
    proof::{
        Result, RvmError,
        late::{Commitment, Key},
    },
};
use alloc::vec::Vec;
use starkryoshka_leanpcs::{
    self as pcs, Poseidon2,
    witness::{self, Input, Message, Witness},
};
use starkryoshka_leanvm_verifier::sponge::OuterDigest;
use starkryoshka_membership::{
    self as membership, Proof, VerifyingKey, statement::Statement, v5z::transcript::AppSuite,
};

/// Trusted parameters for one membership circuit.
pub struct Parameters {
    pub(super) air: LeanPcsMembership,
    pub(super) log_rows: usize,
    pub(super) root: OuterDigest,
    pub(super) public: Statement,
}
/// Verified client proof and its recorded arithmetic.
pub type Execution = Binary<Parameters>;

impl Execution {
    /// Verify the client proof against a trusted index before compiling it.
    /// # Errors
    /// Rejects malformed statements and failed openings.
    pub fn new<const LIGHT: bool>(
        vk: &VerifyingKey<Poseidon2<LIGHT>>,
        public: &Statement,
        proof: &Proof,
    ) -> Result<Self> {
        let w = witness::generate_leanpcs(false, || {
            membership::verify(vk, public, proof).map_err(|_| pcs::PcsError::WhirShape)
        })
        .map_err(|_| RvmError::Relation)?;
        Ok(Self {
            w,
            app: Parameters {
                air: LeanPcsMembership(Poseidon2::<LIGHT>::PROFILE.into()),
                log_rows: vk.log_rows,
                root: vk.root,
                public: *public,
            },
            pvh: public.pvh(),
        })
    }
    /// The index and resolved PIOP key occupy the guest root and IV slots.
    #[must_use]
    pub fn key(&self, fixed: Commitment) -> Key {
        Key {
            bytecode: self.app.root,
            iv: self.app.public.piop,
            fixed,
        }
    }
    /// The rate fixed by the client verifier.
    #[must_use]
    pub fn air(&self) -> LeanPcsMembership {
        self.app.air
    }
}

impl Program for Parameters {
    fn compile(exec: &Execution) -> Result<(Base, usize)> {
        let height = 1 << (exec.air().schedule().log_degree - 6);
        let mut b = Builder::new(height);
        let sources = arithmetic(&mut b, &exec.w);
        // Source limbs are little endian. Statement::words and PUBLIC are big endian.
        let mut public = inputs(&exec.w, &sources, Input::Public);
        for i in 0..4 {
            let bytes = public.next().ok_or(RvmError::Statement)?;
            let row = b.row(PUBLIC);
            b.flag(row, 32 + i);
            for (j, &p) in bytes.iter().rev().enumerate() {
                b.get(row, j, p);
            }
        }
        match exec.air().0 {
            RateProfile::Rate16 => hashes::<false>(&mut b, exec, &sources)?,
            RateProfile::Rate4 => hashes::<true>(&mut b, exec, &sources)?,
        }
        Ok(b.finish())
    }
}

pub(crate) fn arithmetic(b: &mut Builder, w: &witness::Witness) -> Vec<Vec<Port>> {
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

type Halves = [[Port; 24]; 2];
pub(crate) fn digest(b: &mut Builder, root: OuterDigest) -> (Hash, Halves) {
    let mut halves = [[b.zero; 24]; 2];
    let hash = core::array::from_fn(|i| {
        let (p, mut bytes) = b.canonical(root[i], None, false, false);
        bytes.reverse();
        let start = (i % 2) * 8;
        halves[i / 2][start..start + 8].copy_from_slice(&bytes);
        p
    });
    (hash, halves)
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
    let table = digests.next().ok_or(RvmError::Statement)?;
    let index = digest(b, app.root);
    let fixed = b.constants(app.root);
    b.same(&index.0, &fixed);

    // The resolved claim prefix is fixed. Its trailing five K words are
    // observed separately, as sources shared with the pin equations.
    let label = Poseidon2::<LIGHT>::label(app.root, &app.public);
    let mut literals = Vec::new();
    for part in label[..label.len() - app.public.msg.len()].chunks(24) {
        let mut block = [0; 24];
        block[..part.len()].copy_from_slice(part);
        block.reverse();
        literals.push(b.literal(block));
    }
    literals.extend(witness.1);
    literals.extend(table.1);
    openings::<LIGHT>(
        b,
        w,
        sources,
        literals,
        digests,
        [
            (app.log_rows + 4, witness, None),
            (app.log_rows + 2, index, None),
            (app.log_rows + 6, table, None),
        ],
    )
}

// Replay the same PCS schedule and path layout for each application.
// The caller supplies its statement prefix and the initial roots in transcript order.
type Root = (Hash, Halves);
pub(crate) fn openings<const LIGHT: bool>(
    b: &mut Builder,
    w: &Witness,
    sources: &[Vec<Port>],
    mut literals: Vec<[Port; 24]>,
    mut digests: impl Iterator<Item = Root>,
    tables: impl IntoIterator<Item = (usize, Root, Option<Root>)>,
) -> Result<()> {
    let mut tags = 1;
    let mut roots = Vec::new();
    let mut work = Vec::new();
    for (n, initial, paired) in tables {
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
            roots.push((root, queries, depth, words, false));
            if level == 0
                && let Some((other, halves)) = paired
            {
                literals.extend(halves);
                roots.push((other, queries, depth, words, true));
            }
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
    let mut leaves = inputs(w, sources, Input::Leaf);
    let mut queries = inputs(w, sources, Input::Query);
    let mut coordinates = w.queries.iter();
    let mut paths = w.paths.iter();
    let mut positions = Vec::new();
    for (root, count, depth, expected_words, reuse) in roots {
        if !reuse {
            positions.clear();
        }
        for i in 0..count {
            let path = paths.next().ok_or(RvmError::Statement)?;
            if path.zeros != 0 || path.siblings.len() != depth || path.words.len() != expected_words
            {
                return Err(RvmError::Statement);
            }
            // Both level-zero paths must use the very same query ports.
            let index = if reuse {
                *positions.get(i).ok_or(RvmError::Statement)?
            } else {
                let index = queries.next().ok_or(RvmError::Statement)?;
                let &(id, offset, bits) = coordinates.next().ok_or(RvmError::Statement)?;
                if bits != depth
                    || offset != (i % (192 / depth)) * depth
                    || w.cells.get(id).and_then(|c| c.input) != Some(Input::Challenge)
                    || sources.get(id).is_none_or(|sample| sample.len() != 24)
                    || index.len() != 8
                {
                    return Err(RvmError::Statement);
                }
                b.query(&sources[id], offset, depth, index);
                positions.push(index);
                index
            };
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
    if leaves.next().is_some()
        || queries.next().is_some()
        || paths.next().is_some()
        || coordinates.next().is_some()
    {
        return Err(RvmError::Statement);
    }
    Ok(())
}

fn duplex(
    b: &mut Builder,
    w: &Witness,
    sources: &[Vec<Port>],
    literals: Vec<[Port; 24]>,
    work: Vec<u32>,
    tag_count: usize,
) -> Result<()> {
    let mut literals = literals.into_iter();
    let mut work = work.into_iter();
    let mut states = Vec::new();
    let mut tags = w.tags.iter().peekable();
    let mut capacity = [b.zero; 4];
    let one = b.constant(1);
    let nonce = b.constant(4);
    if w.tags.len() != tag_count {
        return Err(RvmError::Statement);
    }
    for (round, msg) in w.messages.iter().enumerate() {
        if let Some(&&(_, domain, header)) = tags.peek().filter(|t| t.0 == round) {
            capacity = [b.constant(domain), b.constant(header), b.zero, b.zero];
            tags.next();
        }
        let mut state = [b.zero; 16];
        state[12..].copy_from_slice(&capacity);
        let output = match msg {
            Message::Start => return Err(RvmError::Statement),
            Message::Nonce(id) => {
                state[..4].copy_from_slice(&b.pack(&sources[*id]));
                state[4] = nonce;
                let out = b.poseidon(state);
                let bits = work.next().ok_or(RvmError::Statement)? as usize;
                let (_, bytes) = b.canonical(out[0].value, Some(out[0]), false, bits == 17);
                // WORK checks exactly 17 bits. Shorter fold grinds use
                // whole bytes and a masked low-byte rotation.
                if bits != 17 {
                    b.same(&bytes[..bits / 8], &[b.zero; 8][..bits / 8]);
                    if !bits.is_multiple_of(8) {
                        let low =
                            b.rotate([[bytes[bits / 8], b.zero], [b.zero; 2]], 0, bits % 8)[0];
                        b.same(&[low], &[b.zero]);
                    }
                }
                out
            }
            Message::Duplex(block) => {
                for (i, id) in block.iter().enumerate() {
                    let bytes = if let Some(id) = id {
                        let mut padded = [b.zero; 24];
                        padded[..sources[*id].len()].copy_from_slice(&sources[*id]);
                        padded
                    } else {
                        literals.next().ok_or(RvmError::Statement)?
                    };
                    state[5 * i..5 * i + 4].copy_from_slice(&b.pack(&bytes));
                    state[5 * i + 4] = one;
                }
                b.poseidon(state)
            }
        };
        capacity.copy_from_slice(&output[12..]);
        states.push(output);
    }
    let mut draws = w.draws.iter();
    for value in inputs(w, sources, Input::Challenge) {
        for chunk in value.chunks(4) {
            let &(round, lane) = draws.next().ok_or(RvmError::Statement)?;
            let bytes = b.draw(states[round][lane]);
            b.same(&bytes, chunk);
        }
    }
    if draws.next().is_some()
        || tags.next().is_some()
        || literals.next().is_some()
        || work.next().is_some()
    {
        return Err(RvmError::Statement);
    }
    Ok(())
}
