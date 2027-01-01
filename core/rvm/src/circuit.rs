//! Circuit builder. It evaluates every operation as it is added, so one pass
//! over a program yields both its wiring and its witness.

#![allow(clippy::many_single_char_names, reason = "protocol notation")]

use crate::gadgets::{U, U2, sbox};
use alloc::{collections::BTreeMap, vec, vec::Vec};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary::{LEAF, LEAF16, NODE, node};
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2};

use crate::{
    air::{
        Arith, FOLD_LOG, HASH_TAG, Native, PUBLIC_CELL, PUBLIC_WORDS, TRANSCRIPT_TAG, coset_fold,
    },
    layout::{
        ADDRESS_BITS, CHUNK, CHUNKS_PER_PERM, Layout, MAX_ROW_LOG, MIN_ROW_LOG, PORTS, digits,
        small, subgroup,
    },
};

/// Levels of the largest Merkle tree.
const MAX_LEVELS: usize = 14;

/// Regions of the memory. Their first cells are known only once the circuit
/// is complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Region {
    Fixed,
    Constant,
    TapeIn,
    TapeOut,
    Heap,
}

/// A memory cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Var(pub(crate) Region, pub(crate) usize);

impl Var {
    /// The cell holding zero.
    pub const ZERO: Self = Self(Region::Fixed, 0);
    /// The cell holding one.
    pub const ONE: Self = Self(Region::Fixed, 1);
    const U: Self = Self(Region::Fixed, 2);
    const U2: Self = Self(Region::Fixed, 3);

    /// Public word `i`.
    #[must_use]
    pub const fn public(i: usize) -> Self {
        Self(Region::Fixed, PUBLIC_CELL + i)
    }
    /// The cell `i` places after this one.
    #[must_use]
    pub const fn at(self, i: usize) -> Self {
        Self(self.0, self.1 + i)
    }
}

/// Digest of eight cells as a leaf of two blocks.
#[must_use]
pub fn leaf_digest(cells: &[Ef]) -> Digest {
    starkryoshka_merkle::quaternary::leaf(0, cells).unwrap_or_default()
}

/// Six cells hold sixteen base values and two canonical zero lanes.
pub(crate) fn base_digest(cells: &[Ef]) -> Digest {
    let lanes: [Fp; 16] = core::array::from_fn(|i| cells[i / 3].0[i % 3]);
    starkryoshka_merkle::quaternary::leaf(0, &lanes).unwrap_or_default()
}

/// One permutation of a Merkle chain.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Link {
    pub input: [Fp; 16],
    /// Whether this is the first permutation of its chain.
    pub first: bool,
    /// A single full-width base leaf, with no sponge continuation.
    pub base: bool,
    /// Whether this is a tree node, with the position of the child.
    pub node: Option<usize>,
    /// First cell of the absorbed block.
    pub read: Option<Var>,
    pub index: Fp,
    pub point: Fp,
    pub generator: Fp,
}

/// One fold with its chains.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Fold {
    /// Leaves of the witness and the setup tree. The second exists for base
    /// folds only.
    pub leaves: [Option<Var>; 2],
    pub batch: Var,
    pub coins: Var,
    /// Folded value, then its point.
    pub out: Var,
    pub index: Var,
    pub generator: Var,
    pub roots: [Option<Var>; 2],
    /// First and last permutation of each chain, counted from the first.
    pub chains: [[usize; 2]; 2],
    pub middle: [Ef; 4],
}

/// One digit row.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Digits {
    pub input: Var,
    pub output: Var,
    /// Digits of the index.
    pub width: usize,
}

/// A Merkle opening of one leaf.
#[derive(Clone, Debug)]
pub struct Opening {
    /// Six cells for a base leaf, or whole four-cell sponge blocks.
    pub leaf: Vec<Ef>,
    /// Blocks of the leaf that are hashed.
    pub blocks: usize,
    /// Siblings of every level from the leaves, in order.
    pub path: Vec<[Digest; 3]>,
    /// Digests of the leaf and of each node above it, if the reader already
    /// hashed them. Otherwise empty.
    pub nodes: Vec<Digest>,
}

/// Inputs of a query that all queries of one round share.
#[derive(Clone, Copy, Debug)]
pub struct Round {
    /// Four consecutive cells with the folding coins.
    pub coins: Var,
    /// Cell of the generator of the evaluation domain.
    pub generator: Var,
    /// Batching coin of a base fold.
    pub batch: Var,
    /// First cell of each root.
    pub roots: [Option<Var>; 2],
}

/// What `formal/rvm` needs to find the rows of a program again: every use of a
/// row in the order of the program, also of a row that exists already, and the
/// steps of the transcript.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Event {
    /// The cell of a constant, or the output of a gate, a dot or a seventh power.
    Cell(Var),
    /// A gate without an output of its own.
    Gate(usize),
    /// A digit row.
    Digit(usize),
    /// The first cell of a message. Its padding follows.
    Absorb(Var),
    Absorbed,
    Draw(Var),
}

/// A circuit under construction with all its values.
#[derive(Clone, Debug)]
pub struct Circuit {
    pub(crate) fixed: [Ef; PORTS],
    constants: Vec<Fp>,
    constant_cells: BTreeMap<u64, Var>,
    tape_in: Vec<Ef>,
    tape_out: Vec<Ef>,
    heap: Vec<Ef>,
    memo: BTreeMap<Vec<Var>, Var>,
    /// Transcript state after the last block.
    pub(crate) state: [Fp; 16],
    pub(crate) blocks: Vec<[Fp; 16]>,
    /// Blocks that start another transcript.
    restarts: Vec<usize>,
    drawn: usize,
    pub(crate) gates: Vec<[Var; 4]>,
    pub(crate) dots: Vec<[Var; 8]>,
    pub(crate) sboxes: Vec<[Var; 3]>,
    pub(crate) equality: Vec<[Var; 4]>,
    pub(crate) digits: Vec<Digits>,
    pub(crate) folds: [Vec<Fold>; 2],
    pub(crate) chain: Vec<Link>,
    #[cfg(test)]
    pub(crate) events: Vec<Event>,
}

/// State before the first block of a transcript.
const fn fresh() -> [Fp; 16] {
    let mut state = [Fp::ZERO; 16];
    state[12] = TRANSCRIPT_TAG;
    state
}

impl Circuit {
    /// An empty circuit for one public statement.
    #[must_use]
    pub fn new(public: [Fp; PUBLIC_WORDS]) -> Self {
        let mut fixed = [Ef::ZERO; PORTS];
        fixed[1] = Ef::ONE;
        fixed[2] = U;
        fixed[3] = U2;
        for (f, w) in fixed[PUBLIC_CELL..].iter_mut().zip(public) {
            *f = Ef::from_base(w);
        }
        Self {
            fixed,
            constants: Vec::new(),
            constant_cells: BTreeMap::new(),
            tape_in: Vec::new(),
            // The first block of outputs belongs to the program hash.
            tape_out: vec![Ef::ZERO; 4],
            heap: Vec::new(),
            memo: BTreeMap::new(),
            state: fresh(),
            blocks: Vec::new(),
            restarts: Vec::new(),
            drawn: 4,
            gates: Vec::new(),
            dots: Vec::new(),
            sboxes: Vec::new(),
            equality: Vec::new(),
            digits: Vec::new(),
            folds: [Vec::new(), Vec::new()],
            chain: Vec::new(),
            #[cfg(test)]
            events: Vec::new(),
        }
    }
    pub(crate) fn constant_count(&self) -> usize {
        self.constants.len()
    }
    /// Value of a cell.
    #[must_use]
    pub fn get(&self, v: Var) -> Ef {
        let i = v.1;
        match v.0 {
            Region::Fixed => self.fixed.get(i).copied(),
            Region::Constant => self.constants.get(i).map(|&c| Ef::from_base(c)),
            Region::TapeIn => self.tape_in.get(i).copied(),
            Region::TapeOut => self.tape_out.get(i).copied(),
            Region::Heap => self.heap.get(i).copied(),
        }
        .unwrap_or_default()
    }
    /// A cell with an unconstrained value.
    pub fn witness(&mut self, value: Ef) -> Var {
        let v = Var(Region::Heap, self.heap.len());
        self.heap.push(value);
        v
    }
    /// Consecutive cells with unconstrained values.
    pub fn witnesses(&mut self, values: &[Ef]) -> Var {
        let v = Var(Region::Heap, self.heap.len());
        self.heap.extend(values);
        v
    }
    /// Constrain two cells to be equal.
    pub fn equal(&mut self, a: Var, b: Var) {
        #[cfg(test)]
        self.events.push(Event::Gate(self.gates.len()));
        self.gates.push([a, Var::ONE, Var::ZERO, b]);
    }
    /// The reciprocal of a cell.
    pub fn inverse(&mut self, a: Var) -> Var {
        let value = self.get(a).inv().unwrap_or_default();
        let v = self.witness(value);
        #[cfg(test)]
        self.events.push(Event::Gate(self.gates.len()));
        self.gates.push([a, v, Var::ZERO, Var::ONE]);
        v
    }
    /// Overwrite a heap cell, as a cheating prover would.
    #[cfg(test)]
    pub(crate) fn forge(&mut self, v: Var, value: Ef) {
        match v.0 {
            Region::TapeIn => self.tape_in[v.1] = value,
            region => {
                assert_eq!(region, Region::Heap);
                self.heap[v.1] = value;
            }
        }
    }
    /// Number of cells with free use.
    #[cfg(test)]
    pub(crate) const fn heap_len(&self) -> usize {
        self.heap.len()
    }
    /// Consecutive cells to be filled by [`Self::assign`].
    pub fn reserve(&mut self, count: usize) -> Var {
        self.witnesses(&vec![Ef::ZERO; count])
    }
    /// Give a reserved cell the value of another cell.
    pub fn assign(&mut self, to: Var, from: Var) {
        let value = self.get(from);
        if let (Region::Heap, Some(cell)) = (to.0, self.heap.get_mut(to.1)) {
            *cell = value;
        }
        self.equal(from, to);
    }
    /// Copy cells to consecutive places.
    pub fn gather(&mut self, cells: &[Var]) -> Var {
        let values: Vec<Ef> = cells.iter().map(|&c| self.get(c)).collect();
        let v = self.witnesses(&values);
        for (i, &c) in cells.iter().enumerate() {
            self.equal(c, v.at(i));
        }
        v
    }

    /// Start an independent transcript at the next block. The generic machine
    /// has a single transcript, so only [`Self::finish_restarted`] completes
    /// such a circuit, for a relation that fixes every restart.
    pub(crate) fn restart(&mut self) {
        self.restarts.push(self.blocks.len());
        self.state = fresh();
        self.drawn = 4;
    }
    /// Absorb one message, in whole blocks of four cells.
    ///
    /// The padding is constrained to zero. A prover who chose the padding of
    /// an empty block could sample the challenges after it again, without
    /// changing those before it. Query positions would then be ground a few
    /// at a time.
    pub fn absorb(&mut self, message: &[Ef]) -> Var {
        let first = Var(Region::TapeIn, self.tape_in.len());
        #[cfg(test)]
        self.events.push(Event::Absorb(first));
        for block in message.chunks(4) {
            self.absorb_block(block);
        }
        for i in message.len()..message.len().next_multiple_of(4) {
            self.equal(Var::ZERO, first.at(i));
        }
        #[cfg(test)]
        self.events.push(Event::Absorbed);
        first
    }
    /// Absorb one block without a constraint on its padding.
    fn absorb_block(&mut self, block: &[Ef]) {
        let mut cells = [Ef::ZERO; 4];
        cells[..block.len()].copy_from_slice(block);
        self.tape_in.extend(cells);
        self.state[..12].copy_from_slice(cells.map(|c| c.0).as_flattened());
        self.blocks.push(self.state);
        Poseidon2::permute(&mut self.state);
        for lanes in self.state[..12].as_chunks::<3>().0 {
            self.tape_out.push(Ef(*lanes));
        }
        self.drawn = 0;
    }
    /// The next challenge.
    pub fn draw(&mut self) -> Var {
        if self.drawn == 4 {
            let first = Var(Region::TapeIn, self.tape_in.len());
            #[cfg(test)]
            self.events.push(Event::Absorb(first));
            self.absorb_block(&[]);
            for i in 0..4 {
                self.equal(Var::ZERO, first.at(i));
            }
            #[cfg(test)]
            self.events.push(Event::Absorbed);
        }
        let i = self.tape_out.len() - 4 + self.drawn;
        self.drawn += 1;
        #[cfg(test)]
        self.events.push(Event::Draw(Var(Region::TapeOut, i)));
        Var(Region::TapeOut, i)
    }

    /// Low `width` base-four digits of the canonical first lane of a cell.
    pub fn index(&mut self, input: Var, width: usize) -> Var {
        if width < digits::MIN {
            // The last ZisK round draws 14 bits. Truncate to 16 first so
            // shifting cannot wrap in Goldilocks, truncate again, then
            // undo the shift. Both truncations use the existing digit chip.
            let low = self.index(input, digits::MIN);
            let shift = 2 * (digits::MIN - width);
            let scale = self.base(small(1 << shift));
            let shifted = self.mul(low, scale);
            let truncated = self.index(shifted, digits::MIN);
            let inverse = self.base(Fp::HALF.pow(shift as u64));
            return self.mul(truncated, inverse);
        }
        let mask = (1 << (2 * width)) - 1;
        let value = Fp::from_u64(self.get(input).0[0].as_u64() & mask);
        let output = self.witness(Ef::from_base(value));
        #[cfg(test)]
        self.events.push(Event::Digit(self.digits.len()));
        self.digits.push(Digits {
            input,
            output,
            width,
        });
        output
    }
    /// Constrain the low `width` base-four digits of a lane to be zero.
    pub fn work(&mut self, input: Var, width: usize) {
        #[cfg(test)]
        self.events.push(Event::Digit(self.digits.len()));
        self.digits.push(Digits {
            input,
            output: Var::ZERO,
            width,
        });
    }

    /// Constrain a cell to hold a base element below `2^16`.
    pub fn short(&mut self, x: Var) {
        self.limb(x, digits::MIN);
    }
    /// Constrain a cell to hold a base element. Every element has this
    /// decomposition into 28, 28 and 8 bits, including `-1`, which
    /// [`Self::index`] refuses.
    pub fn base_element(&mut self, x: Var) {
        const WIDTH: usize = digits::MIN + digits::FLAGS;
        const { assert!(4 * WIDTH + 2 * digits::MIN >= 64) };
        let mut rest = self.get(x).0[0].as_u64();
        let mut scale = Fp::ONE;
        let terms = [WIDTH, WIDTH, digits::MIN].map(|width| {
            let limb = self.witness(Ef::from_u64(rest & ((1 << (2 * width)) - 1)));
            self.limb(limb, width);
            rest >>= 2 * WIDTH;
            let term = (scale, limb);
            scale *= Fp::from_u64(1 << (2 * WIDTH));
            term
        });
        let sum = self.linear(terms, Var::ZERO);
        self.equal(x, sum);
    }
    /// The constraint of [`Self::base_element`] without a digit row. The base
    /// field is where `x^p = x`. For `p = 2^64 - 2^32 + 1` that is
    /// `x^(2^64) = x^(2^32)`, also at zero. It takes 64 squarings.
    pub fn base_power(&mut self, x: Var) {
        let square = |c: &mut Self, x: Var| (0..32).fold(x, |x, _| c.mul(x, x));
        let half = square(self, x);
        let full = square(self, half);
        self.equal(half, full);
    }
    /// The output of a digit row is a base element, so a cell that is its own
    /// output is one, with at most `width` digits.
    fn limb(&mut self, x: Var, width: usize) {
        #[cfg(test)]
        self.events.push(Event::Digit(self.digits.len()));
        self.digits.push(Digits {
            input: x,
            output: x,
            width,
        });
    }

    /// `w prod_i (1 + c_i (x^(2^i) - 1))` for `steps` coins from `coins`.
    /// The coins must be followed by zeros up to a multiple of eight.
    pub fn equality(&mut self, coins: Var, steps: usize, point: Var, weight: Var) -> Var {
        let (mut x, mut w) = (point, weight);
        for i in 0..steps.div_ceil(8) {
            let coins = coins.at(8 * i);
            let (mut vx, mut vw) = (self.get(x), self.get(w));
            for j in 0..8 {
                vw *= Ef::ONE + self.get(coins.at(j)) * (vx - Ef::ONE);
                vx = vx.square();
            }
            let out = self.witnesses(&[vw, vx]);
            self.equality.push([coins, x, w, out]);
            (w, x) = (out, out.at(1));
        }
        w
    }

    fn chain(&mut self, leaf: Var, base: bool, opening: &Opening, index: u64, g: Fp) -> [usize; 2] {
        let first = self.chain.len();
        let mut state = [Fp::ZERO; 16];
        state[12..].copy_from_slice(&LEAF);
        let (mut rest, mut point, mut generator) = (index, Fp::COSET_SHIFT, g);
        let mut link = Link {
            input: state,
            first: true,
            base,
            node: None,
            read: None,
            index: Fp::from_u64(rest),
            point,
            generator,
        };
        let known = |level: usize| opening.nodes.get(level).copied();
        let mut digest = Digest::default();
        for b in 0..opening.blocks {
            let read = leaf.at(4 * b);
            for i in 0..4 {
                state[3 * i..3 * i + 3].copy_from_slice(&self.get(read.at(i)).0);
            }
            if base {
                state[12..15].copy_from_slice(&self.get(read.at(4)).0);
                state[15] = self.get(read.at(5)).0[0] + LEAF16;
            }
            (link.input, link.read, link.first) = (state, Some(read), b == 0);
            self.chain.push(link);
            if let Some(node) = known(0).filter(|_| b + 1 == opening.blocks) {
                digest = node;
                continue;
            }
            digest.copy_from_slice(&state[..4]);
            Poseidon2::permute(&mut state);
            digest = core::array::from_fn(|i| digest[i] + state[i]);
        }
        for (level, siblings) in opening.path.iter().enumerate() {
            let b = (rest & 3) as usize;
            let mut children = [Digest::default(); 4];
            let mut others = siblings.iter();
            for (i, c) in children.iter_mut().enumerate() {
                *c = if i == b {
                    digest
                } else {
                    others.next().copied().unwrap_or_default()
                };
            }
            state.copy_from_slice(children.as_flattened());
            state[15] += NODE;
            rest >>= 2;
            point *= generator.pow(b as u64);
            generator = generator.pow(4);
            self.chain.push(Link {
                input: state,
                first: false,
                base: false,
                node: Some(b),
                read: None,
                index: Fp::from_u64(rest),
                point,
                generator,
            });
            digest = known(level + 1).unwrap_or_else(|| {
                digest.copy_from_slice(&state[..4]);
                Poseidon2::permute(&mut state);
                core::array::from_fn(|i| digest[i] + state[i])
            });
        }
        [first, self.chain.len() - 1]
    }

    /// Open one leaf, or two base leaves, authenticate them at the sampled
    /// index and fold them. Returns the value; its point is the next cell.
    pub fn query(&mut self, round: &Round, index: Var, openings: [Option<&Opening>; 2]) -> Var {
        let position = self.get(index).0[0].as_u64();
        let generator = self.get(round.generator).0[0];
        let mut leaves = [None; 2];
        let mut chains = [[0; 2]; 2];
        for (i, opening) in openings.iter().enumerate() {
            if let Some(o) = opening {
                let leaf = self.witnesses(&o.leaf);
                leaves[i] = Some(leaf);
                chains[i] = self.chain(leaf, openings[1].is_some(), o, position, generator);
            }
        }
        let batch = self.get(round.batch);
        let cell = |i: usize, k: usize| leaves[i].map_or(Ef::ZERO, |l: Var| self.get(l.at(k)));
        let leaf: [Ef; 16] = core::array::from_fn(|k| {
            if leaves[1].is_some() {
                let lane = |i| cell(i, k / 3).0[k % 3];
                batch * lane(1) + lane(0)
            } else {
                cell(0, k)
            }
        });
        let x = Fp::COSET_SHIFT * generator.pow(position);
        let mut inverse = Ef::from_base(x.inv().unwrap_or(Fp::ZERO));
        let points = core::array::from_fn(|_| {
            let v = inverse;
            inverse = inverse.square();
            v
        });
        let coins = core::array::from_fn(|i| self.get(round.coins.at(i)));
        let (middle, value) = coset_fold(&mut Native, &leaf, None, &points, &coins);
        let value = value * Fp::HALF.pow(FOLD_LOG as u64);
        let out = self.witnesses(&[value, Ef::from_base(x.pow(1 << FOLD_LOG))]);
        let fold = Fold {
            leaves,
            batch: round.batch,
            coins: round.coins,
            out,
            index,
            generator: round.generator,
            roots: round.roots,
            chains,
            middle,
        };
        self.folds[usize::from(leaves[1].is_none())].push(fold);
        out
    }

    /// Digest of eight cells as a Merkle leaf of two blocks. The two returned
    /// cells hold its lanes, `[d0, d1, d2]` and `[d3, 0, 0]`.
    ///
    /// This is a query to a tree without levels. The fold of the block has no
    /// meaning, but its row drives the chain.
    pub fn compress(&mut self, input: [Var; 8]) -> Var {
        let mut cells = [Var::ZERO; 1 << FOLD_LOG];
        cells[..8].copy_from_slice(&input);
        let leaf: Vec<Ef> = cells.iter().map(|&c| self.get(c)).collect();
        let root = subgroup(FOLD_LOG);
        let generator = self.base(root);
        let coins = self.gather(&[Var::ZERO; 4]);
        let digest = leaf_digest(&leaf[..8]);
        let out = self.witnesses(&[
            Ef([digest[0], digest[1], digest[2]]),
            Ef::from_base(digest[3]),
        ]);
        let round = Round {
            coins,
            generator,
            batch: Var::ZERO,
            roots: [Some(out), None],
        };
        let opening = Opening {
            leaf,
            blocks: 2,
            path: Vec::new(),
            nodes: Vec::new(),
        };
        self.query(&round, Var::ZERO, [Some(&opening), None]);
        if let Some(leaf) = self.folds[1].last().and_then(|f| f.leaves[0]) {
            for (i, &c) in input.iter().enumerate() {
                self.equal(c, leaf.at(i));
            }
        }
        out
    }

    /// Add rows without effect until the circuit has the block sizes of
    /// `target`. Programs of different sizes then share one layout.
    fn pad(&mut self, target: &Layout) -> Option<()> {
        if !target.is_valid() {
            return None;
        }
        // Zero cells for the inputs of empty rows.
        let zeros = self.reserve(8);
        let folds = [target.base_folds, target.ext_folds];
        let mut missing = [0; 2];
        for i in 0..2 {
            missing[i] = folds[i].checked_sub(self.folds[i].len())?;
        }
        let mut permutations = target.chain.checked_sub(self.chain.len())?;
        let mut chains = 2 * missing[0] + missing[1];
        for (i, trees) in [(0, 2), (1, 1)] {
            for _ in 0..missing[i] {
                // Both chains of a base fold have the same length.
                // Leave excess slots for the final dummy. Its zero leaf
                // can span extra rate blocks without increasing tree depth.
                let most = if trees == 2 {
                    1 + MAX_LEVELS
                } else if chains == trees {
                    permutations
                } else {
                    2 * (i + 1) + MAX_LEVELS
                };
                let spare = permutations.checked_sub(chains)?;
                let length = (1 + spare / trees).min(most);
                permutations -= trees * length;
                chains -= trees;
                self.empty_query(zeros, trees, length);
            }
        }
        if permutations != 0 {
            return None;
        }
        for _ in self.digits.len()..target.digits {
            self.work(Var::ZERO, digits::MIN);
        }
        for _ in self.equality.len()..target.equality {
            self.equality(zeros, 8, Var::ZERO, Var::ZERO);
        }
        for _ in self.blocks.len() + 1..target.transcript {
            self.absorb_block(&[]);
        }
        Some(())
    }
    /// Open zero leaves with chains of the given length.
    fn empty_query(&mut self, zeros: Var, trees: usize, length: usize) {
        let levels = (length - 1).min(MAX_LEVELS);
        // Only the fold prefix is read by the fold chip. All additional
        // blocks are private to this dummy and have consecutive addresses.
        let cells = if trees == 2 {
            6
        } else {
            16.max(4 * (length - levels))
        };
        let opening = Opening {
            leaf: vec![Ef::ZERO; cells],
            blocks: length - levels,
            path: vec![[Digest::default(); 3]; levels],
            nodes: Vec::new(),
        };
        let mut digest = if trees == 2 {
            base_digest(&opening.leaf)
        } else {
            leaf_digest(&opening.leaf[..4 * opening.blocks])
        };
        for _ in 0..levels {
            let zero = Digest::default();
            digest = node([digest, zero, zero, zero]);
        }
        let [x, y, z, w] = digest;
        let root = self.witnesses(&[Ef([x, y, z]), Ef::from_base(w)]);
        let order = FOLD_LOG + 2 * levels;
        let generator = self.base(subgroup(order));
        let both = trees == 2;
        let round = Round {
            coins: zeros,
            generator,
            batch: Var::ZERO,
            roots: [Some(root), both.then_some(root)],
        };
        let second = both.then_some(&opening);
        self.query(&round, Var::ZERO, [Some(&opening), second]);
    }

    /// Complete the circuit with the block sizes of `target`. Returns `None`
    /// if it does not fit.
    #[must_use]
    pub fn finish_as(mut self, target: &Layout) -> Option<Finished> {
        if !self.restarts.is_empty() {
            return None;
        }
        self.pad(target)?;
        self.absorb_block(&[]);
        self.complete(target)
    }

    /// Complete the circuit. Returns `None` if it exceeds every supported
    /// trace of at least `min_row_log`.
    #[must_use]
    pub fn finish(self, min_row_log: usize) -> Option<Finished> {
        self.restarts
            .is_empty()
            .then(|| self.finish_any(min_row_log))?
    }
    /// Complete a circuit with exactly `R > 0` restarts and return them too.
    pub(crate) fn finish_restarted<const R: usize>(
        self,
        min_row_log: usize,
    ) -> Option<(Finished, [usize; R])> {
        const { assert!(R > 0) };
        let restarts = self.restarts.as_slice().try_into().ok()?;
        Some((self.finish_any(min_row_log)?, restarts))
    }
    fn finish_any(mut self, min_row_log: usize) -> Option<Finished> {
        self.absorb_block(&[]);
        let mut l = self.sizes();
        l.row_log = (min_row_log.max(MIN_ROW_LOG)..=MAX_ROW_LOG)
            .find(|&row_log| Layout { row_log, ..l }.is_valid())?;
        self.complete(&l)
    }
    /// Exact unpadded footprint, including the terminal transcript block.
    /// The requested log is retained even if a resource limit is exceeded.
    #[must_use]
    pub fn required_layout(&self, row_log: usize) -> Layout {
        let mut l = self.sizes();
        l.row_log = row_log;
        l.transcript += 1;
        l.memory = (l.heap() + self.heap.len()).div_ceil(PORTS);
        l
    }
    /// Smallest block sizes.
    fn sizes(&self) -> Layout {
        let mut l = Layout {
            row_log: 0,
            hash: 0,
            transcript: self.blocks.len(),
            chain: self.chain.len(),
            base_folds: self.folds[0].len(),
            ext_folds: self.folds[1].len(),
            digits: self.digits.len(),
            equality: self.equality.len(),
            dots: self.dots.len().div_ceil(2),
            sboxes: self.sboxes.len().div_ceil(4),
            gates: self.gates.len().div_ceil(4),
            constants: self.constants.len().div_ceil(PORTS),
            memory: 0,
        };
        // Fill the last block of the program hash with empty gates.
        let chunks = |l: &Layout| l.program_rows() + CHUNK * l.constants;
        while !chunks(&l).is_multiple_of(CHUNKS_PER_PERM) {
            l.gates += 1;
        }
        l.hash = chunks(&l) / CHUNKS_PER_PERM;
        l.memory = (l.heap() + self.heap.len()).div_ceil(PORTS);
        l
    }
    fn complete(mut self, layout: &Layout) -> Option<Finished> {
        // The outputs of the last block are not exported.
        self.tape_out.truncate(4 * self.blocks.len());
        let own = self.sizes();
        let fits = own.dots <= layout.dots
            && own.sboxes <= layout.sboxes
            && own.gates <= layout.gates
            && own.constants <= layout.constants
            && layout.heap() + self.heap.len() <= PORTS * layout.memory;
        let fixed = |l: &Layout| {
            [
                l.transcript,
                l.chain,
                l.base_folds,
                l.ext_folds,
                l.digits,
                l.equality,
            ]
        };
        if !layout.is_valid() || !fits || fixed(&own) != fixed(layout) {
            return None;
        }
        let mut finished = Finished {
            circuit: self,
            layout: *layout,
            chunks: Vec::new(),
        };
        finished.chunks = finished.program();
        Some(finished)
    }
}

impl Arith for Circuit {
    type V = Var;
    fn constant(&mut self, c: Ef) -> Var {
        if c == Ef::from_base(c.0[0]) {
            return self.base(c.0[0]);
        }
        if c == U {
            return Var::U;
        }
        if c == U2 {
            return Var::U2;
        }
        let [d, x, y] = c.0.map(|c| self.base(c));
        self.dot(&[(x, Var::U), (y, Var::U2)], d)
    }
    fn base(&mut self, c: Fp) -> Var {
        if c == Fp::ZERO {
            return Var::ZERO;
        }
        if c == Fp::ONE {
            return Var::ONE;
        }
        let next = Var(Region::Constant, self.constants.len());
        let v = *self.constant_cells.entry(c.as_u64()).or_insert(next);
        if v == next {
            self.constants.push(c);
        }
        #[cfg(test)]
        self.events.push(Event::Cell(v));
        v
    }
    fn fma(&mut self, a: Var, b: Var, d: Var) -> Var {
        if a == Var::ZERO || b == Var::ZERO {
            return d;
        }
        if d == Var::ZERO && (a == Var::ONE || b == Var::ONE) {
            return if a == Var::ONE { b } else { a };
        }
        let key = vec![a.min(b), a.max(b), d];
        if let Some(&v) = self.memo.get(&key) {
            #[cfg(test)]
            self.events.push(Event::Cell(v));
            return v;
        }
        let value = self.get(a) * self.get(b) + self.get(d);
        let out = self.witness(value);
        #[cfg(test)]
        self.events.push(Event::Cell(out));
        self.gates.push([a, b, d, out]);
        self.memo.insert(key, out);
        out
    }
    fn dot(&mut self, pairs: &[(Var, Var)], d: Var) -> Var {
        let mut pairs: Vec<(Var, Var)> = pairs
            .iter()
            .filter(|(a, b)| *a != Var::ZERO && *b != Var::ZERO)
            .copied()
            .collect();
        let mut sum = d;
        if sum == Var::ZERO
            && let Some(i) = pairs
                .iter()
                .position(|p| p.0 == Var::ONE || p.1 == Var::ONE)
        {
            let (a, b) = pairs.swap_remove(i);
            sum = if a == Var::ONE { b } else { a };
        }
        for part in pairs.chunks(3) {
            if let &[(a, b)] = part {
                sum = self.fma(a, b, sum);
                continue;
            }
            let mut wires = [Var::ZERO; 8];
            for (w, &(a, b)) in wires[..6].as_chunks_mut::<2>().0.iter_mut().zip(part) {
                *w = [a.min(b), a.max(b)];
            }
            wires[6] = sum;
            let key = wires[..7].to_vec();
            sum = if let Some(&v) = self.memo.get(&key) {
                v
            } else {
                let value = part
                    .iter()
                    .fold(self.get(sum), |v, &(a, b)| v + self.get(a) * self.get(b));
                wires[7] = self.witness(value);
                self.dots.push(wires);
                self.memo.insert(key, wires[7]);
                wires[7]
            };
            #[cfg(test)]
            self.events.push(Event::Cell(sum));
        }
        sum
    }
    fn seventh(&mut self, x: Var, k: Fp) -> Var {
        let value = sbox(self.get(x) + k);
        let k = self.base(k);
        let out = self.witness(value);
        #[cfg(test)]
        self.events.push(Event::Cell(out));
        self.sboxes.push([x, k, out]);
        out
    }
}

/// A complete circuit.
#[derive(Clone, Debug)]
pub struct Finished {
    pub(crate) circuit: Circuit,
    /// Block sizes.
    pub layout: Layout,
    /// Program words, four for each row of the program, then the constants.
    pub(crate) chunks: Vec<[Fp; CHUNK]>,
}

/// Sixteen control columns of one program row.
pub(crate) type Control = [usize; PORTS];

/// Pack control columns `48..64` of a program row.
fn pack(c: &Control) -> [Fp; CHUNK] {
    let word = |at: usize| {
        (0..4).rev().fold(Fp::ZERO, |v, i| {
            v * Fp::from_u64(1 << ADDRESS_BITS) + small(c[at + i])
        })
    };
    [word(12), word(0), word(4), word(8)]
}

impl Finished {
    /// Absolute address of a cell.
    pub(crate) fn address(&self, v: Var) -> usize {
        let l = &self.layout;
        v.1 + match v.0 {
            Region::Fixed => 0,
            Region::Constant => PORTS,
            Region::TapeIn => l.tape_in(),
            Region::TapeOut => l.tape_out(),
            Region::Heap => l.heap(),
        }
    }
    /// Control columns of all program rows in order.
    pub(crate) fn controls(&self) -> Vec<Control> {
        let (c, l) = (&self.circuit, &self.layout);
        let at = |v: Var| self.address(v);
        let mut rows: Vec<Control> = Vec::with_capacity(l.program_rows());
        let chain = 1 + l.hash + l.transcript;
        for f in c.folds.iter().flatten() {
            let mut first = [0; PORTS];
            let mut second = [0; PORTS];
            for i in 0..2 {
                if let (Some(leaf), Some(root)) = (f.leaves[i], f.roots[i]) {
                    first[12 + i] = at(leaf);
                    second[i] = at(root);
                    second[2 + i] = chain + f.chains[i][0];
                    second[4 + i] = chain + f.chains[i][1];
                    second[6 + i] = at(leaf);
                }
            }
            if f.leaves[1].is_some() {
                first[14] = at(f.batch);
            }
            second[12..].copy_from_slice(&[f.coins, f.out, f.index, f.generator].map(at));
            rows.extend([first, second]);
        }
        for d in &c.digits {
            let mut row = [0; PORTS];
            for (i, x) in row[..digits::FLAGS].iter_mut().enumerate() {
                *x = usize::from(d.width > digits::MIN + i);
            }
            row[12] = at(d.input);
            row[13] = at(d.output);
            rows.push(row);
        }
        for e in &c.equality {
            let mut row = [0; PORTS];
            row[12..].copy_from_slice(&e.map(at));
            rows.push(row);
        }
        let mut wired = |cells: Vec<[usize; PORTS]>, count: usize| {
            let missing = count - cells.len();
            rows.extend(cells);
            rows.extend(core::iter::repeat_n([0; PORTS], missing));
        };
        let dots = c.dots.chunks(2).map(|pair| {
            let mut row = [0; PORTS];
            for (row, d) in row.as_chunks_mut::<8>().0.iter_mut().zip(pair) {
                *row = d.map(at);
            }
            row
        });
        wired(dots.collect(), l.dots);
        let sboxes = c.sboxes.chunks(4).map(|group| {
            let mut row = [0; PORTS];
            // An empty lane is `(0 + 0)^7 = 0`.
            for (i, s) in group.iter().enumerate() {
                for (j, &v) in s.iter().enumerate() {
                    row[4 * j + i] = at(v);
                }
            }
            row
        });
        wired(sboxes.collect(), l.sboxes);
        let gates = c.gates.chunks(4).map(|group| {
            let mut row = [0; PORTS];
            for (row, g) in row.as_chunks_mut::<4>().0.iter_mut().zip(group) {
                *row = g.map(at);
            }
            row
        });
        wired(gates.collect(), l.gates);
        rows
    }
    fn program(&self) -> Vec<[Fp; CHUNK]> {
        let mut chunks: Vec<[Fp; CHUNK]> = self.controls().iter().map(pack).collect();
        let mut constants = self.circuit.constants.clone();
        constants.resize(PORTS * self.layout.constants, Fp::ZERO);
        chunks.extend(constants.as_chunks::<CHUNK>().0);
        chunks
    }
    /// Input states of the permutations that hash the program.
    pub(crate) fn hash_states(&self) -> (Vec<[Fp; 16]>, [Fp; 16]) {
        let mut state = [Fp::ZERO; 16];
        state[12] = HASH_TAG;
        let inputs = self
            .chunks
            .as_chunks::<CHUNKS_PER_PERM>()
            .0
            .iter()
            .map(|block| {
                state[..12].copy_from_slice(block.as_flattened());
                let input = state;
                Poseidon2::permute(&mut state);
                input
            })
            .collect();
        (inputs, state)
    }
    /// Digest of the program.
    #[must_use]
    pub fn program_digest(&self) -> Digest {
        let (_, s) = self.hash_states();
        [s[0], s[1], s[2], s[3]]
    }
    /// Values of all memory cells.
    pub(crate) fn memory(&self, state: &[Fp; 16]) -> Vec<Ef> {
        let (c, l) = (&self.circuit, &self.layout);
        let mut out = c.fixed.to_vec();
        out.extend(c.constants.iter().map(|&c| Ef::from_base(c)));
        out.resize(l.tape_in(), Ef::ZERO);
        out.extend(&c.tape_in);
        out.extend(state[..12].as_chunks::<3>().0.iter().map(|&x| Ef(x)));
        out.extend(&c.tape_out[4..]);
        out.extend(&c.heap);
        out.resize(PORTS * l.memory, Ef::ZERO);
        out
    }
}
