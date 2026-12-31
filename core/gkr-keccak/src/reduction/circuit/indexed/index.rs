//! Each nonzero term is a single K word. Zero words are inactive.
use super::{Blueprint, BlueprintVk, HashSuite, Layout, Result, SuccinctProof, check};
use crate::{
    Proof,
    blueprint::{Constraint as C, Inputs},
    prover::{Error, batch_guard, prepare},
};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{
    PcsError,
    prover::{PublicTable, open_batched},
};

/// Reusable prover state tied to exactly one immutable program.
pub struct BlueprintKey<'a, H: HashSuite> {
    program: &'a Blueprint,
    words: Vec<u64>,
    index: PublicTable<H>,
    vk: BlueprintVk<H>,
}
impl Blueprint {
    /// Build the public wiring oracle once. Never include secret inputs here.
    /// # Errors
    /// Rejects unsupported index sizes.
    pub fn preprocess<H: HashSuite>(&self) -> Result<BlueprintKey<'_, H>> {
        let words = encode(self)?;
        let n = words.len().ilog2() as usize;
        let domain = self.committed_n().max(n + 1);
        let index = PublicTable::new(embed(&words, domain))?;
        let vk = BlueprintVk::from_parts(
            self.verifying_key(),
            index.root(),
            self.batch_size(),
            self.extra.len() / 21,
            self.public_count,
            n,
        )?;
        Ok(BlueprintKey {
            program: self,
            words,
            index,
            vk,
        })
    }
}
impl<H: HashSuite> BlueprintKey<'_, H> {
    /// The verifier retains only this object.
    pub fn vk(&self) -> BlueprintVk<H> {
        self.vk
    }

    /// Prove with fresh masks and reuse only the public oracle.
    /// # Errors
    /// Rejects invalid inputs, entropy failures and failed proof guards.
    pub fn prove_succinct(
        &self,
        inputs: &Inputs,
        public: &[u64],
    ) -> core::result::Result<SuccinctProof<H>, Error> {
        let mut seed = [0; 32];
        getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
        self.prove_seeded(inputs, public, seed)
    }

    pub(crate) fn prove_seeded(
        &self,
        inputs: &Inputs,
        public: &[u64],
        seed: [u8; 32],
    ) -> core::result::Result<SuccinctProof<H>, Error> {
        let batch = self.program.batch(inputs, public).ok_or(Error::Witness)?;
        let (committed, mut writer) = prepare::<H>(
            &batch,
            seed,
            || {},
            32,
            super::super::circuit_triples(self.vk.log_batch),
            Some(self.vk.committed_n()),
        )
        .map_err(Error::Protocol)?;
        let root = committed.root();
        let (masked, index) = self
            .vk
            .reduce(public, root, &mut writer, Some(self.program), &self.words)
            .map_err(Error::Protocol)?;
        let config =
            starkryoshka_leanpcs::schedule::<H>(masked.point.len()).map_err(Error::Protocol)?;
        check(
            config.folds.first() == Some(&6) && config.fold_grind.first() == Some(&0),
            PcsError::WhirShape,
        )
        .map_err(Error::Protocol)?;
        let (opening, view) =
            open_batched(committed, &self.index, [&masked, &index]).map_err(Error::Protocol)?;
        check(
            batch_guard(&masked.point, &index.point, &view),
            PcsError::MaskRank,
        )
        .map_err(Error::Protocol)?;
        Ok(SuccinctProof {
            proof: Proof {
                root,
                stream: writer.stream,
                opening,
            },
        })
    }
}

fn embed(words: &[u64], n: usize) -> Vec<u64> {
    let mut out = vec![0; 1 << n];
    let width = 1 << (n - 7);
    let stride = if words.len() == out.len() / 2 { 2 } else { 4 };
    for (src, dest) in words
        .chunks(width)
        .zip(out.chunks_exact_mut(stride * width))
    {
        dest[..src.len()].copy_from_slice(src);
    }
    out
}

// LSB first: exponent (or output address), slot, lane, source bit,
// destination bit, projection selector. See Factors::new.
#[repr(u8)]
enum Kind {
    Word,
    Zero,
    Last,
    Shift,
    Public,
    Extract,
    Single,
    Byte,
    Literal,
    Output,
    Pair,
    Swapped,
}
use Kind::{
    Byte, Extract, Last, Literal, Output, Pair, Public, Shift, Single, Swapped, Word, Zero,
};

impl Layout {
    fn entry(
        self,
        k: usize,
        slot: usize,
        lane: usize,
        src: usize,
        dst: usize,
        kind: Kind,
    ) -> Result<u64> {
        if !(k < 1 << self.slot
            && slot < 1 << self.slot_bits()
            && lane < 128
            && src < 64
            && dst < 64)
        {
            return Err(PcsError::ArithmeticOverflow);
        }
        let i = kind as usize;
        let flags: u64 = if self.factored() {
            (1 << (i / 4)) | (1 << (3 + i % 4))
        } else {
            1 << i
        };
        Ok(k as u64
            | (slot as u64) << self.slot
            | (lane as u64) << self.lane
            | (src as u64) << self.src
            | (dst as u64) << self.dst
            | flags << self.kind)
    }
}

fn encode(bp: &Blueprint) -> Result<Vec<u64>> {
    let layout = Layout::new(bp.variables() - 6);
    let mut entries = Vec::new();
    let mut exponent = bp.width() * bp.batch_size();
    for c in &bp.constraints {
        let k = exponent;
        exponent += 1;
        let mut linear = |i: usize| {
            entries.push(layout.entry(k, i / 32, i % 32, 0, 0, Word)?);
            Ok(())
        };
        match *c {
            C::Copy(a, b) => {
                linear(a)?;
                linear(b)?;
            }
            C::Xor(ids) => ids.into_iter().try_for_each(linear)?,
            C::Delta(ids) => ids.into_iter().try_for_each(linear)?,
            C::ConstPin(i, bits) | C::Pack(i, _, bits) => {
                linear(i)?;
                // A literal byte occupies the source and two unused low
                // destination bits. Compress adjacent aligned byte moves.
                for (d, b) in bits.to_le_bytes().into_iter().map(usize::from).enumerate() {
                    if b != 0 {
                        entries.push(layout.entry(k, 0, 0, b & 63, 8 * d + (b >> 6), Literal)?);
                    }
                }
                if let C::Pack(_, parts, _) = c {
                    projections(layout, &mut entries, k, parts)?;
                }
            }
            C::Extract(i, j, s) => {
                linear(i)?;
                entries.push(layout.entry(k, j / 32, j % 32, s, 0, Extract)?);
            }
            C::PublicPin(i, j) => entries.push(layout.entry(j, i / 32, i % 32, 0, 0, Public)?),
            C::Broadcast(i) => {
                linear(i)?;
                entries.push(layout.entry(k, i / 32, i % 32, 0, 0, Zero)?);
            }
            C::Select(delta, a, out) => {
                linear(a)?;
                linear(out)?;
                let lane = delta % 32;
                entries.push(layout.entry(
                    k,
                    delta / 32,
                    64 + 2 * (lane / 4) + lane % 4 - 1,
                    0,
                    0,
                    Word,
                )?);
            }
            C::Mux(i) => {
                linear(i + 1)?;
                linear(i + 3)?;
                for lane in 0..2 {
                    entries.push(layout.entry(k, i / 32, 64 + (i % 32) / 2 + lane, 0, 0, Word)?);
                }
            }
            C::Add64(i) => {
                for j in i..i + 4 {
                    linear(j)?;
                }
                for lane in [4, 76, 77, 78] {
                    entries.push(layout.entry(k + 1, i / 32, lane, 0, 0, Word)?);
                }
                entries.push(layout.entry(k + 2, i / 32, 3, 0, 0, Word)?);
                entries.push(layout.entry(k + 2, i / 32, 4, 0, 0, Shift)?);
                entries.push(layout.entry(k + 3, i / 32, 4, 0, 0, Last)?);
                exponent += 3;
            }
        }
    }
    for (j, &i) in bp.extra.iter().enumerate() {
        entries.push(layout.entry(
            (j / 21) | ((4 + j % 21) << layout.slot_bits()),
            i / 32,
            i % 32,
            0,
            0,
            Output,
        )?);
    }
    check(
        exponent <= 1 << layout.slot && entries.len() <= 1 << 26,
        PcsError::CommittedSize,
    )?;
    entries.resize(entries.len().max(1 << 16).next_power_of_two(), 0);
    Ok(entries)
}

#[cfg(test)]
impl<H: HashSuite> BlueprintKey<'_, H> {
    pub(crate) fn replay(
        &self,
        public: &[u64],
        root: H::Root,
        io: &mut impl crate::reduction::Channel,
    ) -> Result<starkryoshka_leanpcs::PcsClaim<H>> {
        self.vk
            .reduce(public, root, io, Some(self.program), &self.words)
            .map(|pair| pair.0)
    }

    /// Nonzero index entries per encoded kind, in `Kind` order.
    pub(crate) fn kind_counts(&self) -> [usize; 12] {
        let layout = Layout::new(self.program.variables() - 6);
        let mut counts = [0; 12];
        for &word in self.words.iter().filter(|&&w| w != 0) {
            let flags = word >> layout.kind;
            let kind = if layout.factored() {
                4 * (flags & 7).trailing_zeros() + (flags >> 3).trailing_zeros()
            } else {
                flags.trailing_zeros()
            };
            counts[kind as usize] += 1;
        }
        counts
    }
}

fn projections(
    layout: Layout,
    entries: &mut Vec<u64>,
    k: usize,
    parts: &[[usize; 4]],
) -> Result<()> {
    let mut it = parts.iter().peekable();
    while let Some(&[j, src, dst, len]) = it.next() {
        if len == 8
            && dst % 16 == 0
            && src % 8 == 0
            && it.next_if_eq(&&[j, src ^ 8, dst + 8, 8]).is_some()
        {
            let kind = if src & 8 == 0 { Pair } else { Swapped };
            entries.push(layout.entry(k, j / 32, j % 32, src, dst, kind)?);
            continue;
        }
        let mut offset = 0;
        while offset < len {
            let (s, d) = (src + offset, dst + offset);
            let byte = (s | d).is_multiple_of(8) && len - offset >= 8;
            entries.push(layout.entry(
                k,
                j / 32,
                j % 32,
                s,
                d,
                if byte { Byte } else { Single },
            )?);
            offset += if byte { 8 } else { 1 };
        }
    }
    Ok(())
}

#[test]
fn entry_rejects_overlapping_fields() {
    for log in 12..=16 {
        let layout = Layout::new(log);
        assert!(
            layout
                .ranges()
                .iter()
                .all(|&(lo, hi)| (1..=8).contains(&(hi - lo)))
        );
        for [k, slot, lane, src, dst] in [
            [1 << layout.slot, 0, 0, 0, 0],
            [0, 1 << layout.slot_bits(), 0, 0, 0],
            [0, 0, 128, 0, 0],
            [0, 0, 0, 64, 0],
            [0, 0, 0, 0, 64],
        ] {
            assert_eq!(
                layout.entry(k, slot, lane, src, dst, Word),
                Err(PcsError::ArithmeticOverflow)
            );
        }
    }
    assert_eq!(
        Layout::new(16).entry((1 << 22) - 1, 65535, 127, 63, 63, Swapped),
        Ok(((1 << 57) - 1) | (1 << 59) | (1 << 63))
    );
}

#[test]
fn index_embedding_matches_selector_points() -> Result<()> {
    use starkryoshka_leanpcs::{E, K, multilinear_eval};
    // One small replica of each layout, including an extra row bit.
    for (n, log) in [(11, 7), (11, 9), (11, 10), (12, 11)] {
        let words: Vec<_> = (0..1 << log).map(|i| i + 1).collect();
        let table = embed(&words, n);
        for (i, &word) in table.iter().enumerate() {
            let quadrant = i >> (n - 7) & 3;
            if quadrant % 2 == 1 || (log < n - 1 && quadrant == 2) {
                assert_eq!(word, 0);
            }
        }
        let mut p: Vec<_> = (0..log as u64)
            .map(|i| E::new(i + 1, i + 3, i * i))
            .collect();
        let eval = |v: Vec<u64>, point: &[E]| {
            multilinear_eval(&v.into_iter().map(K).collect::<Vec<_>>(), point)
        };
        let expected = eval(words, &p)?;
        super::extend_point(&mut p, n);
        assert_eq!(p[n - 7], E::ZERO);
        assert_eq!(eval(table, &p)?, expected);
    }
    Ok(())
}
