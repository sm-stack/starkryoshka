//! Each nonzero term is a single K word. Zero words are inactive.
use super::{Blueprint, BlueprintVk, HashSuite, Result, SuccinctProof, check};
use crate::{
    blueprint::{Constraint as C, Inputs},
    prover::{Error, construct},
};
use alloc::vec::Vec;
use starkryoshka_leanpcs::{PcsError, prover::PublicTable};

/// Reusable prover state tied to exactly one immutable program.
pub struct BlueprintKey<'a, H: HashSuite> {
    program: &'a Blueprint,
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
        let index = PublicTable::new(words)?;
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
        let batch = self.program.batch(inputs, public).ok_or(Error::Witness)?;
        let mut seed = [0; 32];
        getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
        let mut index = None;
        let proof = construct::<H>(
            &batch,
            seed,
            || {},
            32,
            super::super::circuit_triples(),
            |root, io| {
                let (masked, claim) =
                    self.vk
                        .reduce(public, root, io, Some(self.program), self.index.words())?;
                index = Some(claim);
                Ok(masked)
            },
        )
        .map_err(Error::Protocol)?;
        let index_opening = self
            .index
            .open(&index.ok_or(Error::Protocol(PcsError::UncommittedColumn))?)
            .map_err(Error::Protocol)?;
        Ok(SuccinctProof {
            proof,
            index_opening,
        })
    }
}

// LSB first: exponent (or output address), slot, lane, source bit,
// destination bit, one-hot projection selector. See Factors::new.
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

fn entry(k: usize, slot: usize, lane: usize, src: usize, dst: usize, kind: Kind) -> Result<u64> {
    if !(k < 1 << 20 && slot < 4096 && lane < 128 && src < 64 && dst < 64) {
        return Err(PcsError::ArithmeticOverflow);
    }
    Ok((k | slot << 20 | lane << 32 | src << 39 | dst << 45) as u64 | 1 << (51 + kind as u8))
}

fn encode(bp: &Blueprint) -> Result<Vec<u64>> {
    let mut entries = Vec::new();
    let mut exponent = bp.width() * bp.batch_size();
    for c in &bp.constraints {
        let k = exponent;
        exponent += 1;
        let mut linear = |i: usize| {
            entries.push(entry(k, i / 32, i % 32, 0, 0, Word)?);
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
                        entries.push(entry(k, 0, 0, b & 63, 8 * d + (b >> 6), Literal)?);
                    }
                }
                if let C::Pack(_, parts, _) = c {
                    projections(&mut entries, k, parts)?;
                }
            }
            C::Extract(i, j, s) => {
                linear(i)?;
                entries.push(entry(k, j / 32, j % 32, s, 0, Extract)?);
            }
            C::PublicPin(i, j) => entries.push(entry(j, i / 32, i % 32, 0, 0, Public)?),
            C::Broadcast(i) => {
                linear(i)?;
                entries.push(entry(k, i / 32, i % 32, 0, 0, Zero)?);
            }
            C::Select(delta, a, out) => {
                linear(a)?;
                linear(out)?;
                let lane = delta % 32;
                entries.push(entry(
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
                    entries.push(entry(k, i / 32, 64 + (i % 32) / 2 + lane, 0, 0, Word)?);
                }
            }
            C::Add64(i) => {
                for j in i..i + 4 {
                    linear(j)?;
                }
                for lane in [4, 76, 77, 78] {
                    entries.push(entry(k + 1, i / 32, lane, 0, 0, Word)?);
                }
                entries.push(entry(k + 2, i / 32, 3, 0, 0, Word)?);
                entries.push(entry(k + 2, i / 32, 4, 0, 0, Shift)?);
                entries.push(entry(k + 3, i / 32, 4, 0, 0, Last)?);
                exponent += 3;
            }
        }
    }
    for (j, &i) in bp.extra.iter().enumerate() {
        entries.push(entry(
            (j / 21) | ((4 + j % 21) << 12),
            i / 32,
            i % 32,
            0,
            0,
            Output,
        )?);
    }
    check(
        exponent <= 1 << 20 && entries.len() <= 1 << 26,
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
            .reduce(public, root, io, Some(self.program), self.index.words())
            .map(|pair| pair.0)
    }
}

fn projections(entries: &mut Vec<u64>, k: usize, parts: &[[usize; 4]]) -> Result<()> {
    let mut it = parts.iter().peekable();
    while let Some(&[j, src, dst, len]) = it.next() {
        if len == 8
            && dst % 16 == 0
            && src % 8 == 0
            && it.next_if_eq(&&[j, src ^ 8, dst + 8, 8]).is_some()
        {
            let kind = if src & 8 == 0 { Pair } else { Swapped };
            entries.push(entry(k, j / 32, j % 32, src, dst, kind)?);
            continue;
        }
        let mut offset = 0;
        while offset < len {
            let (s, d) = (src + offset, dst + offset);
            let byte = (s | d).is_multiple_of(8) && len - offset >= 8;
            entries.push(entry(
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
    for [k, slot, lane, src, dst] in [
        [1 << 20, 0, 0, 0, 0],
        [0, 4096, 0, 0, 0],
        [0, 0, 128, 0, 0],
        [0, 0, 0, 64, 0],
        [0, 0, 0, 0, 64],
    ] {
        assert_eq!(
            entry(k, slot, lane, src, dst, Word),
            Err(PcsError::ArithmeticOverflow)
        );
    }
}
