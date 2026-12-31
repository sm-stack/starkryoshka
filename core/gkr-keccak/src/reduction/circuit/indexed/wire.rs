//! Versioned byte encodings of keys and proofs. Integers are little-endian
//! u64 words, roots use the canonical form of their suite and stream elements
//! the claim encoding. Each value has exactly one encoding.
use super::{BlueprintVk, Duplex, HashSuite, Proof, Result, SuccinctProof, check};
use alloc::vec::Vec;
use starkryoshka_leanpcs::{PcsError, element_bytes, element_of_bytes};

const VK: [u8; 8] = *b"sk/bpvk1";
const PROOF: [u8; 8] = *b"sk/bppf1";
const ELEMENT: usize = 24;

fn put(out: &mut Vec<u8>, value: usize) {
    out.extend((value as u64).to_le_bytes());
}

struct Input<'a>(&'a [u8]);
impl<'a> Input<'a> {
    /// Check the type, version and rate before any other field.
    fn open<H: HashSuite>(bytes: &'a [u8], tag: [u8; 8]) -> Result<Self> {
        let mut input = Self(bytes);
        check(input.array()? == tag, PcsError::EncodingVersion)?;
        check(input.size()? == H::LOG_INV_RATE, PcsError::PcsInverseRate)?;
        Ok(input)
    }
    fn take(&mut self, len: usize) -> Result<&'a [u8]> {
        let (head, tail) = self
            .0
            .split_at_checked(len)
            .ok_or(PcsError::LengthMismatch)?;
        self.0 = tail;
        Ok(head)
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (&head, tail) = self.0.split_first_chunk().ok_or(PcsError::LengthMismatch)?;
        self.0 = tail;
        Ok(head)
    }
    fn size(&mut self) -> Result<usize> {
        usize::try_from(u64::from_le_bytes(self.array()?)).map_err(|_| PcsError::ArithmeticOverflow)
    }
    fn root<H: HashSuite>(&mut self) -> Result<H::Root> {
        H::Sponge::decode(self.take(H::Sponge::ROOT_BYTES)?).ok_or(PcsError::DigestEncoding)
    }
    fn close(self) -> Result<()> {
        check(self.0.is_empty(), PcsError::LengthMismatch)
    }
}

impl<H: HashSuite> BlueprintVk<H> {
    /// Encode as tag, rate, program digest, [`Self::commitment`], index root,
    /// log batch size, output count, public count and index dimension.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = VK.to_vec();
        put(&mut out, H::LOG_INV_RATE);
        out.extend(self.program);
        out.extend(self.key);
        out.extend(H::Sponge::encode(self.root).as_ref());
        for value in [self.log_batch, self.extra, self.public, self.index_n] {
            put(&mut out, value);
        }
        out
    }

    /// Decode [`Self::to_bytes`] and derive the commitment again from the other
    /// fields. The bytes alone establish no trust: compare
    /// [`Self::commitment`] with an independently pinned one.
    /// # Errors
    /// Rejects other versions or rates, noncanonical roots, unsupported
    /// shapes, a commitment to different fields and any other length.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let mut input = Input::open::<H>(bytes, VK)?;
        let program = input.array()?;
        let key: [u8; 40] = input.array()?;
        let root = input.root::<H>()?;
        let log_batch = input.size()?;
        let [extra, public, index_n] = [input.size()?, input.size()?, input.size()?];
        input.close()?;
        check(
            (6..=crate::MAX_LOG_BATCH).contains(&log_batch),
            PcsError::InvalidCircuitShape,
        )?;
        let vk = Self::from_parts(program, root, 1 << log_batch, extra, public, index_n)?;
        check(vk.key == key, PcsError::StatementMismatch)?;
        Ok(vk)
    }
}

impl<H: HashSuite> SuccinctProof<H> {
    /// Encode as tag, rate, commitment root, then the reduction messages and
    /// the opening, each after its length in bytes.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let Proof {
            root,
            stream,
            opening,
        } = &self.proof;
        let mut out = PROOF.to_vec();
        put(&mut out, H::LOG_INV_RATE);
        out.extend(H::Sponge::encode(*root).as_ref());
        put(&mut out, ELEMENT * stream.len());
        out.extend(stream.iter().flat_map(|&x| element_bytes(x)));
        put(&mut out, opening.len());
        out.extend(opening);
        out
    }

    /// Decode [`Self::to_bytes`]. Only [`BlueprintVk::verify_succinct`] checks
    /// the proof itself.
    /// # Errors
    /// Rejects other versions or rates, noncanonical roots and any other length.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let mut input = Input::open::<H>(bytes, PROOF)?;
        let root = input.root::<H>()?;
        let len = input.size()?;
        let (stream, rest) = input.take(len)?.as_chunks::<ELEMENT>();
        check(rest.is_empty(), PcsError::LengthMismatch)?;
        let len = input.size()?;
        let opening = input.take(len)?;
        input.close()?;
        Ok(Self {
            proof: Proof {
                root,
                stream: stream.iter().map(element_of_bytes).collect(),
                opening: opening.to_vec(),
            },
        })
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use starkryoshka_leanpcs::{E, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320};

    const ROOT: usize = 8 + 8 + 40 + 40;

    fn vk<H: HashSuite>(shape: [usize; 4]) -> Result<BlueprintVk<H>> {
        let [batch, extra, public, index_n] = shape;
        let root = H::Sponge::leaf(&[]);
        BlueprintVk::from_parts([7; 40], root, batch, extra, public, index_n)
    }
    fn proof<H: HashSuite>() -> SuccinctProof<H> {
        SuccinctProof {
            proof: Proof {
                root: H::Sponge::leaf(&[]),
                stream: [E::new(1, 2, 3), E::new(u64::MAX, 0, 1 << 63)].to_vec(),
                opening: [1, 2, 3, 4, 5].to_vec(),
            },
        }
    }
    fn err<T>(result: Result<T>) -> Option<PcsError> {
        result.err()
    }

    fn framing<H: HashSuite, T>(bytes: &[u8], decode: fn(&[u8]) -> Result<T>) {
        for len in 0..bytes.len() {
            assert_eq!(err(decode(&bytes[..len])), Some(PcsError::LengthMismatch));
        }
        let mut bad = bytes.to_vec();
        bad.push(0);
        assert_eq!(err(decode(&bad)), Some(PcsError::LengthMismatch));
        bad.pop();
        bad[7] ^= 1;
        assert_eq!(err(decode(&bad)), Some(PcsError::EncodingVersion));
        bad[7] ^= 1;
        for rate in 0..8 {
            bad[8] = rate;
            assert_eq!(decode(&bad).is_ok(), usize::from(rate) == H::LOG_INV_RATE);
        }
    }

    fn round_trip<H: HashSuite>() -> Result<()> {
        for shape in [
            [1 << 6, 0, 0, 16],
            [1 << 12, 5, 300, 20],
            [1 << 16, 1 << 16, 32 << 16, 26],
        ] {
            let vk = vk::<H>(shape)?;
            let bytes = vk.to_bytes();
            assert_eq!(bytes.len(), ROOT + H::Sponge::ROOT_BYTES + 32);
            let decoded = BlueprintVk::<H>::from_bytes(&bytes)?;
            assert_eq!(decoded.to_bytes(), bytes);
            assert_eq!(decoded.commitment(), vk.commitment());
            assert_eq!(decoded.header(), vk.header());
            framing::<H, _>(&bytes, BlueprintVk::<H>::from_bytes);
        }
        let mut proof = proof::<H>();
        let bytes = proof.to_bytes();
        let decoded = SuccinctProof::<H>::from_bytes(&bytes)?.proof;
        assert_eq!(decoded.root, proof.proof.root);
        assert_eq!(decoded.stream, proof.proof.stream);
        assert_eq!(decoded.opening, proof.proof.opening);
        framing::<H, _>(&bytes, SuccinctProof::<H>::from_bytes);
        proof.proof.stream.clear();
        proof.proof.opening.clear();
        let bytes = proof.to_bytes();
        assert_eq!(SuccinctProof::<H>::from_bytes(&bytes)?.to_bytes(), bytes);
        Ok(())
    }

    #[test]
    fn encodings_are_exact_in_every_suite() -> Result<()> {
        round_trip::<Poseidon2Goldilocks>()?;
        round_trip::<Poseidon2Rate4>()?;
        round_trip::<Shake256_320>()
    }

    #[test]
    fn decoded_keys_keep_every_shape_bound() -> Result<()> {
        type Vk = BlueprintVk<Poseidon2Goldilocks>;
        let bytes = vk::<Poseidon2Goldilocks>([1 << 6, 0, 0, 16])?.to_bytes();
        let shape = bytes.len() - 32;
        // Log batch size, outputs, public words and index dimension.
        for (field, value) in [
            (0, 5),
            (0, 17),
            (0, 64),
            (0, u64::from(u32::MAX)),
            (1, 65),
            (2, 32 * 64 + 1),
            (3, 15),
            (3, 27),
            (3, u64::from(u32::MAX)),
        ] {
            let mut bad = bytes.clone();
            let at = shape + 8 * field;
            bad[at..at + 8].copy_from_slice(&value.to_le_bytes());
            assert_eq!(
                err(Vk::from_bytes(&bad)),
                Some(PcsError::InvalidCircuitShape),
                "field {field} = {value}"
            );
        }
        // An admissible shape, program or root still has to match the key.
        for at in [16, 56, ROOT, shape + 8, shape + 16, shape + 24] {
            let mut bad = bytes.clone();
            bad[at] ^= 1;
            assert_eq!(
                err(Vk::from_bytes(&bad)),
                Some(PcsError::StatementMismatch),
                "byte {at}"
            );
        }
        let mut bad = bytes;
        bad[ROOT..ROOT + 32].fill(0xff);
        assert_eq!(err(Vk::from_bytes(&bad)), Some(PcsError::DigestEncoding));
        Ok(())
    }

    #[test]
    fn proof_lengths_are_checked_before_use() {
        type Decoded = SuccinctProof<Poseidon2Goldilocks>;
        let bytes = proof::<Poseidon2Goldilocks>().to_bytes();
        let stream = 16 + 32;
        let opening = stream + 8 + 48;
        for (at, value) in [
            (stream, 47),
            (stream, 24),
            (stream, 72),
            (stream, u64::from(u32::MAX)),
            (opening, 4),
            (opening, 6),
            (opening, u64::from(u32::MAX)),
        ] {
            let mut bad = bytes.clone();
            bad[at..at + 8].copy_from_slice(&value.to_le_bytes());
            assert_eq!(
                err(Decoded::from_bytes(&bad)),
                Some(PcsError::LengthMismatch),
                "length {value} at {at}"
            );
        }
        // The error depends on the width of usize.
        let mut bad = bytes.clone();
        bad[stream..stream + 8].fill(0xff);
        assert!(Decoded::from_bytes(&bad).is_err());
        let mut bad = bytes;
        bad[16..48].fill(0xff);
        assert_eq!(
            err(Decoded::from_bytes(&bad)),
            Some(PcsError::DigestEncoding)
        );
    }
}
