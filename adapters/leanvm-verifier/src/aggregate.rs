//! The statement of an aggregate and its verification: upstream's `claims` and `aggregation` crates, the parts a
//! verifier runs.

use crate::bytecode::Bytecode;
use crate::field::E;
use crate::hash::{Digest, keccak_hash};
use crate::{BytecodeClaim, VerifierError, da, require, verify_execution};
use alloc::vec::Vec;

/// Bytes of a hash value: a key's root or its public parameter.
const HASH: usize = 20;
/// Bytes of a key: the public parameter, then the root.
pub const KEY_BYTES: usize = 2 * HASH;
/// Bytes of a message.
pub const MESSAGE_BYTES: usize = 40;

/// A key and the message it signed. The order of claims is that of these bytes.
pub type SignatureClaim = [u8; KEY_BYTES + MESSAGE_BYTES];

/// What an aggregate proves: a valid signature for every claim of two strictly sorted lists, and, if there is a root,
/// that it commits to a well-formed matrix of blobs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AggregateClaims {
    /// leanXMSS claims.
    pub lean_xmss: Vec<SignatureClaim>,
    /// leanSPHINCS claims.
    pub lean_sphincs: Vec<SignatureClaim>,
    /// Root of the blob matrix.
    pub da_commitment: Option<[u8; 32]>,
}

fn list(bytes: &mut &[u8]) -> Option<Vec<SignatureClaim>> {
    let (count, rest) = bytes.split_first_chunk::<8>()?;
    let count = usize::try_from(u64::from_le_bytes(*count)).ok()?;
    let (claims, rest) = rest.split_at_checked(count.checked_mul(KEY_BYTES + MESSAGE_BYTES)?)?;
    *bytes = rest;
    Some(claims.as_chunks().0.to_vec())
}

impl AggregateClaims {
    /// Decode upstream's encoding, `None` if the bytes are not exactly one.
    #[must_use]
    pub fn from_bytes(mut bytes: &[u8]) -> Option<Self> {
        let lean_xmss = list(&mut bytes)?;
        let lean_sphincs = list(&mut bytes)?;
        let da_commitment = match bytes {
            [0] => None,
            [1, root @ ..] => Some(root.try_into().ok()?),
            _ => return None,
        };
        Some(Self {
            lean_xmss,
            lean_sphincs,
            da_commitment,
        })
    }

    fn is_sorted(&self) -> bool {
        [&self.lean_xmss, &self.lean_sphincs]
            .iter()
            .all(|list| list.windows(2).all(|pair| pair[0] < pair[1]))
    }
}

/// The hash of a list: the root, the public parameter and the message of each claim.
fn list_digest(claims: &[SignatureClaim]) -> Digest {
    let mut bytes = Vec::with_capacity(size_of_val(claims));
    for claim in claims {
        bytes.extend(&claim[HASH..KEY_BYTES]);
        bytes.extend(&claim[..HASH]);
        bytes.extend(&claim[KEY_BYTES..]);
    }
    keccak_hash(&bytes)
}

#[cfg(feature = "witness")]
pub(crate) struct Deferred(());

/// The public input of the guest: the hash of its own IV, the claims and the bytecode claim it defers.
#[must_use]
pub fn statement_digest(iv: &[u8; 32], claims: &AggregateClaims, deferred: &BytecodeClaim) -> [u8; 32] {
    let mut bytes = iv.to_vec();
    bytes.extend(list_digest(&claims.lean_xmss).0);
    bytes.extend(list_digest(&claims.lean_sphincs).0);
    bytes.extend(da::digest(claims.da_commitment));
    for word in deferred.point.iter().chain([&deferred.value]) {
        #[cfg(feature = "witness")]
        bytes.extend(crate::witness::deferred_bytes(*word, Deferred(())));
        #[cfg(not(feature = "witness"))]
        bytes.extend(word.to_bytes());
    }
    bytes.resize(bytes.len().next_multiple_of(16), 0);
    keccak_hash(&bytes).0
}

/// An aggregate proof: the claim on the bytecode that the guest defers and the proof of its execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateProof<'a> {
    /// The deferred claim.
    pub deferred: BytecodeClaim,
    /// The execution proof.
    pub execution: &'a [u8],
}

impl<'a> AggregateProof<'a> {
    /// Split upstream's encoding, for a guest whose stacked bytecode has `variables` variables. `None` if it is
    /// shorter than the deferred claim.
    #[must_use]
    pub fn from_bytes(bytes: &'a [u8], variables: usize) -> Option<Self> {
        let (words, execution) = bytes.split_at_checked(variables.checked_add(1)?.checked_mul(24)?)?;
        let word = |limbs: &[[u8; 8]; 3]| {
            let [c0, c1, c2] = limbs.map(u64::from_le_bytes);
            E::new(c0, c1, c2)
        };
        let (value, point) = words.as_chunks::<8>().0.as_chunks::<3>().0.split_last()?;
        Some(Self {
            deferred: BytecodeClaim {
                point: point.iter().map(word).collect(),
                value: word(value),
            },
            execution,
        })
    }

    /// Verify the execution and return the two claims on the guest's bytecode that remain: the one the execution
    /// raises and the one the guest defers. The proof is valid only if both hold.
    ///
    /// # Errors
    /// Rejects unsorted lists and an invalid execution proof.
    pub fn reduce(&self, iv: &[u8; 32], claims: &AggregateClaims) -> Result<[BytecodeClaim; 2], VerifierError> {
        require(claims.is_sorted(), VerifierError::UnsortedClaims)?;
        let input = statement_digest(iv, claims, &self.deferred);
        let raised = crate::reduce_execution(iv, self.deferred.point.len(), &input, self.execution)?;
        Ok([raised, self.deferred.clone()])
    }
}

/// Verify an aggregate `proof` of `claims` by the program `guest`.
///
/// # Errors
/// Rejects unsorted lists, an invalid execution proof and a false deferred claim.
pub fn verify_aggregate(guest: &Bytecode, claims: &AggregateClaims, proof: &[u8]) -> Result<(), VerifierError> {
    let proof = AggregateProof::from_bytes(proof, guest.variables()).ok_or(VerifierError::ProofExhausted)?;
    require(claims.is_sorted(), VerifierError::UnsortedClaims)?;
    let input = statement_digest(&guest.fiat_shamir_iv(), claims, &proof.deferred);
    verify_execution(guest, &input, proof.execution)?;
    // Last, so that only a valid proof buys this pass over the bytecode, at a point the sender chose.
    guest.check(&proof.deferred)
}
