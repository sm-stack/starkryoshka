// Adapted from leanEthereum/leanPCS 67e63be3. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, crates/flock/src/membership.rs (`Statement`, `Secret`),
// with the SHAKE256 statement (new here: `x`'s one hash to 80 bytes, the leaf and `y`). MIT OR Apache-2.0.
//! The statement: `x`'s hash [`xh`] `= SHAKE256(tag32("membership-x") | x)`, its first 80 bytes, one Keccak-f: the
//! leaf is its first 40 bytes (`h40("membership-x", x)`), the tag `y` its last 40; a Merkle path of depth at most [`DEPTH`]
//! from the leaf up to `root`, each node `h40("membership-node", left | right)`; the proof frame's message is
//! `msg = h40("membership-msg", y | root)`, the one public value. `h40(tag, m)` is the EIP draft's SHAKE256-320 of
//! `tag32 | m` (40 bytes; `evm_link::wire::h40`), one Keccak-f each (64 and 112 bytes). A consumer holds `root` and `y`
//! and recomputes `msg` (upstream `docs/frame.md`). The tags keep these hashes apart from each other and from the frame's
//! `h40`s; the transcripts' chain is another sponge (its domain byte, `evm_link::chain`).

pub use starkryoshka_leanpcs::{h40, tag32};
pub const TAG_BYTES: usize = 32;
use crate::K;

pub const DEPTH: usize = 32;

/// The bytes of a hash: `y`, a node, the root, a sibling, the message.
pub const HASH_BYTES: usize = 40;

/// The bytes of [`xh`]: the leaf, then `y`.
pub const XH_BYTES: usize = 2 * HASH_BYTES;

/// A hash: SHAKE256-320's 40 bytes.
pub type Hash = [u8; HASH_BYTES];

/// The tags of `x`'s hash, of a node and of the message: they keep the three uses apart, and apart from leanPCS's
/// trees (untagged) and the frame's `h40`s (`leanPCS-claim`, `leanPCS-statement`).
pub const X_TAG: &[u8] = b"membership-x";
pub const NODE_TAG: &[u8] = b"membership-node";
pub const MSG_TAG: &[u8] = b"membership-msg";

/// A node: `h40("membership-node", left | right)`.
pub fn pair(left: &Hash, right: &Hash) -> Hash {
    h40(NODE_TAG, &[*left, *right].concat())
}

/// `x`'s hash: `SHAKE256(tag32("membership-x") | x)`, its first 80 bytes (one Keccak-f: 64 bytes in a block of 136).
pub fn xh(x: &[u8; 32]) -> [u8; XH_BYTES] {
    let mut out = [0; XH_BYTES];
    out.copy_from_slice(&starkryoshka_leanpcs::sponge_block(&[tag32(X_TAG), *x].concat(), 0x1f)[..80]);
    out
}

/// A leaf: [`xh`]'s first 40 bytes, `h40("membership-x", x)`.
pub fn leaf(x: &[u8; 32]) -> Hash {
    xh(x).as_chunks().0[0]
}

/// The tag `y`: [`xh`]'s last 40 bytes.
pub fn tag_of(x: &[u8; 32]) -> Hash {
    xh(x).as_chunks().0[1]
}

/// The frame's message `h40("membership-msg", y | root)`.
pub fn msg_of(y: &Hash, root: &Hash) -> Hash {
    h40(MSG_TAG, &[*y, *root].concat())
}

const _: () = assert!(
    TAG_BYTES + 2 * HASH_BYTES < 136,
    "a node and the message are one Keccak-f"
);

/// The PIOP contract's address in the tests, examples and Lean data: any 20 nonzero bytes, as a deployed address has
/// about.
pub const TEST_PIOP: [u8; 20] = [0x5c; 20];

/// The bytes of a proof frame's key: the PIOP contract's 20-byte address, then its `piop_key`, 12 zero bytes (none: the
/// EIP draft's `k = 32`). The one constant to change for another key length.
pub const KEY_BYTES: usize = 32;

/// Where the resolved claim's message starts: after `k`, `m` and the key.
pub const MSG_AT: usize = 2 + KEY_BYTES;

/// The bytes of a membership proof frame's resolved claim ([`Statement::resolved_claim`]).
pub const RESOLVED_CLAIM_BYTES: usize = MSG_AT + MSG_BYTES;

/// The bytes of the frame's message ([`msg_of`]).
pub const MSG_BYTES: usize = HASH_BYTES;

/// Whether `key` is a PIOP contract's address with an empty `piop_key` (its bytes after the address all zero): the
/// only key the membership contract and verifier accept.
pub(crate) fn key_is_empty(key: &[u8; KEY_BYTES]) -> bool {
    key[20..].iter().all(|&b| b == 0)
}

/// The key of the PIOP contract at `address`: the address, then zeros (an empty `piop_key`).
pub fn key_of(address: [u8; 20]) -> [u8; KEY_BYTES] {
    let mut key = [0; KEY_BYTES];
    key[..20].copy_from_slice(&address);
    key
}

/// The public values: the frame's message ([`msg_of`] of `y` and the Merkle root), and the PIOP contract the proof
/// is for (the key of its leanPCS proof frame, upstream `docs/frame.md`), whose transcript absorbs the frame's resolved claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub msg: Hash,
    /// The proof frame's key: the PIOP contract's address, then its `piop_key` (12 zero bytes: none; [`key_of`]).
    pub piop: [u8; KEY_BYTES],
}

impl Statement {
    /// Starkryoshka binds the first 256 bits. All five words remain pinned.
    pub fn pvh(&self) -> [u8; 32] {
        std::array::from_fn(|i| self.msg[i])
    }

    /// The statement of `y` and `root` for the PIOP contract whose key is `piop`.
    pub fn of(y: &Hash, root: &Hash, piop: [u8; KEY_BYTES]) -> Self {
        Self {
            msg: msg_of(y, root),
            piop,
        }
    }

    /// The proof frame's resolved claim (the EIP draft's `k || m || key || msg`): `32 || 40 || piop || msg`.
    pub fn resolved_claim(&self) -> [u8; RESOLVED_CLAIM_BYTES] {
        let mut claim = [0; RESOLVED_CLAIM_BYTES];
        claim[..2].copy_from_slice(&[32, 40]);
        claim[2..MSG_AT].copy_from_slice(&self.piop);
        claim[MSG_AT..].copy_from_slice(&self.msg);
        claim
    }

    /// The message as its [`MSG_WORDS`] [`words`]: the `K`-words the circuit packs its public bits into and the
    /// verifier pins (`quotient::v5z`).
    pub fn words(&self) -> [K; MSG_WORDS] {
        words(&self.msg)
    }
}

/// What the prover knows. Bit `i` of `directions` says the sibling is on the left at level `i`.
#[derive(Clone, Debug)]
pub struct Secret {
    pub x: [u8; 32],
    pub siblings: Vec<Hash>,
    pub directions: u32,
}

impl Secret {
    /// The tag `y` of the leaf.
    pub fn y(&self) -> Hash {
        tag_of(&self.x)
    }

    /// The root the path reaches.
    pub fn root(&self) -> Hash {
        self.siblings
            .iter()
            .enumerate()
            .fold(leaf(&self.x), |node, (i, sibling)| {
                if (self.directions.checked_shr(u32::try_from(i).unwrap_or(32)).unwrap_or(0)) & 1 == 1 {
                    pair(sibling, &node)
                } else {
                    pair(&node, sibling)
                }
            })
    }

    /// The statement this secret proves, by hashing natively, for no PIOP contract in particular (its `piop` zero:
    /// [`Self::statement_for`] names one).
    pub fn statement(&self) -> Statement {
        self.statement_for(key_of([0; 20]))
    }

    /// The statement this secret proves, for the PIOP contract whose key is `piop` ([`key_of`] its address).
    pub fn statement_for(&self, piop: [u8; KEY_BYTES]) -> Statement {
        Statement::of(&self.y(), &self.root(), piop)
    }
}

/// The `K`-words of the message.
pub const MSG_WORDS: usize = MSG_BYTES / 8;

/// `8 N` bytes as `N` `K`-words, eight bytes each read as a big-endian number: bit `j` of word `k` is bit `j % 8` of
/// byte `8 k + 7 - j / 8`.
pub fn words<const B: usize, const N: usize>(bytes: &[u8; B]) -> [K; N] {
    const { assert!(B == 8 * N) };
    std::array::from_fn(|k| K(u64::from_be_bytes(bytes.as_chunks().0[k])))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[allow(clippy::format_collect)]
    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// A known answer, computed independently (Python's `hashlib.shake_256`): `x = 00 01 .. 1f`, sibling `i` the byte
    /// `i + 1` forty times, directions `0x5A3C96F0`. It pins the tags, `xh`'s two halves, the left/right order and the
    /// message's bytes.
    #[test]
    fn statement_known_answer() {
        let secret = Secret {
            x: std::array::from_fn(|i| i.to_le_bytes()[0]),
            siblings: (1..=32).map(|i| [i; HASH_BYTES]).collect(),
            directions: 0x5A3C_96F0,
        };
        assert_eq!(
            hex(&leaf(&secret.x)),
            "b53310988047fc600ebf3dba44c6d235f2ed07546790af1911238856df83c8ffc524dd4965d3fa0c"
        );
        assert_eq!(leaf(&secret.x), h40(X_TAG, &secret.x));
        assert_eq!(
            hex(&secret.root()),
            "193c573aec4b4b87303bbeec2fe24448314d518ede1061c3171a38c14560244b138ad56b85f649a3"
        );
        assert_eq!(
            hex(&secret.y()),
            "0980a7f1bddf8084e79ee8c2b7f67fb4c2b1bbd3f73c61fec0c70cb0d40bc405fea7f9f7962dbacd"
        );
        let statement = secret.statement_for(key_of(TEST_PIOP));
        assert_eq!(
            hex(&statement.msg),
            "7e00be28e77cb66911028d98259911a7a87e0a0057536ef6e17877063940a851179e2012a91230ba"
        );
        assert_eq!(statement.resolved_claim()[..2], [32, 40]);
        assert_eq!(statement.resolved_claim()[MSG_AT..], statement.msg);
    }
}
