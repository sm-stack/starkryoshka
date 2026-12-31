//! Shared by path with the wrap test in `prover/prover-cuda`.
extern crate std;

type SdkExample = (
    starkryoshka_sdk::Blueprint,
    starkryoshka_sdk::Inputs,
    std::vec::Vec<u64>,
);

/// The deterministic SDK circuit and public words behind `sdk_blueprint`.
/// Append a checked sum to a depth-two tree with one occupied leaf.
pub fn sdk_example() -> Result<SdkExample, &'static str> {
    use starkryoshka_sdk::{CircuitBuilder, Inputs, KeccakMode::Keccak256};
    use std::vec::Vec;

    let mut c = CircuitBuilder::new();
    let a = c.private_word96();
    let b = c.private_word96();
    let sum = c.checked_add96(a, b);
    let limit = c.public_word96();
    c.assert_le96(sum, limit);
    let leaf = c.keccak256(&sum.words());
    let mut frontier = [c.private_digest(), c.const_digest([0; 32])];
    let count = c.public_word64();
    let old = c.merkle_frontier_root_bound(Keccak256, &frontier, count);
    let before = c.public_digest();
    c.assert_eq_digest(old, before);
    let next = c.merkle_frontier_append(Keccak256, &mut frontier, count, leaf);
    let new = c.merkle_frontier_root_bound(Keccak256, &frontier, next);
    let after = c.public_digest();
    c.assert_eq_digest(new, after);
    let bp = c.compile().map_err(|_| "compile")?;

    let hash = |words: &[u64]| {
        let input: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let block = starkryoshka_leanpcs::sponge_block(&input, 1);
        core::array::from_fn::<_, 4, _>(|i| u64::from_le_bytes(block.as_chunks().0[i]))
    };
    let left = [7; 4];
    let empty = hash(&[0; 8]);
    let bound = |right, count| {
        let parent = hash(&[left, right].concat());
        let root = hash(&[parent, empty].concat());
        hash(&[
            u64::from_le_bytes(*b"front/v1"),
            root[0],
            root[1],
            root[2],
            root[3],
            count,
        ])
    };
    let inputs = Inputs {
        words: [[u64::MAX, 0, 3, 0], left].concat(),
        bits: std::vec![],
    };
    let mut public = std::vec![10, 1, 1];
    public.extend(bound([0; 4], 1));
    public.extend(bound(hash(&[2, 1]), 2));
    Ok((bp, inputs, public))
}
