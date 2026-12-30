//! Host-side encoding for the synthetic examples.
pub fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks(8)
        .map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(word)
        })
        .collect()
}

pub fn keccak(input: &[u64]) -> [u64; 4] {
    let bytes: Vec<_> = input.iter().flat_map(|word| word.to_le_bytes()).collect();
    let block = starkryoshka_leanpcs::sponge_block(&bytes, 1);
    std::array::from_fn(|i| u64::from_le_bytes(block.as_chunks().0[i]))
}
