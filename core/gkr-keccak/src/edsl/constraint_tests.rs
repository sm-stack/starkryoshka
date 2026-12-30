//! Change registers after native evaluation, then rebuild the full trace.
//! Every copy of a changed wire agrees, including the public pins.
use super::{CircuitBuilder, KeccakMode, Word64};
use crate::{blueprint::Inputs, prover::build_blueprint};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::Poseidon2Rate4;

type Test = Result<(), &'static str>;
const MODE: KeccakMode = KeccakMode::Keccak256;

fn reject(c: CircuitBuilder, w: &Inputs, changes: &[(Word64, u64)]) -> Test {
    let bp = c.compile().map_err(|_| "compile")?;
    let honest = bp.batch(w, &[]).ok_or("witness")?;
    let prove = |batch| build_blueprint::<Poseidon2Rate4>(&bp, &[], batch, [7; 32]);
    let proof = prove(&honest).map_err(|_| "prove")?;
    bp.verify(&[], &proof).map_err(|_| "verify")?;
    let edits: Vec<_> = changes.iter().map(|&(wire, x)| (wire.1, x)).collect();
    let forged = bp.altered_batch(w, &[], &edits).ok_or("trace")?;
    if let Ok(proof) = prove(&forged) {
        assert!(bp.verify(&[], &proof).is_err());
    }
    Ok(())
}

#[test]
fn pack_and_extract() -> Test {
    let w = Inputs {
        words: vec![1 << 63],
        bits: vec![],
    };
    let mut c = CircuitBuilder::new();
    let x = c.private_word64();
    let packed = c.pack(&[(x, 60, 4, 4)], 3);
    reject(c, &w, &[(packed, 3)])?;
    let mut c = CircuitBuilder::new();
    let x = c.private_word64();
    let extracted = c.bit(x, 63);
    reject(c, &w, &[(extracted.0, 0)])
}

#[test]
fn last_raw_output_lane() -> Test {
    let mut c = CircuitBuilder::new();
    let zero = c.const_word64(0);
    let out = c.keccak_f1600([zero; 25]);
    reject(c, &Inputs::default(), &[(out[24], 0)])
}

#[test]
fn true_selector() -> Test {
    let mut c = CircuitBuilder::new();
    let t = c.private_bit();
    let a = c.const_word64(7);
    let b = c.const_word64(11);
    let out = c.select_word64(t, a, b);
    reject(
        c,
        &Inputs {
            words: vec![],
            bits: vec![true],
        },
        &[(out, 7)],
    )
}

#[test]
fn frontier_carry_cannot_be_skipped() -> Test {
    let mut c = CircuitBuilder::new();
    let mut slots = [c.const_digest([3; 32]), c.const_digest([0; 32])];
    let leaf = c.const_digest([9; 32]);
    let count = c.const_word64(1);
    c.merkle_frontier_append(MODE, &mut slots, count, leaf);
    reject(c, &Inputs::default(), &[(slots[1][0], 0)])
}

#[test]
fn comparison_cannot_reverse_limb_order() -> Test {
    for (limb, replacement) in [(0, 10), (1, 2)] {
        let mut c = CircuitBuilder::new();
        let a = c.private_word96();
        let b = c.private_word96();
        c.assert_le96(a, b);
        let w = Inputs {
            words: vec![8, 1, 9, 1],
            bits: vec![],
        };
        reject(c, &w, &[(a.words()[limb], replacement)])?;
    }
    Ok(())
}
