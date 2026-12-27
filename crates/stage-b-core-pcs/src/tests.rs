//! Cross-check the compiled wire and constraint sizes against soundcalc.
extern crate std;

use crate::{PRODUCTION, Replay, claims, layout, reduce, select, verify};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_beep::recursive::{PUBLIC, Q, WORK};
use starkryoshka_field::Ef;

#[test]
fn schedule() {
    assert_eq!((layout::NT, layout::NP, layout::USED), (175, 673, 2046));
    assert_eq!(
        (layout::ROWS, layout::COLS, layout::OPENINGS),
        (2048, 64, 90)
    );
    assert_eq!((PUBLIC, Q, WORK), (5008, [14, 10], [24, 21]));
    assert_eq!(PRODUCTION.domain_log, [22, 21]);
    assert_eq!(PRODUCTION.queries, [14, 10]);
    assert_eq!(PRODUCTION.work, [22, 21]);
}

#[test]
fn selectors_agree_with_all_rows() {
    for row in 0..layout::ROWS {
        let point = core::array::from_fn(|i| Ef::from_u64(((row >> i) & 1) as u64));
        let selected =
            layout::selectors().map(|ap| Ef::from_u64(u64::from(select::contains(ap, row))));
        assert_eq!(select::evaluate(&point), selected, "row {row}");
    }
}

struct Locations;
impl claims::Sink for Locations {
    fn term(&mut self, row: usize, pattern: claims::Pattern, _: Ef) {
        assert!(row < layout::USED);
        pattern.each(|col, _| assert!(col < layout::COLS));
    }
    fn value(&mut self, _: Ef) {}
}

fn check(raw: &[u8; 65], proof: &[u8]) -> Result<(), crate::Error> {
    assert_eq!(raw[0], 3);
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: core::array::from_fn(|i| raw[1 + i]),
        public_values_hash: core::array::from_fn(|i| raw[33 + i]),
    };
    assert!(proof.len() <= 39088);
    verify(public, proof)?;
    let p = reduce(public, &proof[32..32 + PUBLIC])?;
    let replay = Replay::new(public, &p)?;
    let n = claims::emit(&replay, &p, Ef::ONE, Ef::from_u64(3), &mut Locations);
    assert_eq!(n + layout::OPENINGS as u64, 1252);
    let mut wrong = public;
    wrong.program_vkey[3] ^= 1;
    assert!(verify(wrong, proof).is_err());
    wrong = public;
    wrong.public_values_hash[31] ^= 1;
    assert!(verify(wrong, proof).is_err());
    let mut changed = std::vec![0u8; crate::MAX_BYTES];
    changed[..proof.len()].copy_from_slice(proof);
    for i in [
        0,
        32,
        32 + 128,
        32 + 3704,
        32 + 3840,
        32 + 4584,
        32 + 4624,
        32 + 4984,
        32 + PUBLIC,
        proof.len() - 1,
    ] {
        changed[i] ^= 1;
        assert!(
            verify(public, &changed[..proof.len()]).is_err(),
            "offset {i}"
        );
        changed[i] ^= 1;
    }
    for end in [
        0,
        31,
        32 + PUBLIC - 1,
        proof.len() - 1,
        proof.len() + 1,
        crate::MAX_BYTES,
    ] {
        assert!(verify(public, &changed[..end]).is_err(), "length {end}");
    }
    Ok(())
}

#[test]
fn all_routes() -> Result<(), crate::Error> {
    macro_rules! fixture {
        ($name:literal) => {
            check(
                include_bytes!(concat!("../../stage-b-rvm/fixtures/", $name, ".statement")),
                include_bytes!(concat!("../fixtures/", $name, ".bin")),
            )?
        };
    }
    fixture!("production");
    fixture!("counter");
    fixture!("case_a");
    Ok(())
}
