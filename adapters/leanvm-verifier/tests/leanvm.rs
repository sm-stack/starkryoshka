//! The real leanVM proof of the real guest, accepted as exported and rejected after any change.
#![cfg(feature = "test-vectors")]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::pedantic,
    reason = "tests on fixtures that must load"
)]

use starkryoshka_leanvm_verifier::{
    AggregateClaims, AggregateProof, Bytecode, BytecodeClaim, E, VerifierError, aggregate::statement_digest, vectors,
    verify_aggregate, verify_execution,
};
use std::sync::OnceLock;

/// A named change of the claims.
type Edit = (&'static str, fn(&mut AggregateClaims));

fn guest() -> &'static Bytecode {
    static GUEST: OnceLock<Bytecode> = OnceLock::new();
    GUEST.get_or_init(|| vectors::guest().expect("the guest fixture"))
}

fn claims() -> AggregateClaims {
    vectors::claims().expect("the claims fixture")
}

#[test]
fn the_guest_is_upstreams() {
    assert_eq!(&guest().fiat_shamir_iv(), vectors::GUEST_IV);
    assert_eq!(guest().variables(), vectors::GUEST_VARIABLES);
}

#[test]
fn the_real_proof_verifies() {
    let claims = claims();
    assert_eq!((claims.lean_xmss.len(), claims.lean_sphincs.len()), (4, 1));
    assert!(claims.da_commitment.is_some());
    let now = std::time::Instant::now();
    assert_eq!(verify_aggregate(guest(), &claims, vectors::PROOF), Ok(()));
    println!("verified {} bytes in {:?}", vectors::PROOF.len(), now.elapsed());
}

/// The two bytecode claims that the reduction leaves are the ones the full verifier checks.
#[test]
fn the_reduction_leaves_two_true_claims() {
    let proof = AggregateProof::from_bytes(vectors::PROOF, vectors::GUEST_VARIABLES).unwrap();
    let reduced = proof.reduce(vectors::GUEST_IV, &claims()).unwrap();
    for claim in &reduced {
        assert_eq!(guest().check(claim), Ok(()));
        let mut bad = claim.clone();
        bad.value += E::ONE;
        assert_eq!(guest().check(&bad), Err(VerifierError::BytecodeValue));
    }
    // A leaf defers the point zero.
    assert!(reduced[1].point.iter().all(|&x| x == E::ZERO));
}

/// Without the bytecode pass a changed proof must fail, or raise a false claim.
fn rejected(claims: &AggregateClaims, bytes: &[u8]) -> bool {
    let Some(proof) = AggregateProof::from_bytes(bytes, vectors::GUEST_VARIABLES) else {
        return true;
    };
    proof.reduce(vectors::GUEST_IV, claims).map_or(true, |reduced| {
        reduced.iter().any(|claim| guest().check(claim).is_err())
    })
}

#[test]
fn every_region_of_the_proof_is_bound() {
    let claims = claims();
    let len = vectors::PROOF.len();
    // Every word of the deferred claim, the announced shape and the first messages, then a stride over the rest.
    let head = (0..1200).step_by(8);
    let rest = (1200..len).step_by(1009);
    let positions: Vec<usize> = head.chain(rest).chain(len - 40..len).collect();
    let workers = std::thread::available_parallelism().map_or(4, usize::from).min(8);
    std::thread::scope(|scope| {
        for worker in 0..workers {
            let (positions, claims) = (&positions, &claims);
            scope.spawn(move || {
                for &at in positions.iter().skip(worker).step_by(workers) {
                    let mut bad = vectors::PROOF.to_vec();
                    bad[at] ^= 1 << (at % 8);
                    assert!(rejected(claims, &bad), "a flipped bit of byte {at} is accepted");
                }
            });
        }
    });
}

#[test]
fn a_proof_of_another_length_is_rejected() {
    let claims = claims();
    let len = vectors::PROOF.len();
    for n in [0, 575, 576, 600, len / 2, len - 1] {
        assert!(
            verify_aggregate(guest(), &claims, &vectors::PROOF[..n]).is_err(),
            "{n} bytes"
        );
    }
    let long = [vectors::PROOF, &[0]].concat();
    assert!(verify_aggregate(guest(), &claims, &long).is_err());
}

#[test]
fn other_claims_are_rejected() {
    let edits: [Edit; 8] = [
        ("key", |c| c.lean_xmss[0][0] ^= 1),
        ("root", |c| c.lean_xmss[3][39] ^= 1),
        ("message", |c| c.lean_sphincs[0][79] ^= 1),
        ("dropped", |c| c.lean_xmss.truncate(3)),
        ("moved", |c| {
            let claim = c.lean_xmss.pop().unwrap();
            c.lean_sphincs.push(claim);
            c.lean_sphincs.sort_unstable();
        }),
        ("blob root", |c| c.da_commitment.as_mut().unwrap()[31] ^= 1),
        ("no blobs", |c| c.da_commitment = None),
        ("nothing", |c| *c = AggregateClaims::default()),
    ];
    for (name, edit) in edits {
        let mut other = claims();
        edit(&mut other);
        assert!(verify_aggregate(guest(), &other, vectors::PROOF).is_err(), "{name}");
    }
    let mut other = claims();
    other.lean_xmss.swap(0, 1);
    assert_eq!(
        verify_aggregate(guest(), &other, vectors::PROOF),
        Err(VerifierError::UnsortedClaims)
    );
    other = claims();
    other.lean_xmss.push(other.lean_xmss[3]);
    assert_eq!(
        verify_aggregate(guest(), &other, vectors::PROOF),
        Err(VerifierError::UnsortedClaims)
    );
}

/// The public input binds the guest itself: another program does not accept the proof.
#[test]
fn another_guest_is_rejected() {
    let mut words = vectors::guest_words().unwrap();
    // The first operand of the last padding instruction.
    let at = (4 << 19) + (1 << 19) - 1;
    assert_eq!(words[at], 1);
    words[at] = 2;
    let other = Bytecode::new(&words).unwrap();
    assert_ne!(&other.fiat_shamir_iv(), vectors::GUEST_IV);
    assert!(verify_aggregate(&other, &claims(), vectors::PROOF).is_err());
    let proof = AggregateProof::from_bytes(vectors::PROOF, vectors::GUEST_VARIABLES).unwrap();
    let input = statement_digest(vectors::GUEST_IV, &claims(), &proof.deferred);
    assert_eq!(verify_execution(guest(), &input, proof.execution), Ok(()));
    assert!(verify_execution(&other, &input, proof.execution).is_err());
}

/// The deferred claim is part of the statement, so a true claim at another point does not fit the proof either.
#[test]
fn another_deferred_claim_is_rejected() {
    let mut point = vec![E::ZERO; vectors::GUEST_VARIABLES];
    point[0] = E::GEN;
    let claim = BytecodeClaim {
        value: guest().evaluate(&point).unwrap(),
        point,
    };
    assert_eq!(guest().check(&claim), Ok(()));
    let mut bytes = Vec::new();
    for word in claim.point.iter().chain([&claim.value]) {
        bytes.extend(word.to_bytes());
    }
    bytes.extend(&vectors::PROOF[bytes.len()..]);
    assert!(verify_aggregate(guest(), &claims(), &bytes).is_err());
}

#[test]
fn claims_decode_canonically() {
    let bytes = vectors::CLAIMS;
    assert_eq!(bytes.len(), 16 + 5 * 80 + 33);
    assert!(AggregateClaims::from_bytes(&bytes[..bytes.len() - 1]).is_none());
    assert!(AggregateClaims::from_bytes(&[bytes, &[0]].concat()).is_none());
    let mut flag = bytes.to_vec();
    flag[bytes.len() - 33] = 2;
    assert!(AggregateClaims::from_bytes(&flag).is_none());
    let mut count = bytes.to_vec();
    count[..8].fill(0xff);
    assert!(AggregateClaims::from_bytes(&count).is_none());
}
