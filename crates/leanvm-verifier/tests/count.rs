//! Operation counts of the Case A verifier, the input of `docs/track2-leanvm-air-design.md`.
//!
//! One test per process, because the counters are global.

#![allow(
    clippy::unwrap_used,
    clippy::unreadable_literal,
    clippy::needless_range_loop,
    reason = "a measurement that prints a table"
)]

use starkryoshka_leanvm_verifier::{
    AggregateProof,
    aggregate::statement_digest,
    count::{NAMES, OPS, PHASE_NAMES, PHASES, enable, take, take_nodes, take_phases},
    vectors,
};

#[test]
fn case_a_operation_counts() {
    let claims = vectors::claims().unwrap();
    let proof = AggregateProof::from_bytes(vectors::PROOF, vectors::GUEST_VARIABLES).unwrap();
    enable();
    take();
    take_nodes();
    take_phases();
    let _ = statement_digest(vectors::GUEST_IV, &claims, &proof.deferred);
    let statement = take();
    // The phases start after the statement digest.
    take_phases();
    let reduced = proof.reduce(vectors::GUEST_IV, &claims).unwrap();
    let total = take();
    let phases = take_phases();
    let nodes = take_nodes();
    assert_eq!(reduced.len(), 2);
    println!("{:<18} {:>12} {:>12}", "operation", "statement", "reduce");
    for i in 0..OPS {
        println!("{:<18} {:>12} {:>12}", NAMES[i], statement[i], total[i]);
    }
    println!("{:<18} {:>12} {:>12}", "nodes of E", 0, nodes[0]);
    println!("{:<18} {:>12} {:>12}", "nodes of K", 0, nodes[1]);
    print!("\n{:<18}", "phase");
    for name in PHASE_NAMES {
        print!(" {name:>11}");
    }
    println!();
    for i in 0..=OPS {
        print!("{:<18}", NAMES.get(i).copied().unwrap_or("nodes"));
        for p in 0..PHASES {
            print!(" {:>11}", phases[p][i]);
        }
        println!();
    }
    // Pinned: the design note quotes these numbers.
    assert_eq!(
        total,
        [
            4450, 2098, 48, 3673, 77613, 4852, 2651, 0, 141300, 1909, 886, 1276, 13, 574, 2246, 7088, 129, 1784, 129,
            2577, 4, 68
        ]
    );
    assert_eq!(statement[NAMES.iter().position(|&n| n == "Keccak-f").unwrap()], 12);
    assert_eq!(nodes, [40062, 3975]);
    assert_eq!(phases.map(|p| p[OPS]), [5, 1503, 552, 26739, 1726, 13512]);
}
