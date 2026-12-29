//! Replay the same proofs with both sets of arithmetic. Keep the oracle out of witness recording.
use super::*;
use std::cell::RefCell;

#[derive(Default, Debug, PartialEq, Eq)]
struct Trace {
    dense: bool,
    keccak: Vec<E>,
    folds: Vec<E>,
    induced: Vec<E>,
    novel: Vec<E>,
    terminal: Vec<E>,
}

std::thread_local! {
    static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

pub fn dense() -> bool {
    TRACE.with_borrow(|t| t.as_ref().is_some_and(|t| t.dense))
}

fn record(value: E, field: fn(&mut Trace) -> &mut Vec<E>) {
    TRACE.with_borrow_mut(|t| {
        if let Some(t) = t {
            field(t).push(value);
        }
    });
}

pub fn keccak(x: E) {
    record(x, |t| &mut t.keccak);
}
pub fn fold(x: E) {
    record(x, |t| &mut t.folds);
}
pub fn induced(x: E) {
    record(x, |t| &mut t.induced);
}
pub fn novel(x: E) {
    record(x, |t| &mut t.novel);
}
pub fn terminal(x: E) {
    record(x, |t| &mut t.terminal);
}

#[cfg(all(feature = "test-vectors", feature = "witness"))]
#[test]
fn both_case_a_transcripts_match() -> Result<(), VerifierError> {
    let guest = vectors::guest()?;
    for (proof, claims, opening) in [
        (vectors::PROOF, vectors::CLAIMS, vectors::OPENING),
        (
            vectors::SECOND_PROOF,
            vectors::SECOND_CLAIMS,
            &include_bytes!("../fixtures/case_a_second.opening")[..],
        ),
    ] {
        let claims = AggregateClaims::from_bytes(claims).ok_or(VerifierError::ProofExhausted)?;
        let (head, bytes) = opening.split_first_chunk().ok_or(VerifierError::ProofExhausted)?;
        let root = sponge::digest(head).ok_or(VerifierError::DigestEncoding)?;
        let run = |dense, proof: &[u8], bytes: &[u8]| {
            TRACE.set(Some(Trace {
                dense,
                ..Trace::default()
            }));
            let result = (|| {
                let reduced = AggregateProof::from_bytes(proof, vectors::GUEST_VARIABLES)
                    .ok_or(VerifierError::ProofExhausted)?
                    .reduce(vectors::GUEST_IV, &claims)?;
                opening::verify(vectors::GUEST_IV, root, &reduced, bytes)?;
                Ok::<_, VerifierError>(reduced)
            })();
            let mut trace = TRACE.take().unwrap_or_default();
            trace.dense = false;
            (result, trace)
        };
        let compare = |proof: &[u8], bytes: &[u8]| {
            let actual = run(false, proof, bytes);
            assert_eq!(actual, run(true, proof, bytes));
            actual
        };
        let (result, trace) = compare(proof, bytes);
        result?;
        assert_eq!(trace.keccak.len(), 25);
        assert_eq!(trace.terminal.len(), 2);
        assert_eq!(trace.folds.len(), 129 + opening::QUERIES.iter().sum::<usize>());
        assert_eq!(trace.induced.len(), 6);
        assert_eq!(trace.novel.len(), 18 + 21);
        let mut bad = proof.to_vec();
        bad[proof.len() - 1] ^= 1;
        assert!(compare(&bad, bytes).0.is_err());
        let mut bad_opening = bytes.to_vec();
        bad_opening[bytes.len() - 1] ^= 1;
        assert!(compare(proof, &bad_opening).0.is_err());
        for dense in [true, false] {
            TRACE.set(Some(Trace {
                dense,
                ..Trace::default()
            }));
            verify_aggregate(&guest, &claims, proof)?;
            assert!(verify_aggregate(&guest, &claims, &bad).is_err());
            TRACE.set(None);
        }
    }
    Ok(())
}
