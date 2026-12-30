use super::*;
use alloc::{vec, vec::Vec};
use prover::{commit, open};

fn round_trip<H: HashSuite>() -> Result<(), PcsError> {
    for n in 16..=20 {
        let point: Vec<_> = (1..=n).map(|i| E::new(i, i + 5, i * i)).collect();
        let words: Vec<_> = (0..1_u64 << n).map(|i| i.wrapping_mul(0x9064_fd31_a85c_0917)).collect();
        let value = multilinear_eval(&words.iter().copied().map(K).collect::<Vec<_>>(), &point)?;
        let c = commit::<H>(words)?;
        let claim = PcsClaim::<H> {
            root: c.root(),
            point,
            value,
        };
        let bytes = claim.encode()?;
        assert_eq!(PcsClaim::<H>::decode(&bytes)?, claim);
        assert_eq!(bytes.len(), 2 + H::Sponge::ROOT_BYTES + 24 * (claim.n() + 1));
        for header in [[0, 16], [1, 15], [1, 33]] {
            let mut bad = bytes.clone();
            bad[..2].copy_from_slice(&header);
            assert!(PcsClaim::<H>::decode(&bad).is_err());
        }
        let mut bad = bytes.clone();
        bad.remove(2);
        assert!(PcsClaim::<H>::decode(&bad).is_err());
        let mut proof = open(c, &claim.point, value)?;
        // Proof digests independently accepted by lean_pcs_verifier at 67e63be3.
        #[cfg(feature = "shake")]
        if H::LOG_INV_RATE == 1 {
            const PINS: [[u8; 40]; 5] = [
                [
                    116, 187, 105, 110, 136, 251, 67, 40, 241, 195, 43, 174, 106, 67, 234, 240, 191, 186, 220, 247,
                    184, 150, 22, 13, 144, 10, 0, 148, 60, 119, 39, 8, 122, 192, 2, 182, 21, 210, 157, 244,
                ],
                [
                    32, 40, 39, 190, 71, 151, 28, 9, 194, 132, 199, 120, 120, 193, 179, 126, 207, 212, 0, 57, 40, 226,
                    14, 44, 196, 201, 7, 139, 69, 15, 109, 179, 121, 197, 208, 161, 41, 227, 72, 219,
                ],
                [
                    34, 34, 174, 143, 113, 174, 199, 234, 207, 116, 140, 149, 29, 123, 81, 223, 189, 119, 26, 210, 184,
                    93, 47, 2, 150, 245, 177, 228, 162, 144, 196, 112, 25, 160, 239, 179, 68, 79, 214, 214,
                ],
                [
                    139, 179, 219, 186, 240, 55, 84, 186, 181, 181, 23, 198, 220, 150, 120, 50, 140, 11, 74, 161, 8,
                    52, 237, 1, 89, 53, 32, 151, 159, 192, 121, 29, 21, 146, 166, 32, 231, 197, 67, 63,
                ],
                [
                    26, 66, 235, 55, 64, 142, 223, 122, 233, 160, 250, 78, 189, 235, 218, 58, 228, 7, 65, 119, 145,
                    139, 159, 247, 72, 37, 95, 176, 120, 29, 223, 6, 149, 83, 72, 14, 124, 75, 198, 161,
                ],
            ];
            assert_eq!(shake320(&proof), PINS[claim.n() - 16]);
        }
        let one = core::slice::from_ref(&claim);
        let statement = pcs_statement(one)?;
        verify_statement(&statement, one, &[&proof])?;
        if n == 16 {
            let batch = vec![claim.clone(); MAX_PCS_CLAIMS_PER_STATEMENT];
            let digest = pcs_statement(&batch)?;
            assert_ne!(digest, statement);
            verify_statement(&digest, &batch, &[proof.as_slice(); MAX_PCS_CLAIMS_PER_STATEMENT])?;
            assert_eq!(
                verify_statement(&digest, one, &[&proof]),
                Err(PcsError::StatementMismatch)
            );
        }
        assert!(verify_statement(&statement, &vec![claim.clone(); 17], &[proof.as_slice(); 17]).is_err());
        assert!(verify_statement::<H>(&statement, &[], &[]).is_err());
        assert_eq!(verify_statement(&statement, one, &[]), Err(PcsError::LengthMismatch));
        let mut changed = claim.clone();
        changed.value += E::ONE;
        assert!(verify(&changed, &proof).is_err());
        assert_ne!(
            pcs_statement(&[claim.clone(), changed.clone()])?,
            pcs_statement(&[changed, claim.clone()])?
        );
        for i in [0, proof.len() / 2, proof.len() - 1] {
            proof[i] ^= 1;
            assert!(verify(&claim, &proof).is_err());
            proof[i] ^= 1;
        }
        assert!(verify(&claim, &proof[1..]).is_err());
        proof.push(1);
        assert!(verify(&claim, &proof).is_err());
    }
    Ok(())
}
#[test]
fn public_table_claim_errors() -> Result<(), PcsError> {
    let table = prover::PublicTable::<Poseidon2Rate4>::new(vec![0; 1 << 16])?;
    let mut claim = PcsClaim::<Poseidon2Rate4> {
        root: table.root(),
        point: vec![E::ONE; 17],
        value: E::ZERO,
    };
    assert_eq!(table.open(&claim), Err(PcsError::MultilinearSize));
    claim.point.pop();
    claim.root = <Poseidon2Rate4 as HashSuite>::Sponge::leaf(&[K::ZERO; 64]);
    assert_eq!(table.open(&claim), Err(PcsError::MerkleRootMismatch));
    Ok(())
}

#[test]
fn default_openings() -> Result<(), PcsError> {
    round_trip::<Poseidon2Goldilocks>()
}
#[test]
fn light_openings() -> Result<(), PcsError> {
    round_trip::<Poseidon2Rate4>()
}
#[cfg(feature = "shake")]
#[test]
fn upstream_openings() -> Result<(), PcsError> {
    round_trip::<Shake256_320>()
}
#[test]
fn claim_wire() {
    let x = E::new(1, 2, 3);
    assert_eq!(element_bytes(x), [3_u64, 2, 1].map(u64::to_be_bytes).as_flattened()[..]);
    let mut bad = vec![0; 2 + 32 + 17 * 24];
    bad[..2].copy_from_slice(&[1, 16]);
    bad[2..10].fill(255);
    assert!(PcsClaim::<Poseidon2Goldilocks>::decode(&bad).is_err());
}

// Same closed form as soundcalc/tests/test_leanpcs.py, checked against
// derive_config_with through both deployed suites.
#[test]
fn schedule_geometry() -> Result<(), PcsError> {
    for n in 16..=32 {
        for (b, config) in [
            (4, schedule::<Poseidon2Goldilocks>(n)?),
            (2, schedule::<Poseidon2Rate4>(n)?),
        ] {
            let mut remaining = n;
            for (level, (&fold, &rate)) in config.folds.iter().zip(&config.log_inv_rates).enumerate() {
                remaining -= fold;
                let expected = if level == 0 {
                    (b, n - 6 + b)
                } else {
                    (b + 2 + 4 * (level - 1), n - 9 + b - (level - 1))
                };
                assert_eq!((rate, remaining + rate), expected);
            }
        }
    }
    Ok(())
}

#[test]
fn upper_bound_claim() -> Result<(), PcsError> {
    let mut wire = vec![0; 2 + 32 + 33 * 24];
    wire[..2].copy_from_slice(&[1, 32]);
    wire[34] = 0x80;
    wire[35 + 24] = 1;
    *wire.last_mut().ok_or(PcsError::LengthMismatch)? = 7;
    let claim = PcsClaim::<Poseidon2Goldilocks>::decode(&wire)?;
    assert_eq!(claim.point[0], E::new(0, 0, 1 << 63));
    assert_eq!(claim.point[1], E::new(0, 0, 1 << 48));
    assert_eq!(claim.value, E::new(7, 0, 0));
    assert_eq!(claim.encode()?, wire);
    assert_eq!(schedule::<Poseidon2Goldilocks>(32)?.folds, [6, 5, 5, 5, 5, 5]);
    Ok(())
}

// A constant novel polynomial per lane produces exactly the same row on
// every coset. Compare the actual accelerated tree with the scalar hash.
#[test]
fn ascending_lanes_reach_the_first_absorption() -> Result<(), PcsError> {
    use starkryoshka_leanvm_verifier::sponge::{hash_leaf, hash_pair};
    let row: Vec<_> = (1..=64).map(K).collect();
    let mut words = vec![0; 1 << 16];
    for (lane, x) in row.iter().enumerate() {
        words[lane << 10] = x.limb();
    }
    let mut root = hash_leaf(&row);
    for _ in 0..12 {
        root = hash_pair(root, root);
    }
    assert_eq!(commit::<Poseidon2Rate4>(words.clone())?.root(), root);
    for _ in 0..2 {
        root = hash_pair(root, root);
    }
    assert_eq!(commit::<Poseidon2Goldilocks>(words)?.root(), root);
    Ok(())
}
