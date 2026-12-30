use super::*;
use crate::{
    circuit::{Builder, public_words},
    statement::Secret,
};
use pcs::Duplex;
use pcs::{Poseidon2Goldilocks, Poseidon2Rate4};

pub(super) fn small<H: AppSuite>(log: usize) -> Result<(prover::Index<H>, Statement), Error> {
    let mut b = Builder::new();
    let bits: Vec<_> = (0..320).map(|_| b.input()).collect();
    let circuit = b.finish(log, &public_words(&bits));
    let index = prover::Index::build(circuit, 0)?;
    let public = Statement {
        msg: [0x53; 40],
        piop: [0; 32],
    };
    Ok((index, public))
}
fn complete<H: AppSuite>() -> Result<(), Error> {
    let (index, public) = small::<H>(14)?;
    let bits = crate::circuit::input_bits(&public.msg);
    let proof = prover::prove_with_seed_insecure(&index, &public, &bits, &[42; 32])?;
    let vk = index.verifying_key();
    verify(&vk, &public, &proof)?;
    if H::Sponge::ROOT_BYTES == 32 {
        let graph = pcs::witness::generate_leanpcs(false, || {
            verify(&vk, &public, &proof).map_err(|_| pcs::PcsError::WhirShape)
        })?;
        the_openings_rows_carry_the_masks::<H>(&graph)?;
        let copies = graph
            .cells
            .iter()
            .filter(|c| c.input == Some(pcs::witness::Input::Claim))
            .count();
        assert_eq!(copies, 16 + 18 + 20 + 3);
        assert!(graph.sponge.len() > 100);
    }
    let mut wrong = public;
    wrong.msg[32] ^= 1;
    assert!(verify(&vk, &wrong, &proof).is_err());
    let mut wrong_key = public;
    wrong_key.piop[0] ^= 1;
    assert!(verify(&vk, &wrong_key, &proof).is_err());
    wrong_key.piop[20] = 1;
    assert_eq!(verify(&vk, &wrong_key, &proof), Err(Error::Key));
    let mut extra = proof.stream.clone();
    extra.push(0);
    assert_eq!(claims(&vk, &public, &extra), Err(Error::Transcript));
    assert_eq!(claims(&vk, &public, &proof.stream[1..]), Err(Error::Transcript));
    let mut bad = proof.clone();
    bad.openings.swap(0, 2);
    assert!(verify(&vk, &public, &bad).is_err());
    for i in 0..5 {
        let mut bad = proof.clone();
        bad.stream[2 * H::Sponge::ROOT_BYTES + 24 * i] ^= 1;
        assert!(verify(&vk, &public, &bad).is_err());
    }
    Ok(())
}
#[test]
fn default_membership() -> Result<(), Error> {
    complete::<Poseidon2Goldilocks>()
}
#[test]
fn light_membership() -> Result<(), Error> {
    complete::<Poseidon2Rate4>()
}
#[cfg(feature = "shake")]
#[test]
fn upstream_membership() -> Result<(), Error> {
    complete::<pcs::Shake256_320>()
}

#[test]
#[ignore = "full 2^28-word production table, requires a large-memory release host"]
fn completeness_on_membership() -> Result<(), Error> {
    let secret = Secret {
        x: [3; 32],
        siblings: vec![[4; 40]; 32],
        directions: 9,
    };
    let public = secret.statement();
    let index = prover::Index::<Poseidon2Goldilocks>::new(22, 32)?;
    let proof = prover::prove(&index, &public, &secret)?;
    verify(&index.verifying_key(), &public, &proof)
}

use crate::{
    E, K,
    domain::{chain, point},
    half, mask,
};
use layout::Layout;
use pcs::{HashSuite, LeafOrder};

// Inspect authenticated rows from the same real proofs used by both
// completeness tests. Only the first level of W and T carries the masks.
fn the_openings_rows_carry_the_masks<H: AppSuite>(graph: &pcs::witness::Witness) -> Result<(), Error> {
    assert_eq!(H::LEAF_ORDER, LeafOrder::Ascending);
    let mut paths = graph.paths.as_slice();
    for n in [18, 16, 20] {
        let config = pcs::schedule::<H>(n)?;
        let (opening, rest) = paths.split_at(config.queries.iter().sum());
        paths = rest;
        if n == 16 {
            continue; // Public wiring
        }
        let masked = if n == 18 {
            mask::w_lane_masked
        } else {
            mask::t_lane_masked
        };
        assert!(config.queries[0] > 100);
        for path in &opening[..config.queries[0]] {
            assert_eq!(path.siblings.len(), n - 6 + H::LOG_INV_RATE);
            assert_eq!(path.words.len(), 64);
            assert_eq!(path.zeros, 0);
            for (lane, &word) in path.words.iter().enumerate() {
                assert_eq!(word != 0, masked(lane), "n={n} lane={lane}");
            }
            assert!(path.words[..9].iter().all(|&x| x != 0));
        }
    }
    assert!(paths.is_empty());
    Ok(())
}

#[test]
fn poseidon2_first_leaf_block_is_masked() {
    // Pin the actual nine input words, including group 4 of T. Change
    // the mask seed with the data held fixed and check both images.
    let data = vec![K::ONE; 1 << 16];
    let col = vec![E::ONE; 1 << 15];
    let images = |seed| {
        [
            layout::masked_witness(&data, &[seed; 32], Layout::Pruned),
            layout::table([&col, &col, &col], E::ONE, &[seed; 32], Layout::Pruned),
        ]
    };
    let a = images(3);
    let b = images(4);
    for order in [Poseidon2Goldilocks::LEAF_ORDER, Poseidon2Rate4::LEAF_ORDER] {
        assert_eq!(order, LeafOrder::Ascending);
        for i in 0..9 {
            let lane = order.lane(i, 64);
            assert_eq!(lane, i);
            assert!(mask::w_lane_masked(lane) && mask::t_lane_masked(lane));
            for (first, second) in a.iter().zip(&b) {
                // At evaluation position zero the novel basis selects coefficient 0.
                let at = lane * (first.len() / 64);
                assert_ne!(first[at], second[at]);
            }
        }
    }
}

#[test]
fn the_tables_are_laid_out() {
    let m = 18;
    let n = 1 << (m - 1);
    let key = [5; 32];
    let data: Vec<_> = (0..2 * n).map(|j| K(1 + j as u64)).collect();
    let col: Vec<_> = (0..n).map(|j| E::new(1 + j as u64, 2, 3)).collect();
    for layout in [Layout::Full, Layout::Pruned] {
        let full = layout == Layout::Full;
        let w = layout::masked_witness(&data, &key, layout);
        let t = layout::table([&col, &col, &col], E::ONE, &key, layout);
        let half = n / 16;
        let run = n / 8;
        for lane in 0..64 {
            let group = lane / 2;
            let dense = full || mask::D.contains(&group);
            let block = &w[lane * half * 2..][..2 * half];
            let masked = full || mask::w_lane_masked(lane);
            for i in 0..half {
                assert_eq!(block[i] != 0, masked && (full || i < mask::RUN));
                if lane % 2 == 0 {
                    assert_eq!(block[half + i], data[group * half + i].limb());
                } else {
                    assert_eq!(block[half + i] != 0, masked && (dense || i < mask::H_RUN));
                }
            }
            for x in 0..run {
                let at = |f| t[mask::kernel_index(m, f, lane % 2, group, x)];
                let masked = (full || mask::t_lane_masked(lane)) && (dense || x < mask::RUN);
                assert_eq!(at(3) != 0, masked);
                if lane % 2 == 1 {
                    for f in 0..3 {
                        assert_eq!(at(f) != 0, masked);
                    }
                } else {
                    let expected = match group {
                        0..24 => col[(group % 8) * run + x],
                        24 if x == 0 => E::ONE,
                        _ => E::ZERO,
                    };
                    assert_eq!(E::new(at(0) ^ at(3), at(2) ^ at(3), at(1)), expected);
                }
            }
        }
    }
    assert_eq!((0..64).filter(|&i| mask::w_lane_masked(i)).count(), 42);
    assert_eq!((0..64).filter(|&i| mask::t_lane_masked(i)).count(), 35);
}

#[test]
fn pole_condition_and_negative_control() -> Result<(), Error> {
    for log in 14..=17 {
        let mut b = Builder::new();
        let bits: Vec<_> = (0..320).map(|_| b.input()).collect();
        let mut c = b.finish(log, &public_words(&bits));
        let sigma = half::padded_sigma(&c);
        assert!(half::peel(&sigma).complete());
        assert_eq!(half::seeded(&sigma), 0);
        c.sigma = (0..c.sigma.len())
            .map(|i| u32::try_from(i).unwrap_or_default())
            .collect();
        c.sigma.swap(32, 36);
        c.sigma.swap(34, 38);
        assert!(!half::peel(&c.sigma).complete());
        assert_eq!(half::seeded(&c.sigma), 2);
        assert!(matches!(
            prover::Index::<Poseidon2Rate4>::build(c, 0),
            Err(Error::Wiring)
        ));
    }
    let c = crate::circuit::membership(22, 32)?;
    assert_eq!(c.used_rows, 3_899_810);
    let sigma = half::padded_sigma(&c);
    assert_eq!(half::double_poles(&sigma), 588_996);
    assert!(half::peel(&sigma).complete());
    Ok(())
}

#[test]
fn real_path_and_pins() -> Result<(), Error> {
    assert!(crate::circuit::membership(13, 0).is_err());
    assert!(crate::circuit::membership(23, 1).is_err());
    assert!(crate::circuit::membership(22, 33).is_err());
    assert!(crate::circuit::membership(17, 0).is_err());
    for direction in [0, 1] {
        let secret = Secret {
            x: [42; 32],
            siblings: vec![[9; 40]],
            directions: direction,
        };
        let c = crate::circuit::membership(19, 1)?;
        let cells = c.cells(&crate::circuit::membership_inputs(&secret));
        for (i, w) in secret.statement().words().iter().enumerate() {
            assert_eq!(cells[crate::circuit::pinned_cell(i)], *w);
        }
        assert_eq!(secret.statement().pvh(), secret.statement().msg[..32]);
    }
    Ok(())
}

#[cfg(feature = "shake")]
#[test]
fn real_depth_zero_openings() -> Result<(), Error> {
    let secret = Secret {
        x: [8; 32],
        siblings: Vec::new(),
        directions: 0,
    };
    let public = secret.statement();
    let index = prover::Index::<pcs::Shake256_320>::new(18, 0)?;
    let proof = Membership::prove(&index, &public, &secret)?;
    assert_eq!(proof.stream.len(), 200);
    verify(&index.verifying_key(), &public, &proof)
}

pub(super) struct Coins {
    pub public: Statement,
    pub alpha: E,
    pub s: E,
    pub t: E,
    pub values: [E; 5],
    pub cursor: usize,
}
impl Channel<E> for Coins {
    fn statement(&mut self) -> [E; 5] {
        self.public.words().map(E::from)
    }
    fn next_root(&mut self) -> Result<[E; 2], Error> {
        Ok([E::ZERO; 2])
    }
    fn next(&mut self) -> Result<E, Error> {
        let v = self.values[self.cursor - 2];
        self.cursor += 1;
        Ok(v)
    }
    fn sample(&mut self) -> E {
        self.cursor += 1;
        if self.cursor == 1 { self.alpha } else { self.s }
    }
    fn sample_pair(&mut self) -> [E; 2] {
        [self.t, E::new(23, 7, 11)]
    }
    fn finish(&mut self) -> Result<(), Error> {
        Ok(())
    }
}

#[test]
fn degenerate_challenges_are_rejected() {
    let s = E::new(3, 5, 7);
    let alpha = E::new(4, 6, 8);
    let t = E::new(2, 3, 4);
    let check = |s, t, v| {
        let mut coins = Coins {
            public: Statement {
                msg: [0; 40],
                piop: [0; 32],
            },
            s,
            t,
            alpha,
            values: [E::ZERO, E::ZERO, E::ZERO, E::ZERO, v],
            cursor: 0,
        };
        verifier::reduce(&mut coins, 14).map(drop)
    };
    assert_eq!(check(s, t, E::ZERO), Ok(()));
    for bad in [E::ZERO, E::ONE, E::from(point(7)), E::from(point(256))] {
        assert_eq!(check(bad, t, E::ZERO), Err(Error::Degenerate));
    }
    assert_eq!(check(s, E::ONE + s, E::ZERO), Err(Error::Degenerate));
    // Choose next_v so the kind denominator ζ + D_u D_v vanishes.
    let z = chain(s, 16)[15];
    let factor = (alpha + s) * alpha * (alpha + s + E::from(circuit::gamma1(1 << 15)));
    assert_eq!(check(s, t, alpha + s * z * factor.inv()), Err(Error::Degenerate));
}

#[cfg(feature = "shake")]
#[test]
fn upstream_chain_vector() {
    use pcs::{Shake256_320 as H, element_bytes, element_of_bytes};
    let public = Statement {
        msg: [0x53; 40],
        piop: crate::statement::key_of(crate::statement::TEST_PIOP),
    };
    let mut state = H::start([3; 40], &public, public.words().map(E::from));
    let alpha = H::root(&mut state, [11; 40]);
    let s = H::root(&mut state, [12; 40]);
    let bytes: [u8; 120] = std::array::from_fn(|i| i.to_le_bytes()[0]);
    let [t, r] = H::pair(
        &mut state,
        std::array::from_fn(|i| element_of_bytes(&bytes.as_chunks().0[i])),
    );
    // leanEthereum/leanPCS 67e63be3, evm_link::chain::{chain_seed, step}.
    assert_eq!(
        [alpha, s, t, r].map(element_bytes),
        [
            [
                162, 3, 34, 152, 56, 96, 197, 216, 113, 107, 143, 23, 70, 129, 128, 209, 54, 210, 222, 175, 32, 42, 0,
                150
            ],
            [
                58, 53, 162, 150, 33, 219, 23, 94, 51, 5, 52, 195, 211, 210, 42, 11, 89, 84, 64, 181, 255, 97, 51, 25
            ],
            [
                202, 118, 95, 22, 45, 152, 53, 196, 141, 197, 123, 2, 212, 139, 42, 109, 94, 167, 153, 232, 191, 89,
                221, 41
            ],
            [
                85, 174, 68, 146, 134, 114, 226, 64, 219, 44, 38, 97, 40, 51, 141, 61, 79, 127, 251, 152, 82, 142, 67,
                249
            ],
        ]
    );
}
