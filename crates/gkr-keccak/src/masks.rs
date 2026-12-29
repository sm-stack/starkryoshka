//! Algebra tests for candidate private messages, separate from the PCS transcript.
//! Nothing here establishes joint simulation of the two openings.
use super::{E, shift};
use core::array::from_fn;
use rand_chacha::{
    ChaCha12Rng,
    rand_core::{RngCore, SeedableRng},
};

fn random(rng: &mut ChaCha12Rng) -> E {
    E::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

// The k-variable mask is the recurrence h[-1]=sum,
// h[v]=X_v h[v-1] + a_v + b_v(X_v²+X_v) + c_v(X_v³+X_v).
// Each innovation has Boolean sum zero, including the constant.
fn step(prev: E, [a, b, c]: [E; 3], x: E) -> E {
    a + x * prev + b * (x * x + x) + c * (x * x * x + x)
}
fn evaluate(sum: E, coeffs: &[[E; 3]], point: &[E]) -> E {
    coeffs
        .iter()
        .zip(point)
        .fold(sum, |h, (&v, &x)| step(h, v, x))
}

#[test]
fn all_partial_sums_match() {
    let mut rng = ChaCha12Rng::from_seed([21; 32]);
    let sum = random(&mut rng);
    let coeffs: [[E; 3]; 6] = from_fn(|_| from_fn(|_| random(&mut rng)));
    let point: [E; 6] = from_fn(|_| random(&mut rng));
    for k in 0..=6 {
        let total: E = (0..1usize << (6 - k))
            .map(|suffix| {
                let p: [E; 6] = from_fn(|i| {
                    if i < k {
                        point[i]
                    } else if (suffix >> (i - k)) & 1 == 0 {
                        E::ZERO
                    } else {
                        E::ONE
                    }
                });
                evaluate(sum, &coeffs, &p)
            })
            .sum();
        assert_eq!(total, evaluate(sum, &coeffs, &point[..k]));
    }
}

#[test]
fn round_message_coupling() {
    let mut rng = ChaCha12Rng::from_seed([12; 32]);
    // For any two private round polynomials, translate independent masks
    // bijectively to obtain exactly the same public polynomial. Its linear
    // coefficient is fixed by the running public claim and higher powers.
    for (vars, cubic) in [(12, true), (6, false), (17, false), (10, true)] {
        let rho = random(&mut rng);
        let mut public = random(&mut rng);
        let mut private = [random(&mut rng), random(&mut rng)];
        for _ in 0..vars {
            let mut draw = || {
                [
                    random(&mut rng),
                    random(&mut rng),
                    if cubic { random(&mut rng) } else { E::ZERO },
                ]
            };
            let simulated = draw();
            let r = random(&mut rng);
            for claim in &mut private {
                let hidden = [
                    random(&mut rng),
                    random(&mut rng),
                    if cubic { random(&mut rng) } else { E::ZERO },
                ];
                let correction = (public + *claim) * rho.inv();
                let mask = from_fn(|i| (simulated[i] + hidden[i]) * rho.inv());
                for x in [E::ZERO, E::ONE, E::new(2, 0, 0), E::new(3, 0, 0), r] {
                    assert_eq!(
                        step(*claim, hidden, x) + rho * step(correction, mask, x),
                        step(public, simulated, x)
                    );
                }
                *claim = step(*claim, hidden, r);
            }
            public = step(public, simulated, r);
        }
    }
}

fn chi(v: &[E; 25], i: usize) -> E {
    v[i] + (E::ONE + v[shift(i, 1)]) * v[shift(i, 2)]
}
#[test]
fn masked_chi_and_product_identity() {
    let mut rng = ChaCha12Rng::from_seed([7; 32]);
    for _ in 0..24 {
        let hats: [E; 25] = from_fn(|_| random(&mut rng));
        for _ in 0..2 {
            let b: [E; 25] = from_fn(|_| random(&mut rng));
            let m: [E; 25] = from_fn(|i| b[i] + hats[i]);
            for i in 0..25 {
                let j = shift(i, 1);
                let k = shift(i, 2);
                let product = m[j] * m[k];
                let delta = m[i] + (E::ONE + hats[j]) * m[k] + hats[k] * m[j] + product;
                assert_eq!(chi(&b, i), chi(&hats, i) + delta);
                assert_ne!(chi(&b, i), chi(&hats, i) + delta + E::ONE);
            }
        }
    }
}

use super::{
    GkrKeccakMembership, KeccakMode, Secret, Statement,
    reduction::{Channel, Reader, dot, reduce},
};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsError, Poseidon2Rate4};

// Simulator for the arithmetic transcript in the ideal hiding-commitment
// model, given public roots. It never receives a witness or a mask table.
struct Simulator {
    rng: ChaCha12Rng,
    tape: Vec<E>,
    final_sumcheck: bool,
}
impl Channel for Simulator {
    fn exchange<const N: usize>(&mut self, v: [E; N]) -> Result<[E; N], PcsError> {
        let sent = if self.final_sumcheck {
            v
        } else {
            from_fn(|_| random(&mut self.rng))
        };
        self.tape.extend(sent);
        Ok(sent)
    }
    fn folded_rows(&mut self, weights: &[E], target: E, _: E) -> Vec<[E; 2]> {
        self.final_sumcheck = true;
        let mut folded: Vec<E> = weights.iter().map(|_| random(&mut self.rng)).collect();
        // Sample uniformly on the single public affine hyperplane.
        if let Some(i) = weights.iter().position(|&w| w != E::ZERO) {
            let delta = (dot(&folded, weights) + target) * weights[i].inv();
            folded[i] += delta;
        }
        assert_eq!(dot(&folded, weights), target);
        folded
            .into_iter()
            .zip(weights)
            .map(|(x, &w)| [x, w])
            .collect()
    }
}

#[test]
fn ideal_transcript_replay() -> Result<(), PcsError> {
    type Suite = Poseidon2Rate4;
    let roots =
        [0, 1].map(|i| <Suite as HashSuite>::Sponge::leaf(&[starkryoshka_leanpcs::K(i); 64]));
    let statement = |k| -> Result<Statement, PcsError> {
        let witness = Secret {
            secret: [k; 32],
            siblings: vec![[9; 32]; 32],
            path_bits: vec![true; 32],
        };
        GkrKeccakMembership::statement(KeccakMode::Keccak256, &witness)
            .ok_or(PcsError::CommittedSize)
    };
    let mut previous = Vec::new();
    for secret in [1, 2] {
        let s = statement(secret)?;
        let mut sim = Simulator {
            rng: ChaCha12Rng::from_seed([123; 32]),
            tape: vec![],
            final_sumcheck: false,
        };
        let claims = reduce::<Suite>(&s, roots[0], roots[1], &mut sim)?;
        let mut reader = Reader(&sim.tape);
        assert_eq!(
            claims,
            reduce::<Suite>(&s, roots[0], roots[1], &mut reader)?
        );
        assert_eq!(reader.0.len(), 0);
        // The final 12 quadratic rounds and terminal value depend on
        // public data. Every earlier message uses the same uniform tape.
        sim.tape.truncate(sim.tape.len() - 25);
        if !previous.is_empty() {
            assert_eq!(previous, sim.tape);
        }
        previous = sim.tape;
    }
    Ok(())
}
