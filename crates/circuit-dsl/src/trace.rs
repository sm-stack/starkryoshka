use super::{BLOCK, Fp, GATED, LANES, ROUNDS, ROWS, SIZE, WIDTH, key, matrix, partial, slot};

/// Host-side trace with zeros outside the permutation.
pub struct Trace {
    /// Logical witness before WHIR expansion.
    pub witness: Vec<Fp>,
    /// Public output words.
    pub output: [Fp; 4],
}

impl Trace {
    /// Assign every state and seventh power, including the final state.
    #[must_use]
    pub fn build(input: [Fp; 4]) -> Self {
        let mut witness = vec![Fp::ZERO; SIZE];
        let mut state = [Fp::ZERO; LANES];
        state[..4].copy_from_slice(&input);
        for t in 0..=ROUNDS {
            let internal = t != 0 && partial(t - 1);
            state = core::array::from_fn(|i| {
                (0..LANES)
                    .map(|j| matrix(internal, i, j) * state[j])
                    .sum::<Fp>()
                    + key(t, i)
            });
            for (l, v) in state.iter_mut().enumerate() {
                let at = 16 * t + l;
                let y = v.pow(7);
                witness[GATED + at] = *v;
                witness[GATED + BLOCK + at] = y;
                if t < ROUNDS && (!partial(t) || l == 0) {
                    *v = y;
                }
            }
        }
        Self {
            witness,
            output: [state[0], state[1], state[2], state[3]],
        }
    }
    /// Round constants at the slots of the first input column.
    #[must_use]
    pub fn setup() -> Vec<Fp> {
        let mut fixed = vec![Fp::ZERO; SIZE];
        for t in 0..ROUNDS {
            for l in 0..LANES {
                fixed[GATED + 16 * t + l] = key(t, l);
            }
        }
        fixed
    }
    /// Gather one gate column from a table in witness order.
    #[must_use]
    pub fn column(table: &[Fp], column: usize) -> Vec<starkryoshka_field::Ef> {
        (0..ROWS).map(|r| table[slot(column, r)].into()).collect()
    }
    /// Gate columns in terminal order.
    #[must_use]
    pub fn columns(&self) -> Vec<Vec<starkryoshka_field::Ef>> {
        (0..WIDTH).map(|c| Self::column(&self.witness, c)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{WIRES, decode, encode, fixed, hash, terms, wiring};
    use starkryoshka_field::Ef;
    use starkryoshka_gkr::{
        Config, Error, Statement, WrapMode,
        mle::mle_eval,
        zerocheck::{self, Gates},
    };
    use starkryoshka_transcript::Keccak256Hasher as K;

    const INPUT: [Fp; 4] = [
        Fp::ONE,
        Fp::from_u64(0x1234_5678_9abc_def0),
        Fp::from_u64(0xfeed_face),
        Fp::MINUS_ONE,
    ];

    fn gates(trace: &Trace) -> Result<(), Error> {
        let relation = Gates {
            width: 8,
            terms: &terms(),
        };
        let config = Config {
            n: 12,
            mode: WrapMode::NonZk,
            context: [8; 32],
        };
        let cols = trace.columns();
        let refs: Vec<_> = cols.iter().map(Vec::as_slice).collect();
        let masks = Statement::Gates(relation).pack_masks(12, config.mode, &mut [])?;
        zerocheck::prove::<K>(config, relation, &refs, masks).map(|_| ())
    }
    fn linked(trace: &Trace, input: [Fp; 4], output: [Fp; 4]) -> bool {
        let Ok(mut w) = Box::<[Ef; WIRES]>::try_from(vec![Ef::ZERO; WIRES].into_boxed_slice())
        else {
            return false;
        };
        let coins = [
            Ef([1729, 3, 5].map(Fp::from_u64)),
            Ef([88, 1, 99].map(Fp::from_u64)),
        ];
        let [constants, public] = wiring(input, output, coins, &mut w);
        let sum: Ef = w
            .iter()
            .zip(&trace.witness[GATED..])
            .map(|(&a, &b)| a * b)
            .sum();
        let setup: Ef = w
            .iter()
            .zip(&Trace::setup()[GATED..])
            .map(|(&a, &b)| a * b)
            .sum();
        setup == constants && sum == constants + public
    }

    #[test]
    fn native_permutation() {
        for input in [INPUT, [Fp::ZERO; 4], [Fp::MINUS_ONE; 4]] {
            let t = Trace::build(input);
            assert_eq!(t.output, hash(input));
            assert_eq!(gates(&t), Ok(()));
            assert!(linked(&t, input, t.output));
            assert!(!linked(&t, input, [Fp::ZERO; 4]));
            assert!(!linked(&t, [Fp::ONE; 4], t.output));
            assert!(t.witness[..GATED].iter().all(|&x| x == Fp::ZERO));
        }
        assert!(decode(&[255; 32]).is_none());
        assert_eq!(decode(&encode(INPUT)), Some(INPUT));
    }

    #[test]
    fn setup_agrees() {
        let column = Trace::column(&Trace::setup(), 0);
        let r = core::array::from_fn(|i| Ef([3 + i as u64, 2, 9].map(Fp::from_u64)));
        assert_eq!(fixed(&r), mle_eval(&column, &r));
    }

    // Every used cell appears in a gate or a transition. The unused lanes
    // and instances only have to satisfy their own seventh power.
    #[test]
    fn reject_single_cell_changes() {
        let mut t = Trace::build(INPUT);
        for round in 0..=ROUNDS {
            for lane in 0..LANES {
                let i = GATED + 16 * round + lane;
                t.witness[i] += Fp::ONE;
                assert!(!linked(&t, INPUT, t.output));
                t.witness[i] -= Fp::ONE;
            }
        }
        for i in [GATED, GATED + 16 * 30, GATED + BLOCK + 16 * 7 + 5, SIZE - 1] {
            t.witness[i] += Fp::ONE;
            assert_eq!(gates(&t), Err(Error::Relation));
            t.witness[i] -= Fp::ONE;
        }
    }
}
