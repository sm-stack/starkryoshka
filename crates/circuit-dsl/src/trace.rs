use super::{
    BOXES, Fp, GL, LANES, MULT, PRODUCTS, QUERY, ROWS, SIZE, WIDTH, constant, index, matrix, reduce,
};

/// Host-side packed trace. Column zero is reserved for the mask opening.
pub struct Trace {
    /// Logical witness before WHIR expansion.
    pub witness: Vec<Fp>,
    /// Canonical permutation output.
    pub output: [u64; 4],
}

impl Trace {
    fn put(&mut self, block: usize, row: usize, value: Fp) {
        let start = if block < 16 {
            QUERY + block * LANES
        } else {
            ROWS + (block - 16) * LANES
        };
        self.witness[start + row] = value;
    }
    fn number(&mut self, row: usize, k: usize, value: u64) {
        let limb = |j: usize| Fp::from_u64((value >> (12 * j)) & 4095);
        self.put(18 + k, row, Fp::from_u64(value));
        for j in 0..6 {
            self.put(7 * k + j, row, limb(j));
        }
        self.put(7 * k + 6, row, limb(5) * Fp::from_u64(256));
        if k == 0 && row < PRODUCTS {
            return;
        }
        let gap = Fp::from_u64((1 << 28) - 1 - (value >> 36));
        let exc = Fp::from_u64(u64::from(value == GL - 1));
        let aux = gap.inv().unwrap_or_default() * Fp::from_u64(256);
        self.put(22 + 2 * k, row, aux);
        self.put(23 + 2 * k, row, exc);
        self.put(15 - k, row, limb(2) + Fp::from_u64(256) - exc - gap * aux);
    }
    fn product(&mut self, row: usize, a: u64, b: u64) -> u64 {
        let v = u128::from(a) * u128::from(b);
        let r = reduce(v);
        self.put(16, row, Fp::from_u64(a));
        self.put(17, row, Fp::from_u64(b));
        self.put(26, row, Fp::from_u128(v));
        self.number(
            row,
            0,
            u64::try_from(v / u128::from(GL)).unwrap_or_default(),
        );
        self.number(row, 1, r);
        r
    }
    /// Construct all four multiplication stages and the range histogram.
    #[must_use]
    pub fn build(input: [u64; 4]) -> Self {
        let mut t = Self {
            witness: vec![Fp::ZERO; SIZE],
            output: input,
        };
        for layer in 0..=30 {
            let state = t.output;
            for i in 0..4 {
                let id = index(layer, i);
                let rc = id.map_or(0, constant);
                let v = (0..4)
                    .map(|j| u128::from(matrix(layer, i, j)) * u128::from(state[j]))
                    .sum::<u128>()
                    + u128::from(rc);
                t.put(15, 4 * layer + i, Fp::from_u128(v / u128::from(GL)));
                let x = reduce(v);
                t.output[i] = if let Some(j) = id {
                    t.put(21, j, Fp::from_u64(rc));
                    t.number(PRODUCTS + j / 2, j % 2, x);
                    let x2 = t.product(4 * j, x, x);
                    let x4 = t.product(4 * j + 1, x2, x2);
                    let x3 = t.product(4 * j + 2, x2, x);
                    t.product(4 * j + 3, x4, x3)
                } else {
                    x
                };
            }
        }
        // Padding also carries canonical zero decompositions.
        for row in PRODUCTS + BOXES / 2..LANES {
            t.number(row, 0, 0);
            t.number(row, 1, 0);
        }
        for row in 0..LANES {
            t.put(20, row, t.witness[QUERY + 15 * LANES + row]);
        }
        for j in QUERY..QUERY + ROWS {
            let idx = usize::try_from(t.witness[j].to_canonical_limbs()[0]).unwrap_or_default();
            t.witness[MULT + idx] += Fp::ONE;
        }
        t
    }
    /// Fixed setup in the same address space as the witness.
    #[must_use]
    pub fn setup() -> Vec<Fp> {
        let mut fixed = vec![Fp::ZERO; SIZE];
        fixed[ROWS..ROWS + PRODUCTS].fill(Fp::ONE);
        for j in 0..BOXES {
            fixed[ROWS + 5 * LANES + j] = Fp::from_u64(constant(j));
        }
        fixed[MULT..MULT + ROWS].copy_from_slice(&Self::table());
        fixed
    }
    /// Identity table in natural row order.
    #[must_use]
    pub fn table() -> Vec<Fp> {
        (0..4096).map(Fp::from_u64).collect()
    }
    /// Materialize periodic GKR views of the packed 256-entry blocks.
    #[must_use]
    pub fn columns(&self) -> Vec<Vec<Fp>> {
        (0..WIDTH)
            .map(|b| {
                let mut block = vec![Fp::ZERO; LANES];
                if b == 27 {
                    block[..PRODUCTS].fill(Fp::ONE);
                } else {
                    let start = if b < 16 {
                        QUERY + b * LANES
                    } else {
                        ROWS + (b - 16) * LANES
                    };
                    block.copy_from_slice(&self.witness[start..start + LANES]);
                }
                block.repeat(ROWS / LANES)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{K, WIRES, decode, encode, fixed, identity, mul, permute, terms, wiring};
    use starkryoshka_gkr::{
        Config, Error, Statement, WrapMode, logup,
        mle::mle_eval,
        zerocheck::{self, Gates},
    };

    const INPUT: [u64; 4] = [1, 0x1234_5678_9abc_def0, 0xfeed_face, GL - 1];
    const CONFIG: Config = Config {
        n: 12,
        mode: WrapMode::NonZk,
        context: [8; 32],
    };

    fn gates(trace: &Trace) -> Result<(), Error> {
        let terms = terms();
        let relation = Gates {
            width: 28,
            terms: &terms,
        };
        let cols = trace.columns();
        let refs: Vec<_> = cols.iter().map(Vec::as_slice).collect();
        let masks = Statement::Gates(relation).pack_masks(12, CONFIG.mode, &mut [])?;
        zerocheck::prove::<K>(CONFIG, relation, &refs, masks).map(|_| ())
    }

    fn lookup(trace: &Trace) -> Result<(), Error> {
        let masks = Statement::Lookup.pack_masks(12, CONFIG.mode, &mut [])?;
        logup::prove::<K>(
            CONFIG,
            &trace.witness[MULT..MULT + ROWS],
            &Trace::table(),
            &trace.witness[QUERY..QUERY + ROWS],
            masks,
        )
        .map(|_| ())
    }

    fn linked(trace: &Trace, input: [u64; 4], output: [u64; 4]) -> bool {
        let mut scratch = vec![Fp::ZERO; WIRES];
        let Some(w) = scratch.first_chunk_mut::<WIRES>() else {
            return false;
        };
        let rhs = wiring(input, output, Fp::from_u64(1729), w);
        w.iter()
            .zip(&trace.witness[ROWS..])
            .map(|(&a, &b)| a * b)
            .sum::<Fp>()
            == rhs
    }

    #[test]
    fn native_and_fused() {
        assert_eq!(mul(GL - 1, GL - 1), 1);
        assert!(decode(encode([GL; 4])).is_none());
        assert_eq!(
            permute(INPUT),
            [
                0x16c9_3f7d_bb6b_05f8,
                0x7b01_80cd_569e_f5e0,
                0x969b_d2cb_244f_e6c1,
                0x7202_213b_1e99_b7b2
            ]
        );
        for input in [INPUT, [0; 4], [GL - 1; 4], [0, 1, 2, 3]] {
            let t = Trace::build(input);
            assert_eq!(t.output, permute(input));
            assert!(linked(&t, input, t.output));
            assert!(!linked(&t, input, [0; 4]));
            assert!(t.witness[..ROWS].iter().all(|&x| x == Fp::ZERO));
            assert_eq!(t.witness.len(), 16 * ROWS);
            assert_eq!(
                t.witness[MULT..MULT + ROWS].iter().copied().sum::<Fp>(),
                Fp::from_u64(4096)
            );
        }
    }

    #[test]
    fn setup_mles_agree() {
        let setup = Trace::setup();
        let r = core::array::from_fn::<_, 12, _>(|i| Fp::from_u64(3 + i as u64));
        let block = |start: usize| mle_eval(&setup[start..start + LANES], &r[..8]);
        assert_eq!(fixed(&r), [block(ROWS), block(ROWS + 5 * LANES)]);
        assert_eq!(identity(&r), mle_eval(&setup[MULT..MULT + ROWS], &r));
    }

    #[test]
    fn reject_product_and_sbox() {
        let mut t = Trace::build(INPUT);
        assert_eq!(gates(&t), Ok(()));
        for i in [ROWS + 10 * LANES, ROWS + 3 * LANES + 3] {
            t.witness[i] += Fp::ONE;
            assert_eq!(gates(&t), Err(Error::Relation));
            t.witness[i] -= Fp::ONE;
        }
        // A linear quotient affects the boundary even without changing a product.
        t.witness[ROWS + 4 * LANES] += Fp::ONE;
        assert!(!linked(&t, INPUT, t.output));
    }

    #[test]
    fn reject_limb_overflow() {
        let mut t = Trace::build(INPUT);
        assert_eq!(lookup(&t), Ok(()));
        for i in [QUERY, QUERY + 6 * LANES] {
            let saved = t.witness[i];
            t.witness[i] = Fp::from_u64(4096);
            assert_eq!(lookup(&t), Err(Error::Relation));
            t.witness[i] = saved;
        }
        // 16 is itself in the table. Keeping its scaled copy in range
        // instead breaks the quadratic gate batch.
        let high = QUERY + 5 * LANES + PRODUCTS;
        let change = Fp::from_u64(16) - t.witness[high];
        t.witness[high] += change;
        t.witness[ROWS + 2 * LANES + PRODUCTS] += change * Fp::from_u64(1 << 60);
        assert_eq!(gates(&t), Err(Error::Relation));
    }

    #[test]
    fn canonical_boundary() {
        let mut t = Trace::build(INPUT);
        let row = PRODUCTS;
        t.number(row, 1, GL - 1);
        assert_eq!(gates(&t), Ok(()));
        assert_eq!(t.witness[QUERY + 14 * LANES + row], Fp::from_u64(4095));
        t.number(row, 1, GL);
        assert_eq!(t.witness[QUERY + 14 * LANES + row], Fp::from_u64(4096));
        // Forging the p-1 exception to bring that query back in range fails.
        t.put(25, row, Fp::ONE);
        t.put(14, row, Fp::from_u64(4095));
        assert_eq!(gates(&t), Err(Error::Relation));
    }
}
