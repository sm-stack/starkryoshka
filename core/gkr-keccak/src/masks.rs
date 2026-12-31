//! Arithmetic simulation, reconstruction and linear opening-view tests.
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
    for (vars, cubic) in [(15, true), (6, false), (12, false), (8, true)] {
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
    GkrKeccakMembership, KeccakMode, Secret, eq_kernel,
    prover::{KeccakBatch, Writer, blind_column, weight_levels},
    reduction::{Channel, Reader, dot, full_rank, reduce},
};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{Duplex, HashSuite, K, PcsError, Poseidon2Rate4};

pub(crate) struct Reconstruction {
    pub data: Vec<E>,
    pub finalizing: bool,
    ready: bool,
    real_words: Vec<u64>,
    free: usize,
    fake: Vec<u64>,
    tape: Vec<E>,
    cursor: usize,
    difference: Vec<E>,
    rng: ChaCha12Rng,
}
impl Reconstruction {
    // Solve all 64 right hand sides in parallel. Match the two independent
    // parity slices separately, so the first final g(0) agrees as well.
    pub fn fit_slices(&mut self, eq: &[E]) {
        let free = self.free;
        // The first 512 padding positions in each parity suffice for
        // indexed admission. Include all cells in the right-hand side.
        for h in 0..2 {
            let mut rows = vec![vec![0u64; 9]; 192];
            for k in (h..eq.len()).step_by(2) {
                for (j, x) in eq[k].limbs().into_iter().enumerate() {
                    for bit in 0..64 {
                        if (x >> bit) & 1 == 0 {
                            continue;
                        }
                        let row = &mut rows[64 * j + bit];
                        if (free..free + 1024).contains(&k) {
                            row[(k - free) / 128] |= 1 << ((k / 2) % 64);
                        }
                        row[8] ^= self.real_words[k] ^ self.fake[k];
                    }
                }
            }
            let mut pivots = vec![];
            for c in 0..512 {
                let n = pivots.len();
                let set = |row: &Vec<u64>| row[c / 64] >> (c % 64) & 1 != 0;
                if let Some(i) = rows[n..].iter().position(set) {
                    rows.swap(n, n + i);
                    let pivot = rows[n].clone();
                    for (j, row) in rows.iter_mut().enumerate() {
                        if j != n && set(row) {
                            for (x, y) in row.iter_mut().zip(&pivot) {
                                *x ^= y;
                            }
                        }
                    }
                    pivots.push(c);
                    if pivots.len() == 192 {
                        break;
                    }
                }
            }
            assert_eq!(pivots.len(), 192);
            for (&c, row) in pivots.iter().zip(rows) {
                self.real_words[free + 2 * c + h] ^= row[8];
            }
        }
    }

    pub fn fit_z(&mut self, weights: Vec<E>, r: &[E]) {
        if !self.ready {
            return;
        }
        let size = self.data.len() / 2;
        let stride = weights.len() / size;
        let levels = weight_levels(weights, r);
        let dim = 6 * (r.len() - 1);
        let mut matrix = vec![vec![K::ZERO; 193]; dim];
        for j in 0..192 {
            let block = if stride == 16 {
                1 << (j % 3)
            } else {
                1 + j % 3
            };
            let i = stride * ((j * 997) % size) + 1 + 2 * block;
            for (row, x) in matrix.iter_mut().zip(blind_column(i, &levels, r)) {
                row[j] = x;
            }
        }
        assert_eq!(self.difference[0], E::ZERO);
        for (row, v) in matrix.iter_mut().zip(
            self.difference[1..2 * r.len() - 1]
                .iter()
                .flat_map(|x| x.limbs()),
        ) {
            row[192] = K(v);
        }
        let mut pivots = vec![];
        for c in 0..192 {
            let n = pivots.len();
            if let Some(i) = matrix[n..].iter().position(|v| v[c] != K::ZERO) {
                matrix.swap(n, n + i);
                let inv = matrix[n][c].inv();
                for x in &mut matrix[n] {
                    *x = *x * inv;
                }
                let pivot = matrix[n].clone();
                for (j, row) in matrix.iter_mut().enumerate() {
                    let f = row[c];
                    if j != n {
                        for (x, &y) in row.iter_mut().zip(&pivot) {
                            *x = *x + f * y;
                        }
                    }
                }
                pivots.push(c);
                if pivots.len() == dim {
                    break;
                }
            }
        }
        assert_eq!(pivots.len(), dim);
        for (j, row) in pivots.into_iter().zip(matrix) {
            let value = &mut self.data[size + (j * 997) % size];
            let mut x = value.limbs();
            x[j % 3] ^= row[192].limb();
            *value = E::new(x[0], x[1], x[2]);
        }
    }
}

// Generate an ideal-root transcript with no witness. The random packed
// table supplies both independent parity slices. The final sumcheck uses
// a dummy M satisfying the single public equation.
struct Simulation(Reconstruction);
impl Channel for Simulation {
    fn public_exchange<const N: usize>(&mut self, values: [E; N]) -> Result<[E; N], PcsError> {
        self.0.tape.extend(values);
        Ok(values)
    }
    fn masks(&self) -> &[E] {
        &self.0.data
    }
    fn packed(&self) -> &[u64] {
        &self.0.fake
    }
    fn exchange<const N: usize>(&mut self, v: [E; N]) -> Result<[E; N], PcsError> {
        let s = &mut self.0;
        let out = if N == 64 || s.finalizing {
            v
        } else {
            from_fn(|_| random(&mut s.rng))
        };
        s.tape.extend(out);
        Ok(out)
    }
    fn simulate_final(&mut self, m: &[E], v: E) {
        let s = &mut self.0;
        let i = m.iter().position(|&a| a != E::ZERO).unwrap_or(0);
        let delta = (dot(m, &s.data) + v) * m[i].inv();
        s.data[i] += delta;
        s.finalizing = true;
    }
}
struct Fit<'a>(&'a KeccakBatch, &'a mut Reconstruction);
impl Channel for Fit<'_> {
    fn masks(&self) -> &[E] {
        &self.1.data
    }
    fn packed(&self) -> &[u64] {
        &self.1.real_words
    }
    fn table(&self) -> &[[u64; 32]] {
        &self.0.table
    }
    fn inputs(&self) -> &[[u64; 25]] {
        &self.0.inputs
    }
    fn outputs(&self) -> &[[u64; 25]] {
        self.0.outputs()
    }
    fn intermediate(&self, r: usize) -> &[[u64; 25]] {
        &self.0.intermediates[r]
    }
    fn reconstruction(&mut self) -> Option<&mut Reconstruction> {
        Some(self.1)
    }
    fn exchange<const N: usize>(&mut self, v: [E; N]) -> Result<[E; N], PcsError> {
        let s = &mut *self.1;
        let out = from_fn(|i| s.tape[s.cursor + i]);
        s.cursor += N;
        if s.finalizing {
            s.difference.extend(v.iter().zip(out).map(|(&a, b)| a + b));
        }
        Ok(out)
    }
}

#[test]
fn simulated_tape_reconstructs_real_prover() -> Result<(), PcsError> {
    for depth in [0, 4, 32] {
        for mode in [KeccakMode::Keccak256, KeccakMode::Shake256_320] {
            let witness = Secret {
                secret: [42; 32],
                siblings: vec![[3; 32]; depth],
                path_bits: (0..depth).map(|i| i % 3 == 0).collect(),
            };
            simulated_tape_reconstructs_real_prover_case::<Poseidon2Rate4>(mode, &witness)?;
            simulated_tape_reconstructs_real_prover_case::<starkryoshka_leanpcs::Shake256_320>(
                mode, &witness,
            )?;
        }
    }
    Ok(())
}
fn simulated_tape_reconstructs_real_prover_case<H: HashSuite>(
    mode: KeccakMode,
    witness: &Secret,
) -> Result<(), PcsError> {
    let s = GkrKeccakMembership::statement(mode, witness).ok_or(PcsError::CommittedSize)?;
    let batch = KeccakBatch::membership(&s, witness).ok_or(PcsError::CommittedSize)?;
    reconstruct::<H>(&Relation::Membership(&s), &batch)
}

enum Relation<'a> {
    Membership(&'a crate::Statement),
    Indexed(&'a crate::blueprint::Blueprint, &'a [u64]),
    Circuit(&'a crate::blueprint::Blueprint, &'a [u64]),
}
impl Relation<'_> {
    fn run<H: HashSuite>(
        &self,
        root: H::Root,
        io: &mut impl Channel,
    ) -> Result<starkryoshka_leanpcs::PcsClaim<H>, PcsError> {
        match self {
            Self::Membership(s) => reduce::<H>(s, root, io),
            Self::Indexed(bp, public) => bp.preprocess::<H>()?.replay(public, root, io),
            Self::Circuit(bp, public) => {
                crate::reduction::reduce_blueprint::<H>(bp, public, root, io)
            }
        }
    }
}
#[test]
fn reconstruct_depth32_blueprints() -> Result<(), PcsError> {
    for spend in [false, true] {
        let (bp, w, p) =
            crate::circuit_tests::example(spend, 32, KeccakMode::Keccak256, [60, 37, 3])
                .map_err(|_| PcsError::CommittedSize)?;
        let batch = bp.batch(&w, &p).ok_or(PcsError::CommittedSize)?;
        reconstruct::<Poseidon2Rate4>(&Relation::Circuit(&bp, &p), &batch)?;
    }
    Ok(())
}
#[test]
fn reconstruct_indexed_circuit() -> Result<(), PcsError> {
    let (bp, w, p) = crate::circuit_tests::example(true, 32, KeccakMode::Keccak256, [60, 37, 3])
        .map_err(|_| PcsError::CommittedSize)?;
    let batch = bp.batch(&w, &p).ok_or(PcsError::CommittedSize)?;
    reconstruct::<starkryoshka_leanpcs::Poseidon2Goldilocks>(&Relation::Indexed(&bp, &p), &batch)
}
#[test]
#[cfg_attr(debug_assertions, ignore = "replay four large reductions in release")]
fn reconstruct_indexed_half_share() -> Result<(), PcsError> {
    reconstruct_large::<starkryoshka_leanpcs::Poseidon2Goldilocks>(2048, true)
}

#[test]
fn reconstruct_large_blueprints() -> Result<(), PcsError> {
    use starkryoshka_leanpcs::{Poseidon2Goldilocks, Shake256_320};
    for size in [256, 1024] {
        reconstruct_large::<Poseidon2Rate4>(size, false)?;
        reconstruct_large::<Poseidon2Goldilocks>(size, true)?;
        reconstruct_large::<Shake256_320>(size, false)?;
    }
    Ok(())
}

fn reconstruct_large<H: HashSuite>(size: usize, indexed: bool) -> Result<(), PcsError> {
    let mut c = crate::edsl::CircuitBuilder::new();
    let mut word = c.private_word64();
    for _ in 0..=size / 2 {
        word = c.keccak256(&[word])[0];
    }
    let bp = c.compile().map_err(|_| PcsError::CommittedSize)?;
    assert_eq!(bp.batch_size(), size);
    assert_eq!(
        bp.committed_n(),
        size.ilog2() as usize + if size == 256 { 9 } else { 8 }
    );
    let inputs = crate::blueprint::Inputs {
        words: vec![42],
        bits: vec![],
    };
    let batch = bp.batch(&inputs, &[]).ok_or(PcsError::CommittedSize)?;
    let relation = if indexed {
        Relation::Indexed(&bp, &[])
    } else {
        Relation::Circuit(&bp, &[])
    };
    reconstruct::<H>(&relation, &batch)
}

fn reconstruct<H: HashSuite>(relation: &Relation<'_>, batch: &KeccakBatch) -> Result<(), PcsError> {
    let root = H::Sponge::leaf(&[K::ONE; 64]);
    let mut rng = ChaCha12Rng::from_seed([77; 32]);
    let stride = batch.table.len().max(64);
    let len = crate::packed_len(stride);
    let size = len
        / if crate::half_share(len.ilog2() as usize) {
            8
        } else {
            2
        };
    let width = if stride >= 256 { 30 } else { 32 };
    let mut sim = Simulation(Reconstruction {
        free: width * stride,
        data: (0..2 * size).map(|_| random(&mut rng)).collect(),
        finalizing: false,
        ready: false,
        real_words: vec![0; len],
        fake: (0..len).map(|_| rng.next_u64()).collect(),
        tape: vec![],
        cursor: 0,
        difference: vec![],
        rng,
    });
    let claim = relation.run::<H>(root, &mut sim)?;
    let mut rec = sim.0;

    for (j, row) in batch.table.iter().enumerate() {
        for (l, &word) in row.iter().take(width).enumerate() {
            rec.real_words[stride * l + j] = word;
        }
    }
    rec.data.fill(E::ZERO);
    // The dummy projections are fixed after the product coins. Recompute
    // their earlier round masks with the same simulated tape.
    for _ in 0..2 {
        rec.cursor = 0;
        rec.finalizing = false;
        rec.difference.clear();
        assert_eq!(claim, relation.run::<H>(root, &mut Fit(batch, &mut rec))?);
        rec.ready = true;
    }
    let mut real = Writer {
        batch,
        data: rec.data,
        packed: rec.real_words,
        stream: vec![],
    };
    assert_eq!(claim, relation.run::<H>(root, &mut real)?);
    assert_eq!(real.stream, rec.tape);
    assert_eq!(claim, relation.run::<H>(root, &mut Reader(&real.stream))?);
    Ok(())
}

#[test]
fn ring_switch_hides_both_parity_slices() {
    let mut rng = ChaCha12Rng::from_seed([39; 32]);
    for batch in [64, 256, 1024, 2048, 4096, 8192, 16384, 32768, 65536] {
        let log = crate::packed_len(batch).ilog2() as usize;
        let free = batch * if batch >= 256 { 30 } else { 32 };
        let mut point: Vec<_> = (0..log).map(|_| random(&mut rng)).collect();
        for admitted in [true, false] {
            if !admitted {
                point[log - 1] = E::ZERO;
            }
            let eq = eq_kernel(&point);
            for h in 0..2 {
                let slice = eq[free + h..].iter().step_by(2).take(512).copied();
                assert_eq!(full_rank(slice), admitted, "batch={batch} parity={h}");
            }
        }
    }
}

use super::prover::{lane_column, rank};
#[test]
fn l4_odd_lane_rank_on_combined_opening() -> Result<(), PcsError> {
    for depth in [0, 4, 32] {
        for mode in [KeccakMode::Keccak256, KeccakMode::Shake256_320] {
            let witness = Secret {
                secret: [42; 32],
                siblings: vec![[3; 32]; depth],
                path_bits: (0..depth).map(|i| i % 3 == 0).collect(),
            };
            l4_odd_lane_rank_on_combined_opening_case::<Poseidon2Rate4>(mode, &witness)?;
            l4_odd_lane_rank_on_combined_opening_case::<starkryoshka_leanpcs::Shake256_320>(
                mode, &witness,
            )?;
        }
    }
    Ok(())
}
fn l4_odd_lane_rank_on_combined_opening_case<H: HashSuite>(
    mode: KeccakMode,
    w: &Secret,
) -> Result<(), PcsError> {
    use starkryoshka_leanvm_verifier::pcs::Transcript;
    let s = GkrKeccakMembership::statement(mode, w).ok_or(PcsError::CommittedSize)?;
    let proof = super::prover::prove::<H>(&s, w).map_err(|_| PcsError::CommittedSize)?;
    let claim = reduce::<H>(&s, proof.root, &mut Reader(&proof.stream))?;
    let mut tr = Transcript::seeded(&proof.opening, H::claim_seed(&claim)?);
    let mut coins = vec![];
    for _ in 0..6 {
        tr.next_scalar()?;
        tr.next_scalar()?;
        coins.push(tr.sample());
    }
    assert!(!coins.contains(&E::ZERO));
    let lane = &claim.point[10..];
    assert_eq!(lane[0], E::ZERO);
    let odd = (1..64).step_by(2).map(|i| {
        let v = lane_column(i, lane, &coins);
        [2, 4, 6, 8, 10, 12]
            .into_iter()
            .flat_map(|j| v[j].limbs().map(K))
            .collect()
    });
    assert_eq!(rank(odd), 18);
    let mut coins: [E; 6] = coins.try_into().map_err(|_| PcsError::CommittedSize)?;
    assert!(super::prover::lane_guard(lane, &coins));
    assert!(!super::prover::lane_guard(lane, &[E::ONE; 6]));
    coins[5] = E::ZERO;
    assert!(!super::prover::lane_guard(lane, &coins));
    Ok(())
}

#[test]
fn small_opening_view_leaks_only_claim() {
    use starkryoshka_leanvm_verifier::opening::encode_rows;
    let mut rng = ChaCha12Rng::from_seed([9; 32]);
    let mut p: [E; 11] = from_fn(|_| random(&mut rng));
    p[4] = E::ONE;
    p[5] = E::ZERO;
    let coins: [E; 6] = from_fn(|_| random(&mut rng));
    let rows = eq_kernel(&p[..5]);
    let lanes = eq_kernel(&p[5..]);
    let mut encoded = vec![0; 32 * 32];
    for i in 0..32 {
        encoded[33 * i] = 1;
    }
    encode_rows(&mut encoded, 32, 5, 1);
    let column = |k: usize| {
        let (l, i) = (k / 32, k % 32);
        let v = lane_column(l, &p[5..], &coins);
        let mut view = vec![K::ZERO; 128 + 32 * 3];
        for (j, q) in [3, 19].into_iter().enumerate() {
            view[j * 64 + l] = K(encoded[32 * q + i]);
        }
        view[128 + 3 * i..131 + 3 * i].copy_from_slice(&v[12].limbs().map(K));
        view.extend(
            v[..12]
                .iter()
                .map(|&x| x * rows[i])
                .chain([lanes[l] * rows[i]])
                .flat_map(|x| x.limbs().map(K)),
        );
        view
    };
    let masks = rank((0..2048).filter(|k| k / 16 % 4 != 1).map(column));
    let all = rank((0..2048).map(column));
    assert_eq!(all - masks, 3); // one E claim, zero additional K dimensions
}

#[test]
fn paired_view_leaks_only_the_original_claim() {
    use starkryoshka_leanvm_verifier::opening::encode_rows;
    // Fix the public table, gamma, eta, the queries and the six coins.
    // Subtract the known public contribution. The remaining view is a
    // K-linear map of the pads and the entire private quadrant (W, M, Z).
    const N: usize = 10;
    const FREE: usize = 1 << (N - 7);
    const ROWS: usize = 2 * FREE;
    let mut basis = vec![0; ROWS * ROWS];
    for i in 0..ROWS {
        basis[(ROWS + 1) * i] = 1;
    }
    encode_rows(&mut basis, ROWS, N - 6, 1);
    let boundary = [1, 11, 5, 8, 3];
    let repeated = [1, 11, 5, 8, 1];
    let full = [1, 11, 5, 8, 3, 14, 6, 9];
    assert_eq!(boundary.len() + 3, FREE);
    assert_eq!(full.len(), FREE);
    for seed in [28, 53, 91] {
        let mut rng = ChaCha12Rng::from_seed([seed; 32]);
        let mut p: [E; N] = from_fn(|_| random(&mut rng));
        p[N - 7] = E::ONE;
        p[N - 6] = E::ZERO;
        let coins: [E; 6] = from_fn(|_| random(&mut rng));
        let eta = random(&mut rng);
        for two in [false, true] {
            let mut q: [E; N] = from_fn(|_| random(&mut rng));
            q[N - 7] = E::ZERO;
            if !two {
                q[N - 6] = E::ZERO;
            }
            let [a, b] = [p, q].map(|x| eq_kernel(&x[..N - 6]));
            let [u, v] = [p, q].map(|x| eq_kernel(&x[N - 6..]));
            for positions in [&boundary[..], &repeated, &full] {
                let queries: Vec<_> = positions.iter().map(|pos| ROWS + pos).collect();
                let admitted = queries.len() + 3 <= FREE;
                assert_eq!(super::prover::pad_rank(&q[..N - 7], &queries), admitted);
                let prefix = 64 * queries.len();
                let column = |k: usize| {
                    let (l, i) = (k / ROWS, k % ROWS);
                    let left = lane_column(l, &p[N - 6..], &coins);
                    let right = lane_column(l, &q[N - 6..], &coins);
                    let mut view = vec![K::ZERO; prefix + ROWS * 3];
                    for (j, &pos) in positions.iter().enumerate() {
                        view[j * 64 + l] = K(basis[ROWS * pos + i]);
                    }
                    view[prefix + 3 * i..][..3].copy_from_slice(&left[12].limbs().map(K));
                    let cross = v[l] * b[i];
                    if k / FREE % 4 == 1 {
                        assert_eq!(cross, E::ZERO);
                    }
                    view.extend(
                        (0..12)
                            .map(|j| left[j] * a[i] + eta * right[j] * b[i])
                            .chain([u[l] * a[i], cross])
                            .flat_map(|x| x.limbs().map(K)),
                    );
                    view
                };
                let pads = rank((0..1 << N).filter(|k| k / FREE % 4 != 1).map(column));
                let extra = rank((0..1 << N).map(column)) - pads;
                if admitted {
                    assert_eq!(extra, 3);
                } else {
                    // Negative control: no free rows remain for corrections.
                    assert!(extra > 3);
                }
            }
        }
    }
    assert!(!super::prover::pad_rank(&[E::ZERO; 4], &[35, 51]));
    assert!(!super::prover::pad_rank(&[E::ONE; 4], &[0; 14]));
}

#[test]
fn pad_corrections_vanish_on_the_actual_rs_domain() {
    use starkryoshka_leanvm_verifier::opening::encode_rows;
    let mut rng = ChaCha12Rng::from_seed([88; 32]);
    // Smallest free block, all three query counts, repeated positions
    // and multiple cosets. Compare the guard to the real WHIR encoder.
    let point: [E; 9] = from_fn(|_| random(&mut rng));
    for (t, rate) in [(130, 4), (176, 2), (345, 1)] {
        let size = 1024 << rate;
        let mut queries: Vec<usize> = (0..t).map(|i| (i * 997 + 19) % size).collect();
        queries[1] = queries[0];
        assert!(super::prover::pad_rank(&point, &queries));
        let mut message = vec![0; size * 8];
        for (j, poly) in super::prover::pad_polynomials(9, &queries)
            .iter()
            .enumerate()
        {
            for (i, c) in poly.iter().enumerate() {
                message[8 * i + j] = c.limb();
            }
        }
        encode_rows(&mut message, 8, 10, 0);
        for &q in &queries {
            assert_eq!(&message[q * 8..][..3], &[0; 3]);
        }
        assert!(message.iter().any(|&v| v != 0));
    }
}
