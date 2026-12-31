//! Bit-packed round traces. These contain private witness data.
pub(super) mod kernels;
use super::{GkrKeccakMembership, RC, Secret, Statement, batch_log, linear, round};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;

/// Unpadded permutation state in x + 5y order.
pub type State = [u64; 25];

/// A power-of-two batch with 4 to 65,536 independent instances.
pub struct KeccakBatch {
    pub(crate) inputs: Vec<State>,
    outputs: Vec<State>,
    pub(crate) intermediates: Vec<Vec<State>>,
    pub(crate) table: Vec<[u64; 32]>,
}
impl KeccakBatch {
    /// Trace arbitrary Keccak-f inputs. Reject unsupported batch sizes.
    #[must_use]
    pub fn trace(inputs: Vec<State>) -> Option<Self> {
        if !(4..=1 << crate::MAX_LOG_BATCH).contains(&inputs.len())
            || !inputs.len().is_power_of_two()
        {
            return None;
        }
        let mut outputs = inputs.clone();
        let mut intermediates = Vec::with_capacity(24);
        for rc in RC {
            let b: Vec<_> = outputs
                .par_iter_mut()
                .with_min_len(512)
                .map(|state| {
                    let b = linear(state);
                    *state = round(&b, rc);
                    b
                })
                .collect();
            intermediates.push(b);
        }
        let table = inputs
            .iter()
            .zip(&outputs)
            .map(|(a, d)| {
                let mut row = [0; 32];
                row[..25].copy_from_slice(a);
                row[26..30].copy_from_slice(&d[..4]);
                row
            })
            .collect();
        Some(Self {
            inputs,
            outputs,
            intermediates,
            table,
        })
    }
    /// Final permutation outputs in input order.
    #[must_use]
    pub fn outputs(&self) -> &[State] {
        &self.outputs
    }
    /// Construct the private table only for a matching statement.
    #[must_use]
    pub fn membership(public: &Statement, w: &Secret) -> Option<Self> {
        let mut inputs = Vec::new();
        let mut bits = Vec::new();
        let statement = GkrKeccakMembership::walk(public.mode, w, |input, path| {
            let mut a = [0; 25];
            for (slot, word) in a.iter_mut().zip(input.as_chunks().0) {
                *slot = u64::from_le_bytes(*word);
            }
            a[8] = u64::from(public.mode.suffix());
            a[16] = 1 << 63;
            inputs.push(a);
            bits.push(path);
        })?;
        if statement != *public {
            return None;
        }
        inputs.resize(1 << batch_log(public.depth), [0; 25]);
        let mut batch = Self::trace(inputs)?;
        for (row, path) in batch.table.iter_mut().zip(bits) {
            row[25] = 0u64.wrapping_sub(u64::from(path));
        }
        Some(batch)
    }
    /// Linear layer outputs for one round.
    #[must_use]
    pub fn intermediate(&self, r: usize) -> Option<&[State]> {
        self.intermediates.get(r).map(Vec::as_slice)
    }
}

use super::{
    E, Proof,
    binding::triples,
    reduction::{Channel, reduce},
};
use rand_chacha::{
    ChaCha12Rng,
    rand_core::{RngCore, SeedableRng},
};
use starkryoshka_leanpcs::{
    HashSuite, PcsError,
    prover::{Committed, commit, open},
};
pub(crate) struct Writer<'a> {
    pub(crate) batch: &'a KeccakBatch,
    pub(crate) stream: Vec<E>,
    pub(crate) data: Vec<E>,
    pub(crate) packed: Vec<u64>,
}
impl Channel for Writer<'_> {
    fn exchange<const N: usize>(&mut self, v: [E; N]) -> Result<[E; N], PcsError> {
        self.stream.extend(v);
        Ok(v)
    }
    fn masks(&self) -> &[E] {
        &self.data
    }
    fn packed(&self) -> &[u64] {
        &self.packed
    }
    fn table(&self) -> &[[u64; 32]] {
        &self.batch.table
    }
    fn intermediate(&self, r: usize) -> &[[u64; 25]] {
        &self.batch.intermediates[r]
    }
    fn inputs(&self) -> &[[u64; 25]] {
        &self.batch.inputs
    }
    fn outputs(&self) -> &[[u64; 25]] {
        &self.batch.outputs
    }
}
// Fill chunks in parallel from their own positions in the stream. The
// values are those of consecutive next_u64 calls over the whole range,
// including chunks that the closure fills without drawing.
fn random_chunks(
    rng: &mut ChaCha12Rng,
    out: &mut [u64],
    size: usize,
    fill: impl Fn(usize, &mut [u64], &mut dyn FnMut(&mut [u64])) + Sync,
) {
    let start = rng.get_word_pos();
    let at = |i: usize| start + 2 * i as u128;
    let shared = &*rng;
    out.par_chunks_mut(size).enumerate().for_each(|(i, chunk)| {
        fill(i, chunk, &mut |out| {
            let mut rng = shared.clone();
            rng.set_word_pos(at(i * size));
            for v in out {
                *v = rng.next_u64();
            }
        });
    });
    rng.set_word_pos(at(out.len()));
}

// Full Theorem 1 layout. Use a fresh stream for each proof.
pub(crate) fn masked(mut data: Vec<u64>, rng: &mut ChaCha12Rng) -> Vec<u64> {
    data.resize(data.len().max(1 << 14), 0);

    let mut out = vec![0; 4 * data.len()];
    let half = data.len() / 32;
    let size = half.min(1 << 12);
    random_chunks(rng, &mut out, size, |i, chunk, random| {
        let (block, offset) = (i * size / half, i * size % half);
        if block % 4 == 1 {
            chunk.copy_from_slice(&data[block / 4 * half + offset..][..size]);
        } else {
            random(chunk);
        }
    });
    out
}

pub(crate) fn build<H: HashSuite>(
    s: &Statement,
    batch: &KeccakBatch,
    seed: [u8; 32],
    mark: impl FnMut(),
) -> Result<Proof<H>, PcsError> {
    construct::<H>(batch, seed, mark, 30, triples(), |root, writer| {
        reduce::<H>(s, root, writer)
    })
}

pub(crate) fn build_blueprint<H: HashSuite>(
    bp: &crate::blueprint::Blueprint,
    public: &[u64],
    batch: &KeccakBatch,
    seed: [u8; 32],
) -> Result<Proof<H>, PcsError> {
    construct::<H>(
        batch,
        seed,
        || {},
        32,
        super::reduction::circuit_triples(bp.variables() - 6),
        |root, writer| super::reduction::reduce_blueprint::<H>(bp, public, root, writer),
    )
}
pub(crate) fn prepare<H: HashSuite>(
    batch: &KeccakBatch,
    seed: [u8; 32],
    mut mark: impl FnMut(),
    width: usize,
    products: Vec<[usize; 3]>,
    domain: Option<usize>,
) -> Result<(Committed<H>, Writer<'_>), PcsError> {
    let mut rng = ChaCha12Rng::from_seed(seed);
    let stride = batch.table.len().max(64);
    let len = crate::packed_len(stride);
    let half = crate::half_share(len.ilog2() as usize);
    let size = len / if half { 8 } else { 2 };
    let width = if stride >= 256 { 30 } else { width };
    let mut packed = vec![0; len];
    random_chunks(&mut rng, &mut packed, stride, |l, lane, random| {
        if l >= width || batch.table.len() < stride {
            random(lane);
        }
        if l < width {
            for (v, row) in lane.iter_mut().zip(&batch.table) {
                *v = row[l];
            }
        }
    });
    let mut limbs = vec![0; 6 * size];
    random_chunks(&mut rng, &mut limbs, 3 << 10, |_, chunk, random| {
        random(chunk);
    });
    let mut data: Vec<E> = limbs
        .as_chunks()
        .0
        .iter()
        .map(|&[a, b, c]| E::new(a, b, c))
        .collect();
    for [a, b, c] in products {
        data[c] = data[a] * data[b];
    }
    // Fill the physical order directly. Parity selects M or Z in
    // each limb block and selects an instance bit in witness blocks.
    let mut words = vec![0; len * if half { 2 } else { 4 }];
    let blocks = words.par_chunks_exact_mut(2 * size).enumerate();
    blocks.for_each(|(q, block)| {
        match crate::binding::block_index(half, q) {
            i @ 0..4 => block.copy_from_slice(&packed[2 * size * i..][..2 * size]),
            i @ 4..7 => {
                for (x, pair) in block.as_chunks_mut::<2>().0.iter_mut().enumerate() {
                    *pair = [data[x].limbs()[i - 4], data[x + size].limbs()[i - 4]];
                }
            }
            _ => {} // Unused eighth block has zero selector weight.
        }
    });
    if let Some(n) = domain {
        // Insert extra row bits just below the quadrant selectors.
        let old = words.len() / 32;
        let new = 1 << (n - 7);
        super::reduction::check(new >= old, PcsError::CommittedSize)?;
        if new > old {
            let mut padded = vec![0; 32 * new];
            for (src, dst) in words.chunks_exact(old).zip(padded.chunks_exact_mut(new)) {
                dst[..old].copy_from_slice(src);
            }
            words = padded;
        }
    }
    let layout = masked(words, &mut rng);
    mark();
    let c = commit::<H>(layout)?;
    mark();
    let writer = Writer {
        batch,
        stream: vec![],
        data,
        packed,
    };
    Ok((c, writer))
}

#[test]
fn parallel_layout_matches_sequential_stream() {
    let seed = [29; 32];
    for (skip, len) in [(0, 1 << 14), (3, 1 << 15)] {
        let data: Vec<u64> = (0..len).collect();
        let mut rngs = [0; 2].map(|_| ChaCha12Rng::from_seed(seed));
        for rng in &mut rngs {
            for _ in 0..skip {
                rng.next_u64();
            }
        }
        let [parallel, sequential] = &mut rngs;
        let mut expected: Vec<_> = (0..4 * len).map(|_| sequential.next_u64()).collect();
        let half = data.len() / 32;
        for (g, src) in data.chunks_exact(half).enumerate() {
            expected[(4 * g + 1) * half..][..half].copy_from_slice(src);
        }
        assert_eq!(masked(data, parallel), expected);
        assert_eq!(parallel.next_u64(), sequential.next_u64());
    }
}

// Lanes that the batch fills completely never draw their words. All later
// words must still come from their own positions in the stream.
#[test]
fn prepare_matches_sequential_stream() -> Result<(), PcsError> {
    let seed = [31; 32];
    // Batches of 4 are shorter than a lane, those of 64 and 256 fill it. The
    // last also narrows the table to 30 columns.
    for (count, width) in [(4, 32), (64, 30), (64, 32), (256, 32)] {
        let inputs = (0..count).map(|i| [i + 1; 25]).collect();
        let batch = KeccakBatch::trace(inputs).ok_or(PcsError::CommittedSize)?;
        let (_, writer) = prepare::<starkryoshka_leanpcs::Poseidon2Rate4>(
            &batch,
            seed,
            || {},
            width,
            vec![],
            None,
        )?;

        let mut rng = ChaCha12Rng::from_seed(seed);
        let stride = batch.table.len().max(64);
        let mut packed: Vec<_> = (0..writer.packed.len()).map(|_| rng.next_u64()).collect();
        for (j, row) in batch.table.iter().enumerate() {
            for l in 0..if stride >= 256 { 30 } else { width } {
                packed[l * stride + j] = row[l];
            }
        }
        assert_eq!(writer.packed, packed, "batch {count}, width {width}");
        for x in &writer.data {
            assert_eq!(x.limbs(), [0; 3].map(|_| rng.next_u64()));
        }
    }
    Ok(())
}

fn construct<H: HashSuite>(
    batch: &KeccakBatch,
    seed: [u8; 32],
    mut mark: impl FnMut(),
    width: usize,
    products: Vec<[usize; 3]>,
    reduce: impl FnOnce(H::Root, &mut Writer<'_>) -> Result<starkryoshka_leanpcs::PcsClaim<H>, PcsError>,
) -> Result<Proof<H>, PcsError> {
    let (c, mut writer) = prepare::<H>(batch, seed, &mut mark, width, products, None)?;
    let root = c.root();
    let claim = reduce(root, &mut writer)?;
    mark();
    let config = starkryoshka_leanpcs::schedule::<H>(claim.point.len())?;
    super::reduction::check(
        config.folds.first() == Some(&6) && config.fold_grind.first() == Some(&0),
        PcsError::WhirShape,
    )?;
    let opening = open(c, &claim.point, claim.value)?;
    let mut transcript =
        starkryoshka_leanvm_verifier::pcs::Transcript::seeded(&opening, H::claim_seed(&claim)?);
    let mut coins = [E::ZERO; 6];
    for coin in &mut coins {
        transcript.next_scalar()?;
        transcript.next_scalar()?;
        *coin = transcript.sample();
    }
    super::reduction::check(
        lane_guard(&claim.point[claim.point.len() - 6..], &coins),
        PcsError::MaskRank,
    )?;
    Ok(Proof {
        root,
        stream: writer.stream,
        opening,
    })
}
/// Failure during proof construction.
#[derive(Debug)]
pub enum Error {
    /// Public and private inputs are inconsistent.
    Witness,
    /// Operating-system randomness unavailable.
    Entropy,
    /// Arithmetic or opening failure.
    Protocol(PcsError),
}

/// Generate an experimental membership proof with fresh private randomness.
/// See the conditional simulation argument in the README. Use synthetic inputs only.
///
/// # Errors
/// Rejects malformed witnesses, randomness failures and protocol errors.
pub fn prove<H: HashSuite>(s: &Statement, w: &Secret) -> Result<Proof<H>, Error> {
    let batch = KeccakBatch::membership(s, w).ok_or(Error::Witness)?;
    let mut seed = [0; 32];
    getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
    build::<H>(s, &batch, seed, || {}).map_err(Error::Protocol)
}

// A column of the final sumcheck transcript as a K-linear function of Z.
// g(0) in the first round contains no Z. In the last round g(2) follows
// from g(0), the Boolean sum and the two nonzero terminal weights.
pub(crate) fn blind_column(
    mut i: usize,
    levels: &[Vec<E>],
    r: &[E],
) -> Vec<starkryoshka_leanpcs::K> {
    use starkryoshka_leanpcs::K;
    let mut col = vec![K::ZERO; 6 * (r.len() - 1)];
    let mut scale = E::ONE;
    for (j, (&x, w)) in r.iter().zip(levels).enumerate() {
        let one = i & 1 == 1;
        i >>= 1;
        let (a, b) = (w[2 * i], w[2 * i + 1]);
        if j != 0 && !one {
            col[6 * j - 3..6 * j].copy_from_slice(&(scale * a).limbs().map(K));
        }
        if j + 1 != r.len() {
            let t = E::GEN;
            let y = if one { t } else { E::ONE + t };
            col[6 * j..6 * j + 3].copy_from_slice(&(scale * y * (a + t * (a + b))).limbs().map(K));
        }
        scale *= if one { x } else { E::ONE + x };
    }
    col
}

pub(crate) fn weight_levels(weights: Vec<E>, r: &[E]) -> Vec<Vec<E>> {
    let mut levels = vec![weights];
    for (i, &x) in r[..r.len() - 1].iter().enumerate() {
        levels.push(
            levels[i]
                .as_chunks::<2>()
                .0
                .par_iter()
                .with_min_len(1024)
                .map(|&[a, b]| kernels::xor(a, kernels::mul(x, kernels::xor(a, b))))
                .collect(),
        );
    }
    levels
}

pub(crate) fn blind_rank(weights: Vec<E>, r: &[E], half: bool) -> bool {
    use starkryoshka_leanpcs::K;
    let levels = weight_levels(weights, r);
    if levels[r.len() - 1].contains(&E::ZERO) {
        return false;
    }
    let dim = 6 * (r.len() - 1);
    let mut basis = vec![vec![K::ZERO; dim]; dim];
    let mut rank = 0;
    // Spread pivots across both halves and all three limbs.
    for j in 0..768 {
        let stride = if half { 16 } else { 8 };
        let size = levels[0].len() / stride;
        let x = (j * 997) % size;
        let mut v = blind_column(
            stride * x + 1 + 2 * if half { 1 << (j % 3) } else { 1 + j % 3 },
            &levels,
            r,
        );
        for (i, b) in basis.iter_mut().enumerate() {
            let c = v[i];
            if c == K::ZERO {
                continue;
            }
            if b[i] == K::ZERO {
                let inv = c.inv();
                for (x, &y) in b[i..].iter_mut().zip(&v[i..]) {
                    *x = y * inv;
                }
                rank += 1;
                if rank == dim {
                    return true;
                }
                break;
            }
            for (x, &y) in v[i..].iter_mut().zip(&b[i..]) {
                *x = *x + c * y;
            }
        }
    }

    false
}

use super::eq_kernel;
use starkryoshka_leanpcs::K;
pub(super) fn lane_guard(lane: &[E], coins: &[E; 6]) -> bool {
    lane[0] == E::ZERO
        && !coins.contains(&E::ZERO)
        && rank((1..64).step_by(2).map(|i| {
            let v = lane_column(i, lane, coins);
            [2, 4, 6, 8, 10, 12]
                .into_iter()
                .flat_map(|j| v[j].limbs().map(K))
                .collect()
        })) == 18
}
pub(super) fn rank(columns: impl Iterator<Item = Vec<K>>) -> usize {
    let mut pivots: Vec<Option<Vec<K>>> = vec![];
    let mut rank = 0;
    for mut col in columns {
        pivots.resize(col.len(), None);
        for (i, pivot) in pivots.iter_mut().enumerate() {
            let c = col[i];
            if c == K::ZERO {
                continue;
            }
            if let Some(v) = pivot {
                for (x, &y) in col[i..].iter_mut().zip(&v[i..]) {
                    *x = *x + c * y;
                }
            } else {
                let inv = c.inv();
                for x in &mut col[i..] {
                    *x = *x * inv;
                }
                *pivot = Some(col);
                rank += 1;
                break;
            }
        }
    }
    rank
}

// Image of a unit vector under WHIR's six (constant, quadratic)
// messages and the complete contraction to the second oracle.
pub(super) fn lane_column(mut lane: usize, p: &[E], coins: &[E]) -> [E; 13] {
    let mut out = [E::ZERO; 13];
    let mut scale = E::ONE;
    let mut weights = eq_kernel(p);
    for (j, &r) in coins.iter().enumerate() {
        let even = lane.is_multiple_of(2);
        lane >>= 1;
        let (a, b) = (weights[2 * lane], weights[2 * lane + 1]);
        if even {
            out[2 * j] = scale * a;
        }
        out[2 * j + 1] = scale * (a + b);
        scale *= if even { E::ONE + r } else { r };
        weights = weights
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[a, b]| a + r * (a + b))
            .collect();
    }
    out[12] = scale;
    out
}

// Preserve the entire second row contraction in each lane, including all
// three K components. A common K-linear odd-lane correction then preserves
// both this condition and every queried RS evaluation.
pub(crate) fn batch_guard(
    masked: &[E],
    index: &[E],
    view: &starkryoshka_leanpcs::prover::OpeningView,
) -> bool {
    let split = masked.len() - 6;
    let lane = &masked[split..];
    masked[split - 1] == E::ONE
        && index[split - 1] == E::ZERO
        && lane_guard(lane, &view.coins)
        && lane
            .iter()
            .zip(view.coins)
            .all(|(&p, r)| p != E::ONE && p + r != E::ONE)
        && pad_rank(&index[..split - 1], &view.queries)
}

// In the normalized novel basis A_i, A_0 = X and
// A_i^2 = A_i + (root[i+1] / root[i]^2) A_{i+1}.
// Multiplication by X propagates a carry through the trailing one bits.
fn linear_factor(poly: &[K], shift: K, carries: &[K]) -> Vec<K> {
    let mut next = vec![K::ZERO; poly.len() + 1];
    for (j, &v) in poly.iter().enumerate() {
        next[j] = next[j] + shift * v;
        for (bit, &scale) in carries
            .iter()
            .take(j.trailing_ones() as usize + 1)
            .enumerate()
        {
            let dest = ((j >> bit) | 1) << bit;
            next[dest] = next[dest] + scale * v;
        }
    }
    next
}

pub(super) fn pad_rank(point: &[E], queries: &[usize]) -> bool {
    // Distinct RS rows are independent on the first t coefficients.
    // P, XP, X^2 P for P = product(X + query) vanish on every query.
    // Certify that their three evaluations span E on the free rows.
    if queries.len() + 3 > 1 << point.len() {
        return false;
    }
    let weights = eq_kernel(point);
    rank(pad_polynomials(point.len(), queries).iter().map(|poly| {
        let value: E = poly.iter().zip(&weights).map(|(&k, &w)| w * k).sum();
        value.limbs().map(K).to_vec()
    })) == 3
}

pub(super) fn pad_polynomials(log: usize, queries: &[usize]) -> [Vec<K>; 3] {
    let roots = starkryoshka_leanvm_verifier::subspace_roots(log);
    let mut carries = vec![K::ONE];
    for r in roots.windows(2) {
        carries.push(carries[carries.len() - 1] * r[1] * r[0].square().inv());
    }
    let mut poly = vec![K::ONE];
    for &q in queries {
        poly = linear_factor(&poly, K(q as u64), &carries);
    }
    let linear = linear_factor(&poly, K::ZERO, &carries);
    let quadratic = linear_factor(&linear, K::ZERO, &carries);
    [poly, linear, quadratic]
}
