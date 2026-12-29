//! Bit-packed round traces. These contain private witness data.
pub(super) mod kernels;
use super::{GkrKeccakMembership, RC, ROT, Secret, Statement, batch_log, pi, shift};
use alloc::{vec, vec::Vec};

/// Unpadded permutation state in x + 5y order.
pub type State = [u64; 25];

fn linear(a: &State) -> State {
    let c: [u64; 5] = core::array::from_fn(|x| (0..5).fold(0, |s, y| s ^ a[5 * y + x]));
    let mut b = [0; 25];
    for i in 0..25 {
        b[pi(i)] = (a[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(ROT[i]);
    }
    b
}
fn round(b: &State, rc: u64) -> State {
    let mut out = core::array::from_fn(|i| b[i] ^ (!b[shift(i, 1)] & b[shift(i, 2)]));
    out[0] ^= rc;
    out
}
/// A power-of-two batch with 4 to 64 independent instances.
pub struct KeccakBatch {
    pub(crate) states: Vec<Vec<State>>,
    pub(crate) intermediates: Vec<Vec<State>>,
    pub(crate) table: Vec<[u64; 32]>,
}
impl KeccakBatch {
    /// Trace arbitrary Keccak-f inputs. Reject unsupported batch sizes.
    #[must_use]
    pub fn trace(inputs: Vec<State>) -> Option<Self> {
        if !(4..=64).contains(&inputs.len()) || !inputs.len().is_power_of_two() {
            return None;
        }
        let mut states = vec![inputs];
        let mut intermediates = Vec::with_capacity(24);
        for (r, rc) in RC.into_iter().enumerate() {
            let b: Vec<_> = states[r].iter().map(linear).collect();
            states.push(b.iter().map(|v| round(v, rc)).collect());
            intermediates.push(b);
        }
        let table = states[0]
            .iter()
            .zip(&states[24])
            .map(|(a, d)| {
                let mut row = [0; 32];
                row[..25].copy_from_slice(a);
                row[26..30].copy_from_slice(&d[..4]);
                row
            })
            .collect();
        Some(Self {
            states,
            intermediates,
            table,
        })
    }
    /// Final permutation outputs in input order.
    #[must_use]
    pub fn outputs(&self) -> &[State] {
        &self.states[24]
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
    binding::{SIZE, triples},
    reduction::{Channel, reduce},
};
use rand_chacha::{
    ChaCha12Rng,
    rand_core::{RngCore, SeedableRng},
};
use starkryoshka_leanpcs::{
    HashSuite, PcsError,
    prover::{commit, open},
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
    fn state(&self, r: usize) -> &[[u64; 25]] {
        &self.batch.states[r]
    }
}
// Full Theorem 1 layout. Use a fresh stream for each proof.
pub(crate) fn masked(mut data: Vec<u64>, rng: &mut ChaCha12Rng) -> Vec<u64> {
    data.resize(data.len().max(1 << 14), 0);

    let mut out: Vec<_> = (0..4 * data.len()).map(|_| rng.next_u64()).collect();
    let half = data.len() / 32;
    for (g, src) in data.chunks_exact(half).enumerate() {
        out[(4 * g + 1) * half..][..half].copy_from_slice(src);
    }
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
        super::reduction::circuit_triples(),
        |root, writer| super::reduction::reduce_blueprint::<H>(bp, public, root, writer),
    )
}
fn construct<H: HashSuite>(
    batch: &KeccakBatch,
    seed: [u8; 32],
    mut mark: impl FnMut(),
    width: usize,
    products: Vec<[usize; 3]>,
    reduce: impl FnOnce(H::Root, &mut Writer<'_>) -> Result<starkryoshka_leanpcs::PcsClaim<H>, PcsError>,
) -> Result<Proof<H>, PcsError> {
    let mut rng = ChaCha12Rng::from_seed(seed);
    let mut packed: Vec<_> = (0..4096).map(|_| rng.next_u64()).collect();
    for (j, row) in batch.table.iter().enumerate() {
        for l in 0..width {
            packed[l * 64 + j] = row[l];
        }
    }
    let mut data: Vec<E> = (0..2 * SIZE)
        .map(|_| E::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
        .collect();
    for [a, b, c] in products {
        data[c] = data[a] * data[b];
    }
    // Each quarter shares the low bit with W's instance parity.
    // Interleave M and Z so this bit selects between the two.
    let mut words = packed.clone();
    for limb in 0..3 {
        for i in 0..SIZE {
            words.extend([data[i].limbs()[limb], data[i + SIZE].limbs()[limb]]);
        }
    }
    let layout = masked(words, &mut rng);
    mark();
    let c = commit::<H>(layout)?;
    mark();
    let root = c.root();
    let mut writer = Writer {
        batch,
        stream: vec![],
        data,
        packed,
    };
    let claim = reduce(root, &mut writer)?;
    mark();
    let opening = open(c, &claim.point, claim.value)?;
    let mut transcript =
        starkryoshka_leanvm_verifier::pcs::Transcript::seeded(&opening, H::claim_seed(&claim)?);
    let mut coins = [E::ZERO; 6];
    for coin in &mut coins {
        transcript.next_scalar()?;
        transcript.next_scalar()?;
        *coin = transcript.sample();
    }
    super::reduction::check(lane_guard(&claim.point[10..], &coins))?;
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
) -> [starkryoshka_leanpcs::K; 78] {
    use starkryoshka_leanpcs::K;
    let mut col = [K::ZERO; 78];
    let mut scale = E::ONE;
    for (j, (&x, w)) in r.iter().zip(levels).enumerate() {
        let one = i & 1 == 1;
        i >>= 1;
        let (a, b) = (w[2 * i], w[2 * i + 1]);
        if j != 0 && !one {
            col[6 * j - 3..6 * j].copy_from_slice(&(scale * a).limbs().map(K));
        }
        if j != 13 {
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
    for (i, &x) in r[..13].iter().enumerate() {
        levels.push(
            levels[i]
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&[a, b]| kernels::xor(a, kernels::mul(x, kernels::xor(a, b))))
                .collect(),
        );
    }
    levels
}

pub(crate) fn blind_rank(weights: Vec<E>, r: &[E]) -> bool {
    use starkryoshka_leanpcs::K;
    let levels = weight_levels(weights, r);
    if levels[13].contains(&E::ZERO) {
        return false;
    }
    let mut basis = vec![[K::ZERO; 78]; 78];
    let mut rank = 0;
    // Spread pivots across both halves and all three limbs.
    for j in 0..192 {
        let mut v = blind_column(8 * ((j * 997) % SIZE) + 3 + 2 * (j % 3), &levels, r);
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
                if rank == 78 {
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
