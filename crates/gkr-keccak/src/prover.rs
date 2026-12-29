//! Bit-packed round traces. These contain private witness data.
pub(super) mod kernels;
use super::{GkrKeccakMembership, RC, ROT, Secret, Statement, batch_log, pi, shift};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;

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
    /// W in LSB-first (z, instance, lane) order.
    #[must_use]
    pub fn witness_bits(&self) -> Vec<u64> {
        let n = self.table.len() * 64;
        let mut out = vec![0; 32 * n];
        out.par_chunks_mut(n).enumerate().for_each(|(l, col)| {
            for (dst, row) in col.as_chunks_mut::<64>().0.iter_mut().zip(&self.table) {
                for (z, v) in dst.iter_mut().enumerate() {
                    *v = (row[l] >> z) & 1;
                }
            }
        });
        out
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
struct Writer<'a> {
    batch: &'a KeccakBatch,
    stream: Vec<E>,
    data: Vec<E>,
    free: Vec<u64>,
}
impl Channel for Writer<'_> {
    fn exchange<const N: usize>(&mut self, v: [E; N]) -> Result<[E; N], PcsError> {
        self.stream.extend(v);
        Ok(v)
    }
    fn masks(&self) -> &[E] {
        &self.data
    }
    fn folded_rows(&mut self, weights: &[E], _: E, gamma: E) -> Vec<[E; 2]> {
        (0..SIZE)
            .map(|i| [self.data[i] + gamma * self.data[i + SIZE], weights[i]])
            .collect()
    }
    fn free(&self) -> &[u64] {
        &self.free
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
    mut mark: impl FnMut(),
) -> Result<Proof<H>, PcsError> {
    let mut rng = ChaCha12Rng::from_seed(seed);
    let mut bits = batch.witness_bits();
    let n = bits.len() / 32;
    let free: Vec<u64> = (0..n).map(|_| rng.next_u64()).collect();
    bits[31 * n..].copy_from_slice(&free);
    let witness = masked(bits, &mut rng);
    let mut data: Vec<E> = (0..2 * SIZE)
        .map(|_| E::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
        .collect();
    for [a, b, c] in triples() {
        data[c] = data[a] * data[b];
    }
    let packed = data
        .iter()
        .flat_map(|x| {
            let [a, b, c] = x.limbs();
            [a, b, c, 0]
        })
        .collect();
    let packed = masked(packed, &mut rng);
    mark();
    // Finish both layouts in stream order before scheduling independent trees.
    let (w, masks) = rayon::join(|| commit::<H>(witness), || commit::<H>(packed));
    let (w, masks) = (w?, masks?);
    mark();
    let roots = [w.root(), masks.root()];
    let mut writer = Writer {
        batch,
        stream: vec![],
        data,
        free,
    };
    let [input, aux] = reduce::<H>(s, roots[0], roots[1], &mut writer)?;
    mark();
    let (w, m) = rayon::join(
        || open(w, &input.point, input.value),
        || open(masks, &aux.point, aux.value),
    );
    let openings = [w?, m?];
    Ok(Proof {
        roots,
        stream: writer.stream,
        openings,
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
/// The full simulation argument is pending. Use synthetic inputs only.
///
/// # Errors
/// Rejects malformed witnesses, randomness failures and protocol errors.
pub fn prove<H: HashSuite>(s: &Statement, w: &Secret) -> Result<Proof<H>, Error> {
    let batch = KeccakBatch::membership(s, w).ok_or(Error::Witness)?;
    let mut seed = [0; 32];
    getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
    build::<H>(s, &batch, seed, || {}).map_err(Error::Protocol)
}
