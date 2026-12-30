//! W uses a random low half and partners. T uses the kernel of the
//! fixed limb weights (1,Y²,Y,Y³) and four unconstrained partner slots.
use crate::{
    E, K,
    mask::{D, H_RUN, RUN, kernel_index, t_lane_masked, w_lane_masked},
};
use rand_chacha::{
    ChaCha12Rng,
    rand_core::{RngCore, SeedableRng},
};

const STREAM_W: u64 = 1 << 56;
const STREAM_T: u64 = 2 << 56;
pub(super) const STREAM_PADDING: u64 = 3 << 56;

pub(super) fn stream(key: &[u8; 32], number: u64) -> ChaCha12Rng {
    let mut rng = ChaCha12Rng::from_seed(*key);
    rng.set_stream(number);
    rng
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    Full,
    Pruned,
}

pub(super) fn masked_witness(data: &[K], key: &[u8; 32], layout: Layout) -> Vec<u64> {
    let mut table = vec![0; 4 * data.len()];
    let half = data.len() / 32;
    let full = layout == Layout::Full;
    for (lane, block) in table.chunks_exact_mut(2 * half).enumerate() {
        if !full && !w_lane_masked(lane) {
            continue;
        }
        let (lo, hi) = block.split_at_mut(half);
        let mut rng = stream(key, STREAM_W + lane as u64);
        for x in lo.iter_mut().take(if full { half } else { RUN }) {
            *x = rng.next_u64();
        }
        let group = lane / 2;
        if lane % 2 == 0 {
            for (dst, x) in hi.iter_mut().zip(&data[group * half..]) {
                *dst = x.limb();
            }
        } else {
            let mut rng = stream(key, STREAM_W + 64 + lane as u64);
            for x in hi
                .iter_mut()
                .take(if full || D.contains(&group) { half } else { H_RUN })
            {
                *x = rng.next_u64();
            }
        }
    }
    table
}

/// The three coefficient columns are A0, A1 and B0. B1 is a constant.
pub(super) fn table(columns: [&[E]; 3], b: E, key: &[u8; 32], layout: Layout) -> Vec<u64> {
    let m = columns[0].len().ilog2() as usize + 1;
    let run = 1 << (m - 4);
    let mut out = vec![0; 1 << (m + 4)];
    for (col, values) in columns.into_iter().chain([std::slice::from_ref(&b)]).enumerate() {
        for (i, x) in values.iter().enumerate() {
            for (f, limb) in [0, 2, 1].into_iter().zip(x.limbs()) {
                out[kernel_index(m, f, 0, 8 * col + i / run, i % run)] = limb;
            }
        }
    }
    kernel_masks(&mut out, run, key, layout);
    out
}

fn kernel_masks(out: &mut [u64], run: usize, key: &[u8; 32], layout: Layout) {
    let full = layout == Layout::Full;
    for (lane, slots) in out.chunks_exact_mut(4 * run).enumerate() {
        if !full && !t_lane_masked(lane) {
            continue;
        }
        let len = if full || D.contains(&(lane / 2)) {
            run
        } else {
            RUN.min(run)
        };
        for (c, start) in (0..len).step_by(1 << 14).enumerate() {
            let end = len.min(start + (1 << 14));
            let mut rng = stream(key, STREAM_T + ((lane as u64) << 24) + c as u64);
            if lane % 2 == 1 {
                for slot in slots.chunks_exact_mut(run) {
                    for x in &mut slot[start..end] {
                        *x = rng.next_u64();
                    }
                }
            } else {
                // κ=(1,0,1,1) since 1+Y+Y³=0.
                for i in start..end {
                    let mask = rng.next_u64();
                    for f in [0, 2, 3] {
                        slots[f * run + i] ^= mask;
                    }
                }
            }
        }
    }
}
