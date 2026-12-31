//! Two streaming random-RS encodings and a private, quaternary path tape.
use super::{K, KH, MACHINE, N, PUBLIC, Q, WORK, start};
use crate::accelerator::{ENCODER, Resident};
use crate::{
    DEEP, Error, Result, WIDTH0, WIDTH1, horner, point,
    prover::{combine, encode, leaf0, row1_at, rows_at, sumcheck},
    verifier::{absorb_answers, draw_samples},
};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary::{Poseidon2Merkle4, leaf_x4};
use starkryoshka_transcript::{
    Transcript, phase,
    poseidon2::{self, Digest, StageATranscript},
    protocol::Coins,
};

enum CommitmentTree {
    Host(Poseidon2Merkle4),
    Device(Box<dyn Resident<Digest>>),
}
impl CommitmentTree {
    fn root(&self) -> Digest {
        match self {
            Self::Host(tree) => tree.root(),
            Self::Device(tree) => tree.root(),
        }
    }
    fn open(&self, indices: &[u64]) -> Result<Vec<Digest>> {
        match self {
            Self::Host(tree) => Ok(tree.open(indices)?),
            Self::Device(tree) => tree.open(indices),
        }
    }
}

fn commit(round: u8, polys: &[Vec<Fp>]) -> Result<CommitmentTree> {
    if let Some(encoder) = ENCODER.get()
        && let Some(tree) = encoder.recursive(round, polys)?
    {
        return Ok(CommitmentTree::Device(tree));
    }
    let leaves = encode(
        round,
        22 - u32::from(round),
        polys,
        |first, values, dst: &mut [Digest]| {
            let mut lanes = [[Fp::ZERO; 128]; 4];
            for (j, out) in dst.as_chunks_mut::<4>().0.iter_mut().enumerate() {
                let index = first + (4 * j) as u64;
                for (k, poly) in values.iter().enumerate() {
                    for (l, leaf) in lanes.iter_mut().enumerate() {
                        leaf[k] = poly[4 * j + l];
                    }
                }
                *out = leaf_x4(
                    core::array::from_fn(|i| index + i as u64),
                    lanes.each_ref().map(|x| &x[..polys.len()]),
                )?;
            }
            Ok(())
        },
    )?;
    // The 21-bit tree uses the bottom half of an eleven-level tree.
    Ok(CommitmentTree::Host(Poseidon2Merkle4::build_padded(
        leaves,
        1 << 22,
    )?))
}

fn write(out: &mut Vec<u8>, values: &[Ef]) {
    out.extend(values.iter().flat_map(|v| v.to_be_bytes()));
}

/// The prover state after DEEP0, before the machine challenges.
pub struct Commitment<'a> {
    table: &'a [Fp],
    // The same entries by row.
    polys: Vec<Vec<Fp>>,
    tree: CommitmentTree,
    t: Transcript<KH>,
    z: [Ef; 4],
    beta: [[Ef; K]; 4],
    rows: [Vec<Ef>; 4],
    out: Vec<u8>,
}

impl<'a> Commitment<'a> {
    /// Commit the core table and absorb its four combined DEEP answers.
    ///
    /// # Errors
    /// Reject a wrong table length, encoding or transcript error.
    pub fn new(statement: &[u8; 65], table: &'a [Fp]) -> Result<Self> {
        if table.len() != 1 << N {
            return Err(Error::Params);
        }
        let mut timer = phase("beep_commit");
        let polys: Vec<Vec<Fp>> = (0..128usize)
            .into_par_iter()
            .map(|i| (0..WIDTH0).map(|j| table[i + 128 * j]).collect())
            .collect();
        let tree = commit(0, &polys)?;
        let root = poseidon2::encode(tree.root());
        let mut t = start(statement, root)?;
        timer.next("beep_deep");
        let (z, beta) = draw_samples(&mut t, b"beep/z0", b"beep/b0")?;
        let rows = z.map(|x| rows_at(&polys, x));
        let y = combine(&beta, &rows);
        absorb_answers(&mut t, b"beep/y0", &y)?;
        let mut out = root.to_vec();
        write(&mut out, &y);
        Ok(Self {
            table,
            polys,
            tree,
            t,
            z,
            beta,
            rows,
            out,
        })
    }
    /// State that seeds the fixed machine.
    #[must_use]
    pub fn seed(&self) -> [u8; 32] {
        self.t.state()
    }

    /// Open the machine projection. Returns the public PCS bytes and a
    /// private tape of sorted distinct leaves, multipaths and coefficients.
    ///
    /// # Errors
    /// Reject a malformed reduction, bad claim or failed commitment.
    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "fixed sumcheck transcript order and notation"
    )]
    pub fn open(
        self,
        machine: &[Ef],
        capacity: Digest,
        mut w: Vec<Ef>,
        mut claim: Ef,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        let Self {
            table,
            polys: polys0,
            tree,
            mut t,
            z,
            beta,
            mut rows,
            mut out,
        } = self;
        if machine.len() != MACHINE || w.len() != table.len() {
            return Err(Error::Params);
        }
        let mut tape = Vec::new();
        write(&mut out, machine);
        t.absorb_fields(b"machine", 0, machine)?;
        let mut timer = phase("beep_sumcheck");
        let mut f = Vec::new();
        sumcheck(
            &mut t,
            Some(table),
            &mut f,
            &mut w,
            &mut claim,
            0,
            &beta,
            &mut rows,
            &mut out,
        )?;
        timer.next("beep_commit");
        let polys: Vec<Vec<Fp>> = (0..96usize)
            .into_par_iter()
            .map(|i| (0..WIDTH1).map(|j| f[i / 3 + 32 * j].0[i % 3]).collect())
            .collect();
        let tree1 = commit(1, &polys)?;
        let root = poseidon2::encode(tree1.root());
        out.extend(root);
        t.absorb_digest(b"beep/root1", 0, &root)?;
        timer.next("beep_deep");
        let (z1, b1) = draw_samples::<_, 5>(&mut t, b"beep/z1", b"beep/b1")?;
        let mut late =
            core::array::from_fn(|i| (0..32).map(|j| row1_at(&polys, j, z1[i])).collect());
        let y1 = combine(&b1, &late);
        write(&mut out, &y1);
        absorb_answers(&mut t, b"beep/y1", &y1)?;
        for (r, merkle) in [&tree, &tree1].into_iter().enumerate() {
            timer.next("beep_grind");
            let round = [0, 1][r];
            out.extend(t.grind(round, WORK[r])?.to_be_bytes());
            timer.next("beep_open");
            let mut draws = vec![0; Q[r]];
            t.challenge_indices(b"beep/query", round, 22 - round, &mut draws)?;
            let gamma = t.challenge_field(b"beep/gamma", round)?;
            let mut g = gamma;
            let mut sum = Ef::ZERO;
            let samples = if r == 0 { &rows } else { &late };
            let points = if r == 0 { z } else { z1 };
            let mut add = |x: Ef, answer: Ef| {
                claim += g * answer;
                let mut p = g;
                for weight in &mut w {
                    *weight += p;
                    p *= x;
                }
                g *= gamma;
            };
            for i in 0..DEEP {
                add(points[i], samples[i][0]);
            }
            let mut coeff = gamma.pow(5);
            for &index in &draws {
                let x = Ef::from_base(point([0, 1][r], index));
                let v = horner(&f, x);
                sum += coeff * v;
                coeff *= gamma;
                add(x, v);
            }
            out.extend(sum.to_be_bytes());
            t.absorb_field(b"leafsum", round, sum)?;
            draws.sort_unstable();
            draws.dedup();
            let payloads: Vec<Vec<u8>> = draws
                .par_iter()
                .map(|&index| {
                    let x = point([0, 1][r], index);
                    let mut bytes = Vec::with_capacity(128 * 8);
                    if r == 0 {
                        for v in leaf0(&polys0, x) {
                            bytes.extend(v.to_be_bytes());
                        }
                    } else {
                        for i in 0..32 {
                            bytes.extend(row1_at(&polys, i, Ef::from_base(x)).to_be_bytes());
                        }
                    }
                    bytes
                })
                .collect();
            for payload in payloads {
                tape.extend(payload);
            }
            for sibling in merkle.open(&draws)? {
                tape.extend(poseidon2::encode(sibling));
            }
            timer.next("beep_sumcheck");
            if r == 0 {
                sumcheck(
                    &mut t, None, &mut f, &mut w, &mut claim, 7, &b1, &mut late, &mut out,
                )?;
                let mut sponge = StageATranscript::new(capacity);
                sponge.absorb_fields(b"", 0, &f)?;
                let closing = poseidon2::encode(sponge.state());
                out.extend(closing);
                t.absorb_digest(b"beep/pf", 0, &closing)?;
                write(&mut tape, &f);
            }
        }
        for j in 12..19 {
            let mut m = [Ef::ZERO; 2];
            for (a, b) in f.as_chunks::<2>().0.iter().zip(w.as_chunks::<2>().0) {
                m[0] += a[0] * b[0];
                m[1] += (a[1] - a[0]) * (b[1] - b[0]);
            }
            write(&mut out, &m);
            t.absorb_fields(b"closing", j, &m)?;
            let c = t.challenge_field(b"beep/fold", j)?;
            for v in [&mut f, &mut w] {
                for i in 0..v.len() / 2 {
                    v[i] = v[2 * i] + c * (v[2 * i + 1] - v[2 * i]);
                }
                v.truncate(v.len() / 2);
            }
            claim = m[0] + c * (claim - m[0].double() - m[1] + c * m[1]);
        }
        if claim != f[0] * w[0] {
            return Err(Error::Rejected);
        }
        out.extend(f[0].to_be_bytes());
        debug_assert_eq!(out.len(), PUBLIC);
        Ok((out, tape))
    }
}
