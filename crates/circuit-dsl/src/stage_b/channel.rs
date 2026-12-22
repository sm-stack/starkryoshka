//! The Stage A duplex over linear wires. Constant prefixes are folded.
//! Rejection draws are excluded by constraints, so an exceptional draw
//! requires a fresh inner proof.
use super::{
    Invalid, Result,
    engine::{E, Engine, W},
};
use starkryoshka_field::Fp;
use starkryoshka_transcript::poseidon2::{Poseidon2, RATE};

/// Width-sixteen permutation. Fully constant states are evaluated natively.
pub(super) fn permute(s: &mut [W; 16]) {
    let e = s[0].e;
    if s.iter().all(|w| w.k.is_some()) {
        let mut x = s.map(|w| w.k.unwrap_or_default());
        Poseidon2::permute(&mut x);
        *s = x.map(|c| e.k(c));
        return;
    }
    let f = e.begin_perm(s);
    Poseidon2::rounds(s, |x, key| e.sbox(x, key));
    e.end_perm(f, s);
}

fn packed(bytes: &[u8]) -> Fp {
    let mut word = [0; 8];
    word[1..=bytes.len()].copy_from_slice(bytes);
    Fp::from_u64(u64::from_be_bytes(word))
}
fn small(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| Invalid)
}

#[derive(Clone)]
pub(super) struct Channel<'a> {
    pub e: &'a Engine<'a>,
    state: [W<'a>; 16],
    cursor: usize,
}
impl<'a> Channel<'a> {
    pub fn new(e: &'a Engine<'a>, domain: u64) -> Self {
        let mut state = [e.zero(); 16];
        state[12] = e.k(Fp::from_u64(0x5354_4147_4541_0002));
        state[13] = e.k(Fp::from_u64(domain >> 32));
        state[14] = e.k(Fp::from_u64(domain & 0xffff_ffff));
        Self {
            e,
            state,
            cursor: 0,
        }
    }
    pub fn session(
        e: &'a Engine<'a>,
        mode: u8,
        base: [W<'a>; 4],
        kind: &[u8],
        params: &[u8],
    ) -> Result<Self> {
        let mut t = Self::new(e, 1);
        t.absorb(kind, mode.into(), params)?;
        t.absorb_digest(b"context", 0, &base)?;
        Ok(t)
    }
    fn flush(&mut self) {
        permute(&mut self.state);
        self.cursor = 0;
    }
    fn push(&mut self, x: W<'a>) {
        if self.cursor == RATE {
            self.flush();
        }
        self.state[self.cursor] += x;
        self.cursor += 1;
    }
    fn squeeze(&mut self) {
        self.state[12] += self.e.k(Fp::from_u64(self.cursor as u64 + 1));
        self.flush();
    }
    fn frame(&mut self, op: u8, label: &[u8], round: u32, len: usize) -> Result<()> {
        if label.len() > 15 {
            return Err(Invalid);
        }
        let header = (u64::from(op) << 40) | ((label.len() as u64) << 32) | u64::from(round);
        self.push(self.e.k(Fp::from_u64(header)));
        self.push(self.e.k(Fp::from_u64(small(len)?.into())));
        for part in label.chunks(7) {
            self.push(self.e.k(packed(part)));
        }
        Ok(())
    }
    pub fn absorb(&mut self, label: &[u8], round: u32, bytes: &[u8]) -> Result<()> {
        self.frame(0x10, label, round, bytes.len())?;
        for part in bytes.chunks(7) {
            self.push(self.e.k(packed(part)));
        }
        Ok(())
    }
    pub fn absorb_ext(&mut self, label: &[u8], round: usize, values: &[E<'a>]) -> Result<()> {
        self.frame(0x21, label, small(round)?, values.len())?;
        for x in values {
            for &c in &x.0 {
                self.push(c);
            }
        }
        Ok(())
    }
    pub fn absorb_digest(&mut self, label: &[u8], round: u32, d: &[W<'a>; 4]) -> Result<()> {
        self.frame(0x20, label, round, 4)?;
        for &x in d {
            self.push(x);
        }
        Ok(())
    }
    pub fn absorb_base(&mut self, label: &[u8], round: u32, values: &[W<'a>]) -> Result<()> {
        self.frame(0x22, label, round, values.len())?;
        for &x in values {
            self.push(x);
        }
        Ok(())
    }
    pub fn challenges(&mut self, label: &[u8], round: usize, out: &mut [E<'a>]) -> Result<()> {
        self.frame(0x30, label, small(round)?, out.len())?;
        for part in out.chunks_mut(4) {
            self.squeeze();
            for (x, cs) in part.iter_mut().zip(self.state.as_chunks::<3>().0) {
                *x = E(*cs);
            }
        }
        Ok(())
    }
    pub fn challenge(&mut self, label: &[u8], round: usize) -> Result<E<'a>> {
        let mut out = [E::zero(self.e)];
        self.challenges(label, round, &mut out)?;
        Ok(out[0])
    }
    pub fn state(&self) -> [W<'a>; 4] {
        let mut t = self.clone();
        t.state[15] += self.e.one();
        t.squeeze();
        [t.state[0], t.state[1], t.state[2], t.state[3]]
    }
    /// Range-check the nonce words and require `state[0] < floor(p / 2^bits)`.
    pub fn grind(&mut self, round: usize, bits: u8, nonce: u64) -> Result<()> {
        let e = self.e;
        let w = usize::from(bits);
        if !(1..=32).contains(&w) {
            return Err(Invalid);
        }
        let hi = e.input(Fp::from_u64(nonce >> 32));
        let lo = e.input(Fp::from_u64(nonce & 0xffff_ffff));
        e.bits(hi, 32);
        e.bits(lo, 32);
        self.frame(0x40, b"grind", small(round)?, w)?;
        if self.cursor == RATE {
            self.flush();
        }
        self.push(hi);
        self.push(lo);
        self.squeeze();
        // floor(p / 2^w) = 2^(64-w) - 2^(32-w).
        let x = e.bits(self.state[0], 64 - w);
        e.not_all_ones(&x[32 - w..]);
        Ok(())
    }
    /// Raw lanes of the index draws. Each query decomposes its own lane.
    pub fn indices(&mut self, round: usize, width: u32, count: usize) -> Result<Vec<W<'a>>> {
        self.frame(0x50, b"query", small(round)?, count)?;
        self.push(self.e.k(Fp::from_u64(width.into())));
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            self.squeeze();
            let take = (count - out.len()).min(RATE);
            out.extend_from_slice(&self.state[..take]);
        }
        Ok(out)
    }
}
