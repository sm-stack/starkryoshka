//! Stage A v2 duplex on linear expressions. Rejection draws are excluded
//! by constraints, so an exceptional draw requires a fresh inner proof.
use super::{Engine, Fp, Invalid, Pair, Result, W, index};
use starkryoshka_transcript::poseidon2::{Poseidon2, StageATranscript};

pub(super) fn permute(s: &mut [W; 8]) {
    Poseidon2::rounds(s, |x, k| (x + x.e.k(k)).fifth());
}

pub(super) struct Channel<'a> {
    pub e: &'a Engine<'a>,
    state: [W<'a>; 8],
    cursor: usize,
}
impl<'a> Channel<'a> {
    pub fn new(e: &'a Engine<'a>, domain: u64) -> Self {
        let mut state = [e.zero(); 8];
        state[6] = e.k(Fp::from_u64(0x5354_4147_4541_0001));
        state[7] = e.k(Fp::from_u64(domain));
        Self {
            e,
            state,
            cursor: 0,
        }
    }
    pub fn session(e: &'a Engine<'a>, mode: u8, context: Pair<'a>, kind: &[u8]) -> Result<Self> {
        let mut t = Self::new(e, 1);
        t.bytes(kind, 0, &[mode])?;
        t.fields(b"context", 0, &context)?;
        Ok(t)
    }
    fn push(&mut self, x: W<'a>) {
        if self.cursor == 6 {
            permute(&mut self.state);
            self.cursor = 0;
        }
        self.state[self.cursor] += x;
        self.cursor += 1;
    }
    fn squeeze(&mut self) {
        self.state[6] += self.e.k(Fp::from_u64(self.cursor as u64 + 1));
        permute(&mut self.state);
        self.cursor = 0;
    }
    fn frame(&mut self, op: u8, label: &[u8], j: u32, n: usize) -> Result<()> {
        self.push(
            self.e
                .k(StageATranscript::header(op, label, j, n).map_err(|_| Invalid)?),
        );
        Ok(())
    }
    pub fn bytes(&mut self, label: &[u8], j: u32, data: &[u8]) -> Result<()> {
        self.frame(0x10, label, j, data.len())?;
        for chunk in data.chunks(16) {
            let mut word = [0; 16];
            word[..chunk.len()].copy_from_slice(chunk);
            self.push(self.e.k(Fp::from_u128(u128::from_be_bytes(word))));
        }
        Ok(())
    }
    pub fn fields(&mut self, label: &[u8], j: usize, data: &[W<'a>]) -> Result<()> {
        self.frame(0x20, label, index(j), data.len())?;
        for &w in data {
            self.push(w);
        }
        Ok(())
    }
    pub fn coins<const N: usize>(&mut self, label: &[u8], j: usize) -> Result<[W<'a>; N]> {
        self.frame(0x30, label, index(j), N)?;
        let mut out = [self.e.zero(); N];
        for chunk in out.chunks_mut(6) {
            self.squeeze();
            chunk.copy_from_slice(&self.state[..chunk.len()]);
        }
        Ok(out)
    }
    pub fn coin(&mut self, label: &[u8], j: usize) -> Result<W<'a>> {
        Ok(self.coins::<1>(label, j)?[0])
    }
    pub fn digest(mut self) -> Pair<'a> {
        self.state[7] += self.e.one();
        self.squeeze();
        [self.state[0], self.state[1]]
    }
    pub fn work(&mut self, j: usize, bits: u8, nonce: W<'a>) -> Result<()> {
        self.e.bits(nonce, 64);
        self.frame(0x40, b"grind", index(j), bits.into())?;
        self.push(nonce);
        self.squeeze();
        // floor(p/2^bits) = 3 * 2^(189-bits) for positive work.
        if bits == 0 {
            return Err(Invalid);
        }
        self.bounded(self.state[0], 191 - usize::from(bits));
        Ok(())
    }
    fn bounded(&self, x: W<'a>, n: usize) -> [W<'a>; 191] {
        let bits = self.e.bits(x, n);
        // Forbid the high pair 11. This also excludes p-1 on query draws.
        self.e
            .row([self.e.zero(), bits[n - 1], bits[n - 2], self.e.zero()]);
        bits
    }
    pub fn queries(&mut self, j: usize, width: usize, q: usize) -> Result<[[W<'a>; 32]; 32]> {
        self.frame(0x50, b"query", index(j), q)?;
        self.push(self.e.k(Fp::from_u64(width as u64)));
        #[expect(
            clippy::large_stack_arrays,
            reason = "bounded query bit matrix for allocation-free verification"
        )]
        let mut out = [[self.e.zero(); 32]; 32];
        for chunk in out[..q].chunks_mut(189 / width) {
            let x = self.coin(b"bits", j)?;
            let bits = self.bounded(x, 191);
            for (w, b) in chunk.iter_mut().zip(bits.chunks_exact(width)) {
                w[..width].copy_from_slice(b);
            }
        }
        Ok(out)
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::stage_b::SIZE;

    #[test]
    fn canonical_query_and_work_bounds() {
        let accepts = |value, n| {
            let e = Engine::new(None);
            let _unit = e.input(Fp::ONE);
            Channel::new(&e, 1).bounded(e.input(value), n);
            let mut trace = e.trace.into_inner();
            trace.witness.resize(SIZE, Fp::ZERO);
            trace.columns().is_ok()
        };
        assert!(accepts(Fp::MINUS_ONE - Fp::ONE, 191));
        assert!(!accepts(Fp::MINUS_ONE, 191));
        for work in [24, 26] {
            let bits = 191 - work;
            let threshold = Fp::from_u64(3) * Fp::TWO.pow_u64(bits - 2);
            let n = usize::try_from(bits).unwrap_or_default();
            assert!(accepts(threshold - Fp::ONE, n));
            assert!(!accepts(threshold, n));
            assert!(!accepts(Fp::MINUS_ONE, n));
        }
    }
}
