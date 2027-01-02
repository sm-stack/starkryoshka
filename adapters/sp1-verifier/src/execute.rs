//! Expand the fixed upstream program. Each operation appends its result
//! registers, and all operands refer only to earlier registers.
use super::row::{
    ADD, CONST, LANES, MUL, P, PERM_ROWS, PRODUCTS, PUBLIC, QUARTIC, RANGE, Row, SELECT, SUB,
    center, permute,
};
use alloc::vec::Vec;
use starkryoshka_rvm::RvmError;

type Result<T> = core::result::Result<T, RvmError>;
type Ext = [i64; 4];

fn product(x: Ext, y: Ext) -> Ext {
    let mut out = [0; 4];
    for (i, group) in PRODUCTS.iter().enumerate() {
        let lane = LANES[i];
        out[lane] = center(group.iter().fold(out[lane], |a, &(l, r)| a + x[l] * y[r]));
    }
    out
}
fn inverse(mut x: Ext) -> Ext {
    let mut exp = u128::from(P.unsigned_abs()).pow(4) - 2;
    let mut acc = [1, 0, 0, 0];
    while exp != 0 {
        if exp & 1 != 0 {
            acc = product(acc, x);
        }
        exp >>= 1;
        x = product(x, x);
    }
    acc
}
struct Builder<F> {
    values: Vec<i64>,
    pending: [Option<(Row, usize)>; 8],
    emit: F,
    rows: usize,
    blank: bool,
}
impl<F: FnMut(usize, Row)> Builder<F> {
    fn send(&mut self, r: Row) {
        (self.emit)(self.rows, r);
        self.rows += 1;
    }
    fn pack(&mut self, op: usize, ids: &[usize], limit: usize, make: impl FnOnce(&mut Row, usize)) {
        let (mut row, j) = self.pending[op].take().unwrap_or_else(|| (Row::new(op), 0));
        for (k, &id) in ids.iter().enumerate() {
            let col = j * ids.len() + k;
            row.ids[col] = id + 1;
            row.v[col] = self.values[id];
        }
        make(&mut row, j);
        if j + 1 == limit {
            self.send(row);
        } else {
            self.pending[op] = Some((row, j + 1));
        }
    }
    fn bind(&mut self, id: usize, c: i64) -> Result<()> {
        if !self.blank && self.values[id] != c {
            return Err(RvmError::Relation);
        }
        self.pack(CONST, &[id], 12, |r, j| r.aux[j] = c);
        Ok(())
    }
    fn value(&mut self, x: i64) -> usize {
        let id = self.values.len();
        self.values.push(x);
        id
    }
    fn input(&mut self, x: i64) -> usize {
        let id = self.value(x);
        self.pack(RANGE, &[id], 16, |r, j| r.canonical(j, x));
        id
    }
    fn scalar(&mut self, op: usize, l: usize, r: usize) {
        let x = self.values[l];
        let y = self.values[r];
        let raw = match op {
            ADD => x + y,
            SUB => x - y,
            _ => x * y,
        };
        let out = self.value(center(raw));
        self.pack(op, &[l, r, out], 8, |row, j| {
            row.reduce(j, 2 * j, 2, raw);
        });
    }
    fn quartic(&mut self, l: [usize; 4], r: [usize; 4]) {
        let [x, y] = [l, r].map(|w| w.map(|i| self.values[i]));
        let out = product(x, y).map(|v| self.value(v));
        self.pack(QUARTIC, [l, r, out].as_flattened(), 2, |row, j| {
            row.quartic(j, x, y);
        });
    }
    fn division(&mut self, l: [usize; 4], r: [usize; 4], extension: bool) -> Result<()> {
        let y = r.map(|i| self.values[i]);
        if y == [0; 4] && !self.blank {
            return Err(RvmError::Relation);
        }
        let inv = inverse(y);
        let n = if extension { 4 } else { 1 };
        let mut tmp = [0; 4];
        for i in 0..n {
            tmp[i] = self.input(inv[i]);
        }
        let one = [1, 0, 0, 0];
        if extension {
            self.pack(QUARTIC, [r, tmp, one].as_flattened(), 2, |row, j| {
                row.quartic(j, y, inv);
            });
            self.quartic(l, tmp);
        } else {
            self.pack(MUL, &[r[0], tmp[0], 1], 8, |row, j| {
                row.reduce(j, 2 * j, 2, y[0] * inv[0]);
            });
            self.scalar(MUL, l[0], tmp[0]);
        }
        Ok(())
    }
    fn flush(&mut self) {
        for pending in &mut self.pending {
            if let Some((mut r, count)) = pending.take() {
                match r.op {
                    RANGE => {
                        for j in count..16 {
                            r.canonical(j, 0);
                        }
                    }
                    ADD | SUB | MUL => {
                        for j in count..8 {
                            r.reduce(j, 2 * j, 2, 0);
                        }
                    }
                    QUARTIC => {
                        r.quartic(1, [0; 4], [0; 4]);
                    }
                    _ => {}
                }
                (self.emit)(self.rows, r);
                self.rows += 1;
            }
        }
    }

    fn poseidon(&mut self, inputs: [usize; 16]) {
        let start = self.values.len();
        let out = permute(inputs.map(|i| self.values[i]), |j, mut row| {
            if j == 0 {
                row.ids[..16].copy_from_slice(&inputs.map(|i| i + 1));
            }
            if j == PERM_ROWS - 1 {
                for k in 0..16 {
                    row.ids[k] = start + k + 1;
                }
            }
            self.send(row);
        });
        self.values.extend(out);
    }

    fn public(&mut self, ids: [usize; 8], index: usize) -> Result<[u8; 8]> {
        let mut bytes = [0; 8];
        let mut row = Row::new(PUBLIC + index);
        for (j, w) in ids.into_iter().enumerate() {
            if !self.blank {
                bytes[j] = u8::try_from(self.values[w]).map_err(|_| RvmError::Relation)?;
            }
            let byte = i64::from(bytes[j]);
            row.ids[j] = w + 1;
            row.v[j] = byte;
            row.v[84 + j] = byte;
            row.v[92 + j] = 256 * byte;
        }
        if bytes[..4] == [255; 4] {
            return Err(RvmError::Encoding);
        }
        self.send(row);
        Ok(bytes)
    }

    fn swap(&mut self, [bit, x, y]: [usize; 3]) -> Result<()> {
        let (lo, hi) = match self.values[bit] {
            1 => (y, x),
            0 => (x, y),
            _ if self.blank => (x, y),
            _ => return Err(RvmError::Relation),
        };
        let lo = self.value(self.values[lo]);
        let hi = self.value(self.values[hi]);
        self.pack(SELECT, &[bit, x, y, lo, hi], 4, |_, _| {});
        Ok(())
    }
}

fn take<const N: usize>(code: &mut &[u8]) -> [usize; N] {
    let (words, rest) = code.split_at(4 * N);
    *code = rest;
    core::array::from_fn(|i| u32::from_le_bytes(words.as_chunks::<4>().0[i]) as usize)
}

fn read_word(proof: &mut &[u8], blank: bool) -> Result<i64> {
    if blank {
        return Ok(0);
    }
    let (head, tail) = proof.split_first_chunk::<4>().ok_or(RvmError::Encoding)?;
    *proof = tail;
    let x = i64::from(u32::from_le_bytes(*head));
    if x >= P {
        return Err(RvmError::Encoding);
    }
    Ok(center(x))
}

fn decompress_program() -> Result<Vec<u8>> {
    miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(include_bytes!("verifier.z"), 32 << 20)
        .map_err(|_| RvmError::Encoding)
}

pub(crate) fn run(
    guest: [u32; 8],
    mut proof: &[u8],
    blank: bool,
    emit: impl FnMut(usize, Row),
) -> Result<[u8; 32]> {
    if guest.iter().any(|&x| i64::from(x) >= P) {
        return Err(RvmError::Statement);
    }
    #[cfg(feature = "std")]
    let mut code = {
        static PROGRAM: std::sync::OnceLock<Result<Vec<u8>>> = std::sync::OnceLock::new();
        PROGRAM
            .get_or_init(decompress_program)
            .as_deref()
            .map_err(|&error| error)?
    };
    #[cfg(not(feature = "std"))]
    let program = decompress_program()?;
    #[cfg(not(feature = "std"))]
    let mut code = program.as_slice();
    let mut b = Builder {
        values: Vec::with_capacity(2_000_000),
        pending: core::array::from_fn(|_| None),
        emit,
        rows: 0,
        blank,
    };
    let mut digest = [0; 32];
    let mut offset = 0;
    let mut ids = [0; 8];
    while let Some((&op, rest)) = code.split_first() {
        code = rest;
        match op {
            0 => {
                b.input(read_word(&mut proof, blank)?);
            }
            1 => {
                let [c] = take(&mut code);
                let x = center(i64::try_from(c).map_err(|_| RvmError::Encoding)?);
                let id = b.value(x);
                b.bind(id, x)?;
            }
            2..=4 => {
                let [x, y] = take(&mut code);
                b.scalar(usize::from(op) + 1, x, y);
            }
            5 => {
                let [x, y] = take(&mut code);
                b.division([x, 0, 0, 0], [y, 0, 0, 0], false)?;
            }
            6 | 7 => {
                let x = take(&mut code);
                let y = take(&mut code);
                if op == 6 {
                    b.quartic(x, y);
                } else {
                    b.division(x, y, true)?;
                }
            }
            8 => b.swap(take(&mut code))?,
            9 => {
                // Upstream num2bits emits boolean, reconstruction and
                // canonical high-bit checks immediately after the hint.
                let [x, n] = take(&mut code);
                let v = b.values[x].rem_euclid(P);
                for i in 0..n {
                    b.input(v >> i & 1);
                }
            }
            10 => {
                let inputs = take::<16>(&mut code);
                b.poseidon(inputs);
            }
            11 => {
                let [w] = take(&mut code);
                b.bind(w, 0)?;
            }
            12 => {
                for (w, c) in take::<8>(&mut code).into_iter().zip(guest) {
                    b.bind(w, center(i64::from(c)))?;
                }
            }
            13 => {
                let half = offset % 8;
                ids[half..half + 4].copy_from_slice(&take::<4>(&mut code));
                offset += 4;
                if half == 4 {
                    let bytes = b.public(ids, offset / 8 - 1)?;
                    digest[offset - 8..offset].copy_from_slice(&bytes);
                }
            }
            _ => return Err(RvmError::Encoding),
        }
    }
    if !proof.is_empty() || offset != 32 {
        return Err(RvmError::Encoding);
    }
    b.flush();
    if b.rows > 1 << 20 {
        return Err(RvmError::Statement);
    }
    Ok(digest)
}
