use crate::common::words;

// leanVM 6a633f64 test vector (MIT OR Apache-2.0). The public schedule
// specializes this circuit. Never derive circuit constants from secrets.
const VECTOR: &str = include_str!("../../../../core/gkr-keccak/src/edsl/lean_sphincs_160.hex");
pub const DIGITS: [u8; 120] = [
    5, 0, 6, 14, 6, 12, 14, 9, 10, 13, 8, 8, 10, 14, 15, 14, 6, 11, 6, 15, 2, 13, 9, 14, 5, 5, 9,
    13, 9, 13, 11, 15, 5, 11, 2, 14, 2, 10, 9, 8, 12, 11, 8, 13, 3, 14, 14, 1, 12, 13, 3, 11, 12,
    3, 12, 11, 14, 7, 10, 8, 7, 14, 15, 0, 5, 13, 8, 13, 13, 13, 15, 7, 10, 8, 6, 11, 2, 4, 4, 15,
    15, 15, 14, 14, 7, 4, 15, 10, 14, 1, 10, 13, 5, 13, 13, 3, 9, 13, 14, 7, 8, 3, 8, 12, 13, 8,
    12, 8, 10, 4, 5, 8, 8, 12, 7, 6, 7, 14, 7, 6,
];

fn decode(hex: &str) -> Result<Vec<u64>, &'static str> {
    let bytes = hex
        .as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let text = std::str::from_utf8(pair).map_err(|_| "text")?;
            u8::from_str_radix(text, 16).map_err(|_| "hex")
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(words(&bytes))
}

/// Public key and message words followed by a separate private signature.
pub fn sample() -> Result<(Vec<u64>, Vec<u64>), &'static str> {
    let (pk, signature) = VECTOR.trim().split_once('\n').ok_or("vector")?;
    let mut public = decode(pk)?;
    let message: Vec<_> = (0..40u8)
        .map(|i| i.wrapping_mul(7).wrapping_add(3))
        .collect();
    public.extend(words(&message));
    Ok((public, decode(signature)?))
}
