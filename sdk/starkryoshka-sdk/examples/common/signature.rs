use crate::common::words;

// leanVM 6a633f64 test vector (MIT OR Apache-2.0).
const VECTOR: &str = include_str!("../../../../core/gkr-keccak/src/edsl/lean_sphincs_160.hex");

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
