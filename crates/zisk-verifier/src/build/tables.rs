//! The release PIL and DEEP tables are part of the fixed program. Check
//! their shape before indexing, even when compiling a blank registration.
use super::RvmError;
use starkryoshka_field::MODULUS;

pub(super) const WIDTHS: [usize; 4] = [47, 48, 12, 21];
pub(super) const CONSTANTS: &[u8] = include_bytes!("../constants.bin");
pub(super) const CODE: &[u8] = include_bytes!("../quotient.bin");
pub(super) const OPENINGS: &[u8] = include_bytes!("../openings.bin");
const GROUPS: [u8; 5] = [1, 2, 106, 20, 1];

pub(super) fn validate(code: &[u8], constants: &[u8], openings: &[u8]) -> Result<(), RvmError> {
    if constants.len() != 192 * 8
        || code.len() != 3378 * 6
        || openings.len() != GROUPS.len() + 4 * 130
        || !openings.starts_with(&GROUPS)
        || GROUPS.iter().copied().map(usize::from).sum::<usize>() != 130
        || constants
            .as_chunks::<8>()
            .0
            .iter()
            .any(|&v| u64::from_le_bytes(v) >= MODULUS)
    {
        return Err(RvmError::Encoding);
    }

    // tmp_3[45], evals[130], publics[69], challenges[11], zi[0], literals.
    // Only challenges 0..=2 enter the quotient. The sole zi read is
    // the final multiplication by the inverse vanishing polynomial.
    let mut written = [false; 45];
    let (last, body) = code
        .as_chunks::<6>()
        .0
        .split_last()
        .ok_or(RvmError::Encoding)?;
    if *last != [0, 2, 0, 0, 255, 0] {
        return Err(RvmError::Encoding);
    }
    for &[dst, op, a, b, c, d] in body {
        for pair in [[a, b], [c, d]] {
            let source = usize::from(u16::from_le_bytes(pair));
            let valid = match source {
                0..45 => written[source],
                45..247 => true,
                256.. => source - 256 < constants.len() / 8,
                _ => false,
            };
            if !valid {
                return Err(RvmError::Encoding);
            }
        }
        if dst >= 45 || op > 2 {
            return Err(RvmError::Encoding);
        }
        written[usize::from(dst)] = true;
    }
    if !written[0] {
        return Err(RvmError::Encoding);
    }
    let mut refs = openings[GROUPS.len()..].as_chunks::<4>().0.iter();
    for count in GROUPS {
        let mut seen = [false; 130];
        for &[bucket, offset, dim, col] in refs.by_ref().take(usize::from(count)) {
            let width = WIDTHS.get(usize::from(bucket)).ok_or(RvmError::Encoding)?;
            let used = seen.get_mut(usize::from(col)).ok_or(RvmError::Encoding)?;
            if *used || !matches!(dim, 1 | 3) || usize::from(offset) + usize::from(dim) > *width {
                return Err(RvmError::Encoding);
            }
            *used = true;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{CODE, CONSTANTS, GROUPS, OPENINGS, validate};
    use starkryoshka_rvm::RvmError;

    #[test]
    fn rejects_repeated_column_within_a_deep_group() {
        let mut openings = OPENINGS.to_vec();
        let refs = openings[GROUPS.len()..].as_chunks_mut::<4>().0;
        // The second group contains references 1 and 2.
        refs[2][3] = refs[1][3];
        assert_eq!(
            validate(CODE, CONSTANTS, &openings),
            Err(RvmError::Encoding)
        );
    }

    #[test]
    fn release_and_invalid_tables() -> Result<(), RvmError> {
        validate(CODE, CONSTANTS, OPENINGS)?;
        let bad = Err(RvmError::Encoding);
        for (index, byte) in [(0, 45), (1, 3), (2, 0), (3, 255), (CODE.len() - 2, 254)] {
            let mut code = CODE.to_vec();
            code[index] = byte;
            assert_eq!(validate(&code, CONSTANTS, OPENINGS), bad);
        }
        for (index, byte) in [(0, 2), (5, 4), (6, 47), (7, 2), (14, 10), (8, 130)] {
            let mut openings = OPENINGS.to_vec();
            openings[index] = byte;
            assert_eq!(validate(CODE, CONSTANTS, &openings), bad);
        }
        let mut constants = CONSTANTS.to_vec();
        constants[..8].copy_from_slice(&starkryoshka_field::MODULUS.to_le_bytes());
        assert_eq!(validate(CODE, &constants, OPENINGS), bad);
        assert_eq!(validate(CODE, &CONSTANTS[1..], OPENINGS), bad);
        assert_eq!(validate(&CODE[1..], CONSTANTS, OPENINGS), bad);
        assert_eq!(validate(CODE, CONSTANTS, &OPENINGS[1..]), bad);
        Ok(())
    }
}
