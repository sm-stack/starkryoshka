use super::{Digest, Domain, Hasher, Keccak256Hasher as K, Transcript, TranscriptError as Error};
use hex_literal::hex;
use starkryoshka_field::Fp;

fn init<H: Hasher>() -> Result<Transcript<H>, Error> {
    let mut statement = [0; 65];
    for (b, n) in statement.iter_mut().zip(0_u8..) {
        *b = n;
    }
    Transcript::init(0, 0, [1; 32], [2; 32], &statement)
}

#[test]
fn ethereum_keccak_and_framing() -> Result<(), Error> {
    assert_eq!(
        K::default().finalize(),
        hex!("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
    );
    let mut h = K::default();
    h.update(b"abc");
    assert_eq!(
        h.finalize(),
        hex!("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
    );
    let tags = [
        Domain::Init,
        Domain::Absorb,
        Domain::Challenge,
        Domain::Leaf,
        Domain::Node,
        Domain::Grind,
    ];
    assert_eq!(tags.map(|tag| tag as u8), [1, 2, 3, 4, 5, 6]);
    let mut raw = K::default();
    raw.update(&hex!("02 00000002 00000002 6162 00000001 63"));
    let digest = K::hash(Domain::Absorb, &[b"ab", b"c"])?;
    assert_eq!(digest, raw.finalize());
    assert_ne!(digest, K::hash(Domain::Absorb, &[b"a", b"bc"])?);
    assert_ne!(digest, K::hash(Domain::Absorb, &[b"ab", b"c", b""])?);
    assert_ne!(digest, K::hash(Domain::Challenge, &[b"ab", b"c"])?);
    #[cfg(target_pointer_width = "64")]
    assert_eq!(super::size(1 << 32), Err(Error::FrameOverflow));
    Ok(())
}

// Independent preimages packed big-endian and hashed with Foundry's cast keccak.
#[test]
fn evm_state_chain_and_retry() -> Result<(), Error> {
    let mut t = init::<K>()?;
    assert_eq!(
        t.state(),
        hex!("e98666601cfbb45103cc8a45a9e1efd5ba39c4cd8649c518882e5b44b26bca81")
    );
    t.absorb_fields(b"vals", 42, &[Fp::ONE, Fp::TWO])?;
    assert_eq!(
        t.state(),
        hex!("75a711b13563bd9fbabb5528c0504af3fc66e628f3bc80d220cbd71bfd7a3012")
    );
    let rejected = t.draw(b"field", 1, 0, 0)?;
    assert_eq!(
        rejected,
        hex!("728220ecf895f24ef6bf80427184043d650f83ece9e9a318278b84acd82d4a3f")
    );
    assert_eq!(Fp::from_transcript_sample(&rejected), None);
    let value = t.challenge_field(b"field", 1)?;
    assert_eq!(
        value.to_be_bytes(),
        hex!("3ce6f7b28c147deaef1586d64f04360dda28363e4719d436")
    );
    assert_eq!(
        t.state(),
        hex!("bce6f7b28c147deaef1586d64f04360dda28363e4719d436d5da2a07c4a5518e")
    );
    t.verify_grinding(3, 0, 0x0102_0304_0506_0708)?;
    assert_eq!(
        t.state(),
        hex!("b9c6b49ef3251f31b7fb80a70c0277fd2b4873aac1a902ba1eca67b98fa0a633")
    );
    let mut indices = [0; 5];
    t.challenge_indices(b"idx", 3, 13, &mut indices)?;
    assert_eq!(indices, [6442, 2196, 2286, 7129, 2302]);
    assert_eq!(
        t.state(),
        hex!("47f245df453a82eb09cbc6e268980c809062b0582237e43b518ac348e1b53668")
    );
    assert_eq!(
        t.challenge_bytes(b"end", 4)?,
        hex!("c20ea1b5f5a7971329d5648cb38998f8121ea339a31531af8e1f8ba2dbd27256")
    );
    Ok(())
}

#[test]
fn convenience_messages_are_single_parts() -> Result<(), Error> {
    let mut a = init::<K>()?;
    let mut b = init::<K>()?;
    a.absorb_field(b"one", 0, Fp::ONE)?;
    b.absorb(b"one", 0, &Fp::ONE.to_be_bytes())?;
    a.absorb_digest(b"d", 1, &[7; 32])?;
    b.absorb(b"d", 1, &[7; 32])?;
    a.absorb_fields(b"empty", 2, &[])?;
    b.absorb(b"empty", 2, &[])?;
    a.absorb_fields(b"many", 3, &[Fp::ZERO; 20])?;
    b.absorb(b"many", 3, &[0; 480])?;
    assert_eq!(a.challenge_field(b"c", 4)?, b.challenge_field(b"c", 4)?);
    assert_eq!(a.state(), b.state());
    Ok(())
}

// Return the final byte (retry or nonce) as a field candidate.
#[derive(Default)]
struct LastByte(u8);
impl Hasher for LastByte {
    fn update(&mut self, bytes: &[u8]) {
        if let Some(&last) = bytes.last() {
            self.0 = last;
        }
    }
    fn finalize(self) -> Digest {
        let mut digest = [0; 32];
        digest[23] = self.0;
        digest
    }
}

#[test]
fn alternate_suite_filter_and_exact_difficulty() -> Result<(), Error> {
    let mut t = init::<LastByte>()?;
    let x = t.challenge_field_with_filter(b"oods", 1, |x| x != Fp::ZERO && x != Fp::ONE)?;
    assert_eq!(x, Fp::TWO);
    assert_eq!(t.state()[23], 2);
    let before = t.state();
    assert_eq!(t.verify_grinding(1, 192, 1), Err(Error::InvalidNonce));
    assert_eq!(t.state(), before);
    t.verify_grinding(1, 191, 1)?;
    assert_eq!(t.state()[23], 1);
    t.verify_grinding(1, 256, 0)?;
    assert_eq!(t.state(), [0; 32]);
    Ok(())
}

#[test]
fn index_widths_and_repeated_draws() -> Result<(), Error> {
    let mut t = init::<K>()?;
    let before = t.state();
    let mut out = [99; 3];
    assert_eq!(
        t.challenge_indices(b"q", 0, 65, &mut out),
        Err(Error::InvalidDomainSize)
    );
    assert_eq!(out, [99; 3]);
    t.challenge_indices(b"q", 0, 32, &mut [])?;
    assert_eq!(t.state(), before);
    for bits in [0, 1, 32, 64] {
        let mut state = t.state();
        t.challenge_indices(b"q", 2, bits, &mut out)?;
        for (i, &index) in (0_u32..).zip(&out) {
            state = K::hash(
                Domain::Challenge,
                &[
                    &state,
                    b"q",
                    &2_u32.to_be_bytes(),
                    &i.to_be_bytes(),
                    &[0; 4],
                ],
            )?;
            let mut high = [0; 8];
            high.copy_from_slice(&state[..8]);
            assert_eq!(
                u128::from(index),
                u128::from(u64::from_be_bytes(high)) >> (64 - bits)
            );
        }
        assert_eq!(t.state(), state);
    }
    Ok(())
}

#[test]
fn evm_grinding_threshold_and_round_binding() -> Result<(), Error> {
    // First 8-bit nonce for this state and round, checked with cast keccak.
    let mut t = init::<K>()?;
    let before = t.state();
    assert_eq!(t.verify_grinding(7, 8, 235), Err(Error::InvalidNonce));
    assert_eq!(t.verify_grinding(8, 8, 236), Err(Error::InvalidNonce));
    assert_eq!(t.verify_grinding(7, 12, 236), Err(Error::InvalidNonce));
    assert_eq!(t.state(), before);
    t.verify_grinding(7, 11, 236)?;
    assert_eq!(
        t.state(),
        hex!("0012caf0067212c52ce4186c297612223708a1437a9ee9433a8e06db84a046e7")
    );
    Ok(())
}

#[test]
fn invalid_grinding_preserves_state() -> Result<(), Error> {
    let mut t = init::<K>()?;
    let before = t.state();
    assert_eq!(t.verify_grinding(0, 257, 0), Err(Error::InvalidDifficulty));
    assert_eq!(
        t.verify_grinding(0, 256, u64::MAX),
        Err(Error::InvalidNonce)
    );
    assert_eq!(t.state(), before);
    Ok(())
}

#[cfg(feature = "prover")]
#[test]
fn grinding_binds_queries() -> Result<(), Error> {
    for bits in [0, 8, 14, 16] {
        let mut prover = init::<K>()?;
        let mut verifier = init::<K>()?;
        let nonce = prover.grind(7, bits)?;
        if bits == 8 {
            assert_eq!(nonce, 236);
        }
        if bits == 0 {
            assert_eq!(nonce, 0);
        } else {
            assert!(nonce > 0);
            assert_eq!(
                verifier.verify_grinding(7, bits, nonce - 1),
                Err(Error::InvalidNonce)
            );
        }
        verifier.verify_grinding(7, bits, nonce)?;
        let digest = verifier.state();
        assert!(u16::from_be_bytes([digest[0], digest[1]]).leading_zeros() >= bits);
        assert_eq!(
            prover.challenge_bytes(b"q", 7)?,
            verifier.challenge_bytes(b"q", 7)?
        );
    }
    let mut t = init::<K>()?;
    assert_eq!(t.grind(0, 257), Err(Error::InvalidDifficulty));
    Ok(())
}
