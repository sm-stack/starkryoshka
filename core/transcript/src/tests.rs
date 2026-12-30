use super::{Digest, Domain, Hasher, Keccak256Hasher as K, Transcript, TranscriptError as Error};
use hex_literal::hex;
use starkryoshka_field::{Ef, Fp};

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
fn evm_state_chain() -> Result<(), Error> {
    let mut t = init::<K>()?;
    assert_eq!(
        t.state(),
        hex!("4b7909d64c447fd46c2694848c33af2bc8c523849e03e0be385b7295908e0ee9")
    );
    t.absorb_fields(b"vals", 42, &[Fp::ONE, Fp::TWO])?;
    assert_eq!(
        t.state(),
        hex!("aa8c80c4a515a24205c067813e7940448d7b3f81837d98cac422c8bad3867358")
    );
    let value = t.challenge_field(b"field", 1)?;
    assert_eq!(
        value.to_be_bytes(),
        hex!("502846a4f6d1fd79c78b3ae22cc956c50ebd2d0f9b74b08d")
    );
    assert_eq!(
        t.state(),
        hex!("502846a4f6d1fd79c78b3ae22cc956c50ebd2d0f9b74b08dd6d1769e871a6d34")
    );
    t.verify_grinding(3, 0, 0x0102_0304_0506_0708)?;
    assert_eq!(
        t.state(),
        hex!("d290ad1c45d3bac2c30f9bfcbb688175ead78ca1a3ffcb6dc493e908290caa44")
    );
    let mut indices = [0; 5];
    t.challenge_indices(b"idx", 3, 13, &mut indices)?;
    assert_eq!(indices, [805, 3902, 2965, 5365, 1396]);
    assert_eq!(
        t.state(),
        hex!("2ba7ab0c8854a1f8acd5ad08a8eae1e6ec895c14129b38e68f8e5a3d9b34c3cb")
    );
    assert_eq!(
        t.challenge_bytes(b"end", 4)?,
        hex!("79b74176c54ef626bd19c4364b5b2c1215c4af25c869448c540cd35d002e46df")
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
    a.absorb_fields(b"empty", 2, &[] as &[Fp])?;
    b.absorb(b"empty", 2, &[])?;
    a.absorb_fields(b"many", 3, &[Fp::ZERO; 20])?;
    b.absorb(b"many", 3, &[0; 160])?;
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
        digest[7] = self.0;
        digest
    }
}

#[test]
fn alternate_suite_filter_and_exact_difficulty() -> Result<(), Error> {
    let mut t = init::<LastByte>()?;
    let x = t.challenge_field_with_filter(b"oods", 1, |x| x != Ef::ZERO && x != Ef::ONE)?;
    assert_eq!(x, Ef::from_base(Fp::TWO));
    assert_eq!(t.state()[7], 2);
    let before = t.state();
    assert_eq!(t.verify_grinding(1, 64, 1), Err(Error::InvalidNonce));
    assert_eq!(t.state(), before);
    t.verify_grinding(1, 63, 1)?;
    assert_eq!(t.state()[7], 1);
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
    assert_eq!(t.verify_grinding(7, 8, 897), Err(Error::InvalidNonce));
    assert_eq!(t.verify_grinding(8, 8, 898), Err(Error::InvalidNonce));
    assert_eq!(t.verify_grinding(7, 9, 898), Err(Error::InvalidNonce));
    assert_eq!(t.state(), before);
    t.verify_grinding(7, 8, 898)?;
    assert_eq!(
        t.state(),
        hex!("00d212a94540c23bc89879920c5b126a5d6aba8c575ec9f4104f9e93b0497afd")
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
fn worker_counts_preserve_grinding() -> Result<(), Error> {
    use super::{poseidon2::StageATranscript, protocol::Coins};
    let capacity = [Fp::MINUS_ONE, Fp::TWO, Fp::ONE, Fp::from_u64(123)];
    let search = |workers| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .map_err(|_| Error::WorkerPool)?
            .install(|| {
                let mut stage = StageATranscript::new(capacity);
                let mut outer = init::<K>()?;
                let a = stage.grind(0, 14)?;
                let b = outer.grind_from(1, 14, 97)?;
                Ok::<_, Error>((a, stage.state(), b, outer.state()))
            })
    };
    let serial = search(1)?;
    assert_eq!(serial, search(4)?);
    let mut stage = StageATranscript::new(capacity);
    let mut outer = init::<K>()?;
    stage.verify_grinding(0, 14, serial.0)?;
    outer.verify_grinding(1, 14, serial.2)?;
    assert_eq!((stage.state(), outer.state()), (serial.1, serial.3));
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
            assert_eq!(nonce, 898);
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
    // A search from past the first nonce finds the next valid one.
    let first = init::<K>()?.fork().grind(7, 8)?;
    let next = init::<K>()?.grind_from(7, 8, first + 1)?;
    assert!(next > first);
    init::<K>()?.verify_grinding(7, 8, next)?;
    assert_eq!(init::<K>()?.grind_from(7, 8, first)?, first);
    let mut t = init::<K>()?;
    assert_eq!(t.grind(0, 257), Err(Error::InvalidDifficulty));
    Ok(())
}

#[derive(Default)]
struct RejectFirst(u8);
impl Hasher for RejectFirst {
    fn update(&mut self, bytes: &[u8]) {
        if let Some(&x) = bytes.last() {
            self.0 = x;
        }
    }
    fn finalize(self) -> Digest {
        let mut digest = [0; 32];
        if self.0 == 0 {
            digest[8..16].copy_from_slice(&starkryoshka_field::MODULUS.to_be_bytes());
        }
        digest[23] = self.0;
        digest
    }
}
#[test]
fn retry_and_cubic_encoding() -> Result<(), Error> {
    let mut channel = init::<RejectFirst>()?;
    assert_eq!(
        channel.challenge_field(b"c", 0)?,
        Ef([Fp::ZERO, Fp::ZERO, Fp::ONE])
    );
    assert_eq!(channel.state()[23], 1);
    let mut a = init::<K>()?;
    let mut b = init::<K>()?;
    let x = Ef([Fp::ONE, Fp::TWO, Fp::MINUS_ONE]);
    a.absorb_field(b"cubic", 1, x)?;
    b.absorb(b"cubic", 1, &x.to_be_bytes())?;
    assert_eq!(a.state(), b.state());
    Ok(())
}

#[test]
fn algebraic_frames() -> Result<(), Error> {
    use crate::{
        poseidon2::{StageATranscript, decode, encode},
        protocol::Coins,
    };
    let mut a = StageATranscript::new([Fp::ONE; 4]);
    let mut b = a.clone();
    let x = Ef([Fp::ONE, Fp::TWO, Fp::MINUS_ONE]);
    // Extension elements are flattened, with zero padding in the last block.
    a.absorb_base_fields(&x.0);
    b.absorb_fields(b"w", 2, &[x, Ef::ZERO])?;
    assert_eq!(a.state(), b.state());
    b.absorb_fields(b"w", 2, &[x])?;
    assert_ne!(a.state(), b.state());
    let mut bytes = encode(a.state());
    assert_eq!(decode(&bytes), Some(a.state()));
    bytes[24..].copy_from_slice(&starkryoshka_field::MODULUS.to_be_bytes());
    assert_eq!(decode(&bytes), None);
    let mut coins = [Ef::ZERO; 5];
    a.challenge_fields(b"round", 2, &mut coins)?;
    assert_ne!(coins[0], coins[4]);
    let mut other = a.clone();
    a.verify_grinding(1, 0, 0)?;
    assert!(
        other
            .verify_grinding(1, 0, starkryoshka_field::MODULUS)
            .is_err()
    );
    other.verify_grinding(1, 0, 1)?;
    assert_ne!(a.state(), other.state());
    Ok(())
}

#[test]
fn batched_keccak_and_poseidon2_match_scalar() -> Result<(), Error> {
    use crate::poseidon2::Poseidon2;
    let pairs: [(Digest, Digest); 4] = core::array::from_fn(|i| {
        let mut l = [0u8; 32];
        let mut r = [0u8; 32];
        l[0] = u8::try_from(i + 1).unwrap_or(1);
        r[31] = u8::try_from((i + 1) * 7).unwrap_or(7);
        (l, r)
    });
    let fast_nodes = K::hash_nodes_x4(
        2,
        11,
        [
            (&pairs[0].0, &pairs[0].1),
            (&pairs[1].0, &pairs[1].1),
            (&pairs[2].0, &pairs[2].1),
            (&pairs[3].0, &pairs[3].1),
        ],
    )?;
    for (i, &(l, r)) in pairs.iter().enumerate() {
        let scalar = K::hash(Domain::Node, &[&[2], &11u32.to_be_bytes(), &l, &r])?;
        assert_eq!(fast_nodes[i], scalar);
    }
    for len in [1usize, 13, 14, 15, 16, 32] {
        let mut leaves = [[Fp::ZERO; 32]; 4];
        for (l, row) in leaves.iter_mut().enumerate() {
            for (k, slot) in row[..len].iter_mut().enumerate() {
                *slot = Fp::from_u64((l * 100 + k + 1) as u64);
            }
        }
        let indices = [10u64, 11, 12, 13];
        let fast_leaves = K::hash_field_leaves_x4(
            1,
            indices,
            [
                &leaves[0][..len],
                &leaves[1][..len],
                &leaves[2][..len],
                &leaves[3][..len],
            ],
        )?;
        for i in 0..4 {
            let scalar = K::hash_fields(
                Domain::Leaf,
                &[&[1], &indices[i].to_be_bytes()],
                &leaves[i][..len],
            )?;
            assert_eq!(fast_leaves[i], scalar);
        }
    }
    let mut s4 = [[Fp::ZERO; 4]; 16];
    let mut s1 = [[Fp::ZERO; 16]; 4];
    for l in 0..4 {
        for j in 0..16 {
            let v = Fp::from_u64((l * 17 + j + 3) as u64);
            s4[j][l] = v;
            s1[l][j] = v;
        }
        Poseidon2::permute(&mut s1[l]);
    }
    Poseidon2::permute_x4(&mut s4);
    for l in 0..4 {
        for j in 0..16 {
            assert_eq!(s4[j][l], s1[l][j]);
        }
    }
    Ok(())
}

#[cfg(feature = "prover")]
#[test]
fn both_searches_include_the_last_nonce() -> Result<(), Error> {
    // The fast Keccak search uses `u64::MAX` as its sentinel; the generic
    // search is inclusive. Both must return it.
    let mut fast = init::<K>()?;
    let mut check = fast.fork();
    assert_eq!(fast.grind_from(3, 0, u64::MAX)?, u64::MAX);
    check.verify_grinding(3, 0, u64::MAX)?;
    assert_eq!(fast.state(), check.state());
    let mut generic = init::<LastByte>()?;
    assert_eq!(generic.grind_from(3, 0, u64::MAX)?, u64::MAX);
    // Past the last valid nonce the space is exhausted.
    let mut none = init::<K>()?;
    assert_eq!(
        none.grind_from(3, 256, u64::MAX - 1),
        Err(Error::NonceExhausted)
    );
    Ok(())
}
