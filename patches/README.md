# Patched leanVM (Poseidon2 outer) and fixture provenance

## Upstream

- Repository: <https://github.com/leanEthereum/leanVM>
- Commit: `521e2b25005600713d485a0fa9e89d8db240baec` (`521e2b2`)

## What the patch changes

`leanvm-521e2b2-poseidon2-outer.patch` adds a `poseidon2-outer` feature to upstream's `verifier`, `fiat_shamir_prover`, `pcs`,
`lean_vm_core`, `dispatch` and `lean_vm` crates. With the feature on:

- the outer Merkle tree of the PCS is Goldilocks Poseidon2 instead of Keccak-256;
- the Fiat-Shamir duplex sponge is Goldilocks Poseidon2 instead of Keccak-f\[1600\];
- everything inside the VM is unchanged: the `KECCAK` instruction, the bytecode's IV and the statement hashes stay
  Keccak-256.

Poseidon2 matches `starkryoshka-transcript` bit for bit (`crates/verifier/src/poseidon2_outer.rs`). A digest with a
noncanonical lane is refused: a root in `next_digest`, a child in `hash_pair_bytes`, which returns `None` and never
hashes such a child as another digest. The feature also records the verifier's field operations, for the
`export_leanvm_trace` example. It is off by default, and without it every changed path is upstream's Keccak code.

## The fixtures come from the patched leanVM, not from vanilla upstream

`adapters/leanvm-verifier/fixtures/` holds a proof made by THIS PATCHED leanVM built with `--features poseidon2-outer`.
Vanilla upstream at `521e2b2` commits with Keccak and makes different proofs. `starkryoshka-leanvm-verifier` only
verifies the Poseidon2 variant: a vanilla proof's transcript is another one, and it is rejected.

| Fixture | Exporter output | What it is |
| --- | --- | --- |
| `leanvm.proof` | `proof.bin` | The aggregate proof (`AggregateProof::to_bytes`): 4 leanXMSS signatures, 1 leanSPHINCS signature, 1 blob, rate `2^-4` |
| `leanvm.claims` | `claims.bin` | Its claims (`AggregateClaims::to_bytes`) |
| `guest.iv` | `iv.bin` | The Fiat-Shamir IV of the aggregation guest's bytecode |
| `guest.zz` | packed from `bytecode.bin` | The guest's stacked bytecode, packed as described below |

## Re-exporting

```sh
git clone https://github.com/leanEthereum/leanVM && cd leanVM
git checkout 521e2b25005600713d485a0fa9e89d8db240baec
git apply /path/to/starkryoshka/patches/leanvm-521e2b2-poseidon2-outer.patch
cp /path/to/starkryoshka/patches/export_leanvm_golden.rs crates/lean_vm/examples/
mkdir -p /tmp/golden
cargo run --release -p lean_vm --features poseidon2-outer --example export_leanvm_golden -- /tmp/golden
```

This writes `proof.bin`, `claims.bin`, `iv.bin` and `bytecode.bin` (64 MiB). Past the release build, the run takes
seconds and peaks at about 2.1 GB of RAM. The keys, messages and blob are fixed, and the export is deterministic:
three exports gave identical bytes. The last was on 2026-12-25, after the `hash_pair_bytes` change. Its `proof.bin`,
`claims.bin` and `iv.bin` are byte-identical to `leanvm.proof`, `leanvm.claims` and `guest.iv`. Its `bytecode.bin` has
SHA-256 `fb4c9bc27fb3dbc0e2163b65f8fed8dab263522182e47b754e428a343f93cef2`, and `guest.zz` decodes to it word for
word.

To regenerate the patch from a patched checkout (the exporter stays out of it):

```sh
git diff -- . ':!crates/lean_vm/examples/export_leanvm_golden.rs' > leanvm-521e2b2-poseidon2-outer.patch
```

`git diff` leaves out untracked files. The patch's two new files, `crates/lean_vm/examples/export_leanvm_trace.rs` and
`crates/verifier/src/poseidon2_outer.rs`, must be marked first with `git add -N`.

## `guest.zz`

The guest's stacked bytecode is `2^23` words, 64 MiB, mostly padding, so it is checked in packed. `guest.zz` is a
standard zlib stream (RFC 1950: deflate, 32 KiB window, compression level 9, no preset dictionary) of this payload:

```text
u32 LE              distinct   the number of dictionary words (32152)
u32 LE              code       the instructions before the padding (444389)
distinct x u64 LE              the dictionary
12 x (code + code) bytes       for each bus slot 3..15: the low bytes, then the high bytes,
                               of each row's u16 index into the dictionary
```

Word `s * 2^19 + pc` of the bytecode is slot `s` of instruction `pc`. Slots 0..3 and 15 are zero. From row `code` on,
every row is the padding instruction: slot 3 is 4, slot 4 is 1, the rest zero. `vectors::guest_words` in
`adapters/leanvm-verifier/src/vectors.rs` decodes exactly this with `miniz_oxide` (`decompress_to_vec_zlib_with_limit`).

`guest_zz.py` packs and checks the format:

```sh
# guest.zz decodes to the exporter's bytecode.bin, word for word
python3 -I patches/guest_zz.py check adapters/leanvm-verifier/fixtures/guest.zz /tmp/golden/bytecode.bin
# rebuild guest.zz from bytecode.bin, byte-identical
python3 -I patches/guest_zz.py pack /tmp/golden/bytecode.bin /tmp/golden/guest.zz --like adapters/leanvm-verifier/fixtures/guest.zz
```

Any order of the dictionary decodes to the same bytecode. The order in the checked-in file is not a function of the
bytecode: it lists `g^0 .. g^11943` first, then other words. The script that produced it was never checked in. So
`pack --like` reuses the dictionary order of an existing file and recomputes everything else from `bytecode.bin`:
`code`, the index columns and the zlib stream. Without `--like`, `pack` orders the dictionary by first occurrence. That
gives a different file that decodes to the same words. The zlib bytes depend on the deflate implementation. The
reference is Python's `zlib` module (zlib 1.2.12; `zlib.compress(payload, 9)`). It reproduces the checked-in stream
exactly from its payload.

## Manifest (SHA-256)

| File | SHA-256 |
| --- | --- |
| `patches/leanvm-521e2b2-poseidon2-outer.patch` | `d83a0287664548efdbe3c42dea05fb13cc3f4fe47dba64b8ae1c89d9132a08f5` |
| `patches/export_leanvm_golden.rs` | `2d105590df5b6a6fa3a09d52b8d613e7c0308e0f739d874df0c0f4586fd626f0` |
| `patches/guest_zz.py` | `6d88a9a9ddf7ccb048520c565ed7d3aa9a525fdbf6c4dc4c038c778e1b9e5e93` |
| `adapters/leanvm-verifier/fixtures/leanvm.proof` (161,136 B) | `0fb9e10fecffe9b02a8a5c2a34b92f96f999481579d93d7d4bc2ad39132b486c` |
| `adapters/leanvm-verifier/fixtures/leanvm.claims` (449 B) | `006a1d4784c3a796dca95bdb800a8474e38b01832a87c3458b4ed9dff7df2ecd` |
| `adapters/leanvm-verifier/fixtures/guest.iv` (32 B) | `8486f5900058ab18542fd2ad7bdb6bfeb82d56f01a7eb1388d37138e6b81d6c8` |
| `adapters/leanvm-verifier/fixtures/guest.zz` (757,555 B) | `0d8e0645e0184511b614a08e7e4b0908edce724f20c843c462c960c9c8aebab9` |
| `bytecode.bin` from the exporter (not checked in, 67,108,864 B) | `fb4c9bc27fb3dbc0e2163b65f8fed8dab263522182e47b754e428a343f93cef2` |

Check with `shasum -a 256 <file>`. The patch's hash changes whenever it is regenerated. Update this table with it.
