# Starkryoshka in Blood

An experimental port of the Rust crates to Blood `0.0.30`. It lives on `exp/harry/blood-full-rewrite` only. The
Rust crates are unchanged, and every package here has to produce the same bytes.

| Package | Rust crate | Rust lines | Blood lines |
|---|---|---|---|
| `prover_isa` | `prover/prover-isa` | 1,028 | 1,297 |
| `statement` | `adapters/statement` | 44 | 50 |
| `field` | `core/field` | 1,863 | 1,388 |
| `transcript` | `core/transcript` | 2,778 | 2,401 |
| `merkle` | `core/merkle` | 1,557 | 1,289 |
| `leanvm_verifier` | `adapters/leanvm-verifier` | 9,150 | 8,255 |
| `leanpcs` | `core/leanpcs` | 1,124 | 941 |
| `gkr_keccak` | `core/gkr-keccak` | 9,964 | 8,961 |
| `sdk`, `sdk_examples` | `sdk/starkryoshka-sdk` | 538 | 636 |
| total | | 28,046 | 25,218 |

Lines include tests and comments. Part of the difference is x86-64 and AArch64 intrinsics, which Blood replaces
with `std.simd` and `std.u64.clmul`. Of the 538 lines of the Rust SDK, 60 are the crate itself and the rest its
tests and examples.

## Commands

Run these from this directory, with `~/.blood/bin` on `PATH`.

```sh
blood check && blood lint
blood test --release            # everything
blood test --skip-tag slow      # without optimization, except a proof about 2^23 words that then takes minutes
interop/check.sh 7 8            # needs cargo: live comparison with Rust, for the given seeds
blood build interop.main --lto thin -o /tmp/interop && /tmp/interop bench [NAME]
/tmp/interop client [NAME]      # client proofs: leanPCS, the Keccak GKR and leanSPHINCS
blood build sdk_examples.pq_signature_verify.main --lto thin -o /tmp/example && /tmp/example
```

`interop` has the same commands in both languages (`interop/rust` is a standalone crate):

- `vectors` prints 409 deterministic results of all packages.
- `prove SEED` prints Merkle openings, grinding nonces and openings of binary tables. `verify` checks such records
  from standard input, and checks that about 6,300 tampered copies of them are rejected.
- `guest SEED` prints what needs the 2^23 words of the leanVM guest: every cell of four aggregate witnesses, the
  operation counts, both real aggregate proofs, and openings of the whole program at the proofs' points and at
  points from the seed. `verify` takes its records too.
- `client-proofs SEED` prints 30 proofs: single and paired openings of leanPCS, memberships, and a transfer, a chain of
  64 hashes and a leanSPHINCS:160-v1 signature, each direct and indexed, in all three suites. `verify` takes them and
  rejects 5,413 tampered copies. `digests` shortens such records from standard input.
- `bench [NAME]` and `client [NAME]` time the same work under the same names. A `$` in a name stands for its end.
- `trap KIND` (Blood only) reads a value that the witness recorder tags. It has to exit with 101.

`interop/fixtures` holds Rust's output, so `blood test interop` compares bytes without cargo. `check.sh` repeats it
live, adds `guest`, and lets each side verify what the other one proved. Of the client proofs, which are 9 MB, the
fixture has only digests.

A client proof has fresh masks, so two of them never agree. `interop/rust` therefore replaces the randomness of the
operating system (`RUSTFLAGS='--cfg getrandom_backend="custom"'`, see `interop/rust/src/entropy.rs`), and Blood provides
the layer `interop.client.Seeded` for `std.sys.Random`. Neither touches the crates or packages themselves.

## Speed

Apple M4 Pro, best of three interleaved rounds, one thread. Blood uses `--lto thin`, Rust its release profile
(fat LTO, one codegen unit). Nanoseconds per operation unless noted.

| Benchmark | Blood | Rust | Rust / Blood |
|---|---|---|---|
| `Fp` multiplication | 3.03 | 3.03 | 1.00 |
| `Ef` multiplication | 6.05 | 6.94 | 1.15 |
| `Fp` batch inversion, 2^16 | 6.09 | 6.25 | 1.03 |
| NTT over `Fp`, 2^20, per butterfly | 3.21 | 3.23 | 1.01 |
| DIF plan over `Fp`, 2^20, per butterfly | 0.82 | 0.74 | 0.90 |
| DIF plan over `Ef`, 2^18, per butterfly | 2.20 | 4.47 | 2.03 |
| Fold over `Ef`, 2^20 | 5.80 | 6.16 | 1.06 |
| Poseidon2, one state | 758 | 818 | 1.08 |
| Poseidon2, four states, per state | 548 | 603 | 1.10 |
| Poseidon2, eight states, per state | 433 | 431 | 1.00 |
| Keccak-256, 1 MiB, per byte | 0.99 | 1.13 | 1.13 |
| Keccak parents in fours, per parent | 69.9 | 67.1 | 0.96 |
| Keccak grinding, 20 bits | 56.1 ms | 52.4 ms | 0.93 |
| Stage A grinding, 20 bits | 270 ms | 295 ms | 1.09 |
| Keccak tree, 2^18 leaves, per leaf | 68.1 | 69.3 | 1.02 |
| Poseidon2 tree, 4^9 leaves, per leaf | 184 | 198 | 1.08 |

With all threads: Keccak grinding 6.5 and 6.5 ms, Stage A grinding 30.7 and 33.5 ms, Keccak tree 8.9 and 10.7 ns,
Poseidon2 tree 22.8 and 25.0 ns per leaf.

### Binary fields and the client's opening path

The same machine and builds, best of four to six rounds, and of one or two for times above 50 ns. NTT and oracle
times are nanoseconds per word of codeword, with 64 lanes per row.

| Benchmark | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| `encode_rows`, 2^14 rows | 3.08 | 3.84 | 1.25 | 0.54 | 1.10 | 2.06 |
| `encode_rows`, 2^15 rows | 3.38 | 4.17 | 1.23 | 0.55 | 1.03 | 1.87 |
| `encode_rows`, 2^16 rows | 3.71 | 4.46 | 1.20 | 0.63 | 1.02 | 1.62 |
| `encode_rows`, 2^17 rows | 3.98 | 4.75 | 1.19 | 0.69 | 1.08 | 1.57 |
| `encode_rows`, 2^18 rows | 4.22 | 5.05 | 1.20 | 0.75 | 1.22 | 1.62 |
| `encode_rows`, 2^16 rows, coset 5 | 4.16 | 4.46 | 1.07 | 0.68 | 1.02 | 1.51 |
| `encode_base`, 2^12 rows, rate 1/16 | 64.6 | 65.3 | 1.01 | 8.03 | 7.92 | 0.99 |
| `encode_base`, 2^14 rows, rate 1/16 | 65.3 | 66.2 | 1.01 | 7.70 | 7.97 | 1.03 |
| `encode_base`, 2^14 rows, rate 1/4 | 65.1 | 65.9 | 1.01 | 7.82 | 8.13 | 1.04 |
| `encode_base`, 2^16 rows, rate 1/4 | 65.7 | 66.5 | 1.01 | 7.78 | 8.12 | 1.04 |
| Guest tree, 2^27 words | 9,101 ms | 9,229 ms | 1.01 | 1,189 ms | 1,433 ms | 1.20 |
| Guest opening, 2^23 words | 6,068 ms | 6,163 ms | 1.02 | 808 ms | 909 ms | 1.13 |

| Benchmark, one thread | Blood | Rust | Rust / Blood |
|---|---|---|---|
| GF(2^64) butterfly | 0.45 | 0.48 | 1.07 |
| GF(2^192) fold by a coin, per result | 2.61 | 1.70 | 0.65 |
| GF(2^192) inner product, per term | 2.29 | 1.08 | 0.47 |
| GF(2^192) by GF(2^64) inner product, per term | 0.90 | 0.46 | 0.51 |
| GF(2^192) product, chained | 7.22 | 3.90 | 0.54 |
| Verifier: `K` product, chained | 5.28 | 8.11 | 1.54 |
| Verifier: `E` product, chained | 7.35 | 30.4 | 4.14 |
| Verifier: `E` square, chained | 5.51 | 13.3 | 2.42 |
| Verifier: `E` inverse | 419 | 503 | 1.20 |
| Aggregate verification | 7.32 ms | 13.5 ms | 1.84 |
| Aggregate witness | 95.8 ms | 113 ms | 1.18 |

What helped the additive NTT, in order:

- A fixed twist needs no second fold. `floor(y t / P)` is the high word of `y * floor(t X^64 / P)` exactly, so a
  butterfly is two products and one fold (0.81 to 0.49 ns per word).
- LLVM turns the mask-and-shift bit reversal on `simd<u64, 2>` into `rev64` and `rbit`, and `q ^ q.rotate_left(1)`
  into `rax1` (0.49 to 0.46 ns).
- Two layers at once halve the loads and stores.
- With several threads, the high layers run on strips that fit a core's L2, and write each row once. Strips are
  slower on one thread, so that case stays in place.

What the compiler limits:

- `std.u64.clmul` gives the low word only, and no intrinsic gives the high one. Each full product costs a second
  product of bit-reversed factors. Sums of products need twice Rust's vector multiplications and run at about half
  its speed. Karatsuba on 32-bit halves needs three products: 0.83 instead of 0.57 ns.
- Tree building is bound by Poseidon2, more than 90% of `encode_base`, where both languages are equal. So the faster
  NTT moves a whole oracle by a few percent only.

The Rust verifier and its field operators use portable products, since the crate also runs inside a zkVM. Blood's
use `prover_isa`. The gain in those rows would be open to a native Rust verifier too. Their Rust baseline is a build
without the witness recorder and the counters (`cargo build --no-default-features`).

### Client proofs

The same machine and builds. Every run alternates between the two languages with nothing else started. Blood's pool and
Rust's rayon use one thread or all twelve.

Both provers get the same masks, so they write the same bytes and search the same nonces. This matters: a search takes
from nothing to several times its mean, and the best of a few proofs with fresh masks differed by a factor of two
between runs. Provers of circuits show the mean over the masks of four seeds (eight up to B = 256), with the better of
two runs for each, and on twelve threads mostly the better of two such means. The other rows are the best of 2 to 120
runs. The construction always masks, so there is no plain mode to compare.

`n` is the logarithm of the committed 64-bit words, and B the number of Keccak-f[1600] permutations, a chain from a
private word to a public one. "Indexed" proofs are for a verifier that has only a short key. leanSPHINCS is the complete
proof for upstream's test signature: native evaluation, trace, commitment, GKR and opening.

| leanPCS, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| Poseidon2, 1/4: commit, 2^16 | 16.9 | 17.0 | 1.00 | 2.64 | 2.69 | 1.02 |
| Poseidon2, 1/4: open, 2^16 | 73.0 | 72.1 | 0.99 | 10.3 | 10.6 | 1.03 |
| Poseidon2, 1/4: commit, 2^18 | 68.7 | 68.6 | 1.00 | 8.44 | 8.79 | 1.04 |
| Poseidon2, 1/4: open, 2^18 | 177 | 174 | 0.98 | 24.6 | 26.6 | 1.08 |
| Poseidon2, 1/4: commit, 2^20 | 278 | 278 | 1.00 | 32.0 | 33.5 | 1.05 |
| Poseidon2, 1/4: open, 2^20 | 214 | 211 | 0.98 | 30.4 | 31.1 | 1.03 |
| Poseidon2, 1/16: commit, 2^16 | 66.2 | 66.1 | 1.00 | 8.84 | 8.51 | 0.96 |
| Poseidon2, 1/16: open, 2^16 | 22.5 | 22.3 | 0.99 | 3.78 | 4.09 | 1.08 |
| Poseidon2, 1/16: commit, 2^18 | 268 | 267 | 1.00 | 32.3 | 31.9 | 0.99 |
| Poseidon2, 1/16: open, 2^18 | 164 | 162 | 0.99 | 24.5 | 26.1 | 1.06 |
| Poseidon2, 1/16: commit, 2^20 | 1,079 | 1,079 | 1.00 | 125 | 128 | 1.02 |
| Poseidon2, 1/16: open, 2^20 | 428 | 425 | 0.99 | 63.0 | 60.4 | 0.96 |
| SHAKE, 1/2: commit, 2^16 | 1.09 | 1.18 | 1.07 | 0.37 | 0.41 | 1.11 |
| SHAKE, 1/2: open, 2^16 | 23.3 | 22.7 | 0.98 | 4.07 | 4.25 | 1.04 |
| SHAKE, 1/2: commit, 2^18 | 4.67 | 4.94 | 1.06 | 0.99 | 1.21 | 1.22 |
| SHAKE, 1/2: open, 2^18 | 33.0 | 31.9 | 0.97 | 6.25 | 8.33 | 1.33 |
| SHAKE, 1/2: commit, 2^20 | 20.1 | 21.2 | 1.05 | 3.09 | 3.73 | 1.21 |
| SHAKE, 1/2: open, 2^20 | 50.7 | 50.4 | 0.99 | 8.58 | 10.7 | 1.25 |

| Keccak GKR, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| Poseidon2, 1/4: prove, B = 64 | 123 | 128 | 1.04 | 23.7 | 33.7 | 1.42 |
| Poseidon2, 1/4: prove indexed, B = 64 | 244 | 250 | 1.03 | 42.7 | 54.5 | 1.28 |
| Poseidon2, 1/4: prove, B = 256 | 225 | 233 | 1.04 | 41.9 | 54.2 | 1.29 |
| Poseidon2, 1/4: prove indexed, B = 256 | 215 | 223 | 1.04 | 43.6 | 56.1 | 1.29 |
| Poseidon2, 1/4: prove, B = 1,024 | 261 | 279 | 1.07 | 52.6 | 72.5 | 1.38 |
| Poseidon2, 1/4: prove indexed, B = 1,024 | 273 | 286 | 1.04 | 57.5 | 72.6 | 1.26 |
| Poseidon2, 1/4: prove, B = 4,096 | 632 | 682 | 1.08 | 107 | 151 | 1.41 |
| Poseidon2, 1/4: prove indexed, B = 4,096 | 692 | 712 | 1.03 | 118 | 142 | 1.20 |
| Poseidon2, 1/16: prove, B = 64 | 259 | 262 | 1.01 | 41.8 | 51.3 | 1.23 |
| Poseidon2, 1/16: prove indexed, B = 64 | 331 | 346 | 1.05 | 56.1 | 68.9 | 1.23 |
| Poseidon2, 1/16: prove, B = 256 | 379 | 392 | 1.03 | 62.9 | 74.6 | 1.19 |
| Poseidon2, 1/16: prove indexed, B = 256 | 368 | 383 | 1.04 | 65.0 | 76.8 | 1.18 |
| Poseidon2, 1/16: prove, B = 1,024 | 613 | 626 | 1.02 | 102 | 120 | 1.17 |
| Poseidon2, 1/16: prove indexed, B = 1,024 | 532 | 539 | 1.01 | 94.6 | 111 | 1.17 |
| Poseidon2, 1/16: prove, B = 4,096 | 1,680 | 1,701 | 1.01 | 252 | 291 | 1.16 |
| Poseidon2, 1/16: prove indexed, B = 4,096 | 1,733 | 1,744 | 1.01 | 260 | 283 | 1.09 |
| SHAKE, 1/2: prove, B = 64 | 29.9 | 35.1 | 1.17 | 11.2 | 20.5 | 1.84 |
| SHAKE, 1/2: prove indexed, B = 64 | 51.5 | 58.5 | 1.14 | 17.8 | 29.4 | 1.65 |
| SHAKE, 1/2: prove, B = 256 | 48.9 | 55.9 | 1.14 | 18.7 | 30.8 | 1.64 |
| SHAKE, 1/2: prove indexed, B = 256 | 56.8 | 64.9 | 1.14 | 22.6 | 35.3 | 1.56 |
| SHAKE, 1/2: prove, B = 1,024 | 71.0 | 86.1 | 1.21 | 28.6 | 48.6 | 1.70 |
| SHAKE, 1/2: prove indexed, B = 1,024 | 86.2 | 98.5 | 1.14 | 33.7 | 51.0 | 1.52 |
| SHAKE, 1/2: prove, B = 4,096 | 202 | 241 | 1.20 | 53.9 | 99.0 | 1.84 |
| SHAKE, 1/2: prove indexed, B = 4,096 | 263 | 282 | 1.07 | 65.6 | 91.5 | 1.40 |

| leanSPHINCS:160-v1, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| Poseidon2, 1/4: prove | 705 | 749 | 1.06 | 121 | 170 | 1.40 |
| Poseidon2, 1/4: prove indexed | 786 | 804 | 1.02 | 139 | 158 | 1.14 |
| Poseidon2, 1/4: preprocess, once | 272 | 271 | 1.00 | 34.1 | 33.2 | 0.97 |
| Poseidon2, 1/16: prove | 1,776 | 1,873 | 1.05 | 265 | 310 | 1.17 |
| Poseidon2, 1/16: prove indexed | 1,764 | 1,799 | 1.02 | 271 | 289 | 1.07 |
| Poseidon2, 1/16: preprocess, once | 1,082 | 1,110 | 1.03 | 127 | 128 | 1.01 |
| SHAKE, 1/2: prove | 224 | 267 | 1.19 | 58.7 | 112 | 1.91 |
| SHAKE, 1/2: prove indexed | 321 | 340 | 1.06 | 76.7 | 103 | 1.34 |
| SHAKE, 1/2: preprocess, once | 22.3 | 20.7 | 0.93 | 5.15 | 4.18 | 0.81 |

| Verifier, ms (serial in both) | Poseidon2, 1/4: Blood | Rust | Poseidon2, 1/16: Blood | Rust | SHAKE, 1/2: Blood | Rust |
|---|---|---|---|---|---|---|
| leanPCS, 2^16 | 2.45 | 3.10 | 2.06 | 2.64 | 0.71 | 1.66 |
| leanPCS, 2^20 | 3.79 | 4.40 | 3.14 | 3.73 | 1.11 | 2.18 |
| GKR, B = 64 | 3.45 | 5.24 | 3.08 | 4.70 | 0.97 | 3.08 |
| GKR indexed, B = 64 | 6.10 | 8.06 | 5.42 | 7.22 | 1.69 | 4.07 |
| GKR, B = 256 | 4.17 | 7.24 | 3.77 | 6.78 | 1.20 | 4.51 |
| GKR indexed, B = 256 | 6.21 | 8.21 | 5.50 | 7.31 | 1.70 | 4.08 |
| GKR, B = 1,024 | 4.75 | 12.6 | 4.22 | 11.9 | 1.58 | 9.69 |
| GKR indexed, B = 1,024 | 6.69 | 8.82 | 5.93 | 7.78 | 1.88 | 4.41 |
| GKR, B = 4,096 | 6.33 | 33.4 | 5.77 | 33.2 | 2.80 | 29.9 |
| GKR indexed, B = 4,096 | 7.49 | 9.74 | 6.82 | 8.48 | 2.16 | 4.81 |
| leanSPHINCS | 7.51 | 40.3 | 6.86 | 41.0 | 3.98 | 36.8 |
| leanSPHINCS indexed | 7.43 | 9.71 | 6.46 | 8.44 | 2.17 | 4.84 |

Rust's verifiers use portable products, as they also run inside a zkVM. The direct verifier transposes the whole circuit
with them. In Blood that step works on plain limbs with `prover_isa`, hence the larger gain at large B.

| Proof, bytes | Poseidon2, 1/4 | Poseidon2, 1/16 | SHAKE, 1/2 |
|---|---|---|---|
| leanPCS, 2^16 | 156,136 | 129,160 | 252,592 |
| leanPCS, 2^18 | 204,984 | 163,624 | 335,456 |
| leanPCS, 2^20 | 223,288 | 177,416 | 385,152 |
| GKR, B = 64 | 194,496 | 163,648 | 282,648 |
| GKR, B = 256 | 233,376 | 195,920 | 353,288 |
| GKR, B = 1,024 | 246,592 | 206,960 | 383,272 |
| GKR, B = 4,096 | 269,776 | 222,816 | 432,576 |
| GKR indexed, B = 64 | 357,152 | 301,296 | 565,720 |
| GKR indexed, B = 256 | 363,152 | 304,544 | 568,072 |
| GKR indexed, B = 1,024 | 381,488 | 321,216 | 619,200 |
| GKR indexed, B = 4,096 | 415,608 | 345,384 | 696,056 |
| leanSPHINCS | 269,840 | 223,360 | 431,424 |
| leanSPHINCS indexed | 416,912 | 343,808 | 701,464 |

Both languages give proofs of the same size, as they are the same bytes.

| Peak memory, MB | 1 thread: Blood | Rust | 12 threads: Blood | Rust |
|---|---|---|---|---|
| leanPCS, Poseidon2 1/4, 2^16 | 10 | 16 | 10 | 14 |
| leanPCS, Poseidon2 1/4, 2^20 | 115 | 103 | 116 | 105 |
| leanPCS, Poseidon2 1/16, 2^20 | 257 | 258 | 260 | 258 |
| leanPCS, SHAKE 1/2, 2^20 | 110 | 115 | 114 | 115 |
| GKR, Poseidon2 1/4, B = 64 | 15 | 22 | 20 | 24 |
| GKR, Poseidon2 1/4, B = 1,024 | 46 | 65 | 52 | 66 |
| GKR, Poseidon2 1/4, B = 4,096 | 150 | 213 | 138 | 212 |
| GKR indexed, Poseidon2 1/4, B = 4,096 | 270 | 320 | 262 | 309 |
| GKR, SHAKE 1/2, B = 4,096 | 128 | 185 | 129 | 167 |
| leanSPHINCS, Poseidon2 1/4 | 175 | 232 | 171 | 266 |
| leanSPHINCS indexed, Poseidon2 1/4 | 388 | 431 | 375 | 452 |
| leanSPHINCS, Poseidon2 1/16 | 323 | 341 | 300 | 385 |
| leanSPHINCS indexed, Poseidon2 1/16 | 608 | 657 | 584 | 680 |
| leanSPHINCS, SHAKE 1/2 | 153 | 215 | 130 | 246 |
| leanSPHINCS indexed, SHAKE 1/2 | 340 | 397 | 337 | 416 |

These are whole processes that build the circuit, and make the proof several times.

| Binary, stripped | Blood | Rust |
|---|---|---|
| Example `merkle_membership` | 1,459 KB | 1,644 KB |
| Example `pq_signature_verify` | 1,509 KB | 1,611 KB |

Where the differences come from:

- The instance rounds of a chi sumcheck are not Rust's. Five weighted products of neighbours on a cycle have rank four,
  so after a change of basis they take two products and a square. The messages are the same, and a Rust prover could do
  this too.
- `std.tasks.PoolTasks` starts a parallel loop in 1 to 10 us, so even loops of 50 us gain.
- Buffers that outlive a round. Each round of a layer filled 5 MB of sums with zeros on one thread before its tasks
  started. Keeping them, and clearing only the patterns in use inside the tasks, took about 10% off the layers at
  B = 4,096 on twelve threads, and 26% at B = 64, where splitting a single block had also cost more than it gave.

Blood is behind in a few rows. On one thread, openings take 1 to 3% longer. Preparing a key with SHAKE takes 1 ms longer
on twelve threads. An opening at rate 1/4 and 2^20 words needs 12% more memory. Commitments are Poseidon2 hashing, where
both languages are equal, so on one thread the proofs of both Poseidon2 suites are close.

## What is not ported

- The Rust counters `permutations()`, `parents()` and `leaves()`, and the global counters and recorder of
  `leanvm-verifier`. Blood has no mutable globals or thread-locals. The service `leanvm_verifier.Trace` replaces the
  latter: its layers `Trace.Count` and `Trace.Record` see every operation, and the default `Trace.Off` costs nothing.
- The errors `AllocationFailed` and `WorkerPool`. Blood traps when memory runs out, and its pool falls back to the
  calling thread.
- The table butterflies of `opening.rs` for hosts without carry-less products: `std.u64.clmul` has its own fallback.
- The trait `Oracle`. `Tree` takes its place, and a device plugs in through the service `Accelerator`. For leanPCS,
  a `Tree` can keep only the roots of its tiles and rebuild the opened ones.
- The recorder in the direct verifier of `gkr_keccak`. Rust records only memberships and indexed proofs for its
  recursion, and so does Blood.
- The checks of their own proofs that the Rust provers do in debug builds. The tests verify every proof anyway.
- The re-exports of the Rust SDK, which Blood does not have. `sdk` fixes the type arguments of each suite, and circuits
  keep their names in `gkr_keccak`.

## Blood 0.0.30 notes for the next packages

Language:

- There is no `usize`, `as`, `u128`, operator overloading, type alias, const generic or byte character literal.
  Array lengths are literals. Enums take no explicit discriminants, even with `@repr(u8)`.
- An untyped literal in a shift takes the type of the count: `1 << height` with a `u32` height is a `u32` and traps
  at run time. Write `1u64 << height`.
- Trait methods cannot declare `needs`. Put the effect in a free function over a description that the trait
  returns, as `transcript.grind` does with `Coins.work`. There are no associated types, supertraits or generic
  trait methods. Generic traits such as `Suite<D, C>` work.
- A failure parameter of a callback is implicit: write `f: () -> R fails E` without declaring `E`.
- Capturing closures can only be passed directly. A parallel worker cannot capture a closure parameter, so pass
  data. Inside closures, write `Option.Some` rather than `.Some`.
- A mutable subslice cannot be bound to a name, only passed: `f(mut xs[a..b])`.
- Generic code needs `T: std.Storable` to write to `[T]`, and sometimes `.clone()` even for `T: std.Copy`.
- A linear value has to be consumed on every path, `?` included. Use `defer x.release()`.
- Tests do not get default layers: wrap them in `provide { std.tasks.PoolTasks, ... }`.
- A free `priv` item is visible in its whole namespace, but `priv fn T.f` only in its own file. Calls from elsewhere
  give errors about something else, such as a missing `std.arena.Ordinal`.
- Closure types cannot state `needs`, and a closure runs under the layers of the place that wrote it. So a library
  cannot run a callback under its own layer. Let the caller write `provide`, and take the result afterwards, as
  `Graph.finish` does.
- `.len()` on a parameter declared `view [u8]` passes `blood check` and then fails in lowering with `invalid_bir`.
  Declare it `[u8]`.
- `fork` cannot capture a mutable slice. `std.tasks.par_for_chunks_mut` is the way to write in parallel.
- There is no `panic` and no way to catch a trap, so tests cannot expect one. `check.sh` runs such cases as processes.
- There are no array patterns in `let`, no tuple assignments and no re-exports. `.next`, `copy`, `clone` and `to_owned`
  are reserved as method names.
- A closure for a function with `needs { std.tasks.Tasks }` counts as parallel, so it cannot capture a service that is not
  shareable, such as `Trace`, and a `provide` inside it does not help. Dispatch with a `match` instead.
- Only a program's root may `provide` `PoolTasks` or `std.sys.Host`. A package that others import cannot have a `main`,
  which is why the examples of the SDK are a package of their own.
- Declarations in `_tests.blood` files are invisible to `blood build`, but their names still have to be unique.
- Arrays are not `Hash`: use tuples as keys. There is no `enumerate`, `split_at_mut` or `div_ceil`.
- `try` wraps one kind of failure. A call with three needs a handler that names them.

Performance:

- **Build with `--lto thin`.** The compiler splits a program into shards, and even `@inline(always)` is ignored
  across them. The `Ef` transform lost 60% when the program merely grew. `--lto full` was slower on some kernels.
- `@inline` is not enough for hot arithmetic. Use `@inline(always)`.
- Keep vector state in `simd` values across a kernel's interface. Converting from word arrays cost Keccak grinding
  up to 35%, depending on the build mode.
- `let x = big.array` copies. In a loop over rows of 600 bytes that cost more than the arithmetic. Index the source, or
  pass it to a function, which takes a view.
- `Vec.filled` writes on the calling thread. Keep large buffers, and clear them inside the tasks.
- Plain `+` and `-` on SIMD values check for overflow. Mark such functions `@overflow(wrap)`.
- Expressions select `eor3`, `rax1`, `xar` and `bcax` by themselves.
- Pass constant factors of a kernel as `simd` arguments to an `@inline(never)` function. Otherwise LLVM sees equal
  lanes and rebuilds them from general registers in the loop.
- `black_box` takes scalars only. Fold every limb of a result into it: with one limb, the compiler dropped two thirds
  of an inner product, which then looked as fast as Rust's.

Tools:

- `blood test` builds without optimization and stops a test after 30 s. Give heavy tests `@timeout(ms: ..)`, and use
  `--release` for a quick run.
- Nothing embeds a file. Tests read fixtures through `std.sys.Fs`, relative to the current directory.
- `blood lint` warns about catch-all arms that drop a failure. Name the failures.
- `blood-lint.json` allows `large_copy_struct`. Vector bundles such as `WidePair` have to be `Copy` to stay in registers.
