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
| `gkr_keccak` | `core/gkr-keccak` | 9,964 | 8,844 |
| `whir` | `core/whir` | 4,999 | 3,983 |
| `beep` | `core/beep` | 3,066 | 2,561 |
| `membership` | `adapters/membership` | 3,080 | 2,596 |
| `rvm` | `core/rvm`, without its Lean exporters | 20,947 | 16,754 |
| `l1_verifier` | `core/l1-verifier` | 3,641 | 2,004 |
| `sp1_verifier` | `adapters/sp1-verifier` | 2,133 | 2,048 |
| `zisk_verifier` | `adapters/zisk-verifier` | 1,686 | 2,465 |
| `cli` | `core/cli` | 151 | 251 |
| `verifier_examples` | the examples of the three verifiers, counted there | | 416 |
| `chacha` | shared by two crates | | 138 |
| `sdk`, `sdk_examples` | `sdk/starkryoshka-sdk` | 538 | 636 |
| total | | 67,749 | 58,317 |

Lines include tests and comments. Part of the difference is x86-64 and AArch64 intrinsics, which Blood replaces with
`std.simd` and `std.u64.clmul`. `chacha` is the generator of the masks. `gkr_keccak` and `membership` share it, where
Rust uses `rand_chacha`. `rvm` is the recursive machine with its provers, its recursion programs, the late protocol,
the registry and the fixed n19 core. Its child namespaces `rvm.leanvm`, `rvm.leanpcs` and `rvm.gkr_keccak` turn a
client's proof into a proof of that machine, and `rvm.aggregate` combines two or four of them (6,785 lines, 8,474
in Rust). Of the 538 lines of the Rust SDK, 60 are the crate itself and the rest its tests and examples.

`l1_verifier` is the proof that the contract checks, with its prover. `sp1_verifier` and `zisk_verifier` turn a proof of
either zkVM into a first proof of the recursive machine, and `cli` replays pinned or given L1 proofs. `zisk_verifier` also
has the parts of the upstream crates `zisk-verifier` and `proofman-fields` 1.4.0-alpha that the Rust crate imports, and the
tables that its build reads from three binary files (579 lines). `cli` has its statements and proofs in `fixtures.blood`. The
long lines there are the files of the Rust crates in base64. Only `prover/prover-cuda` is left.

## Commands

Run these from this directory, with `~/.blood/bin` on `PATH`.

```sh
blood check && blood lint
blood test --release            # everything, 486 tests in about 18 minutes, with up to 3.5 GB
blood test -k 'NAME'            # without optimization, for a few tests only: all of them did not finish in 28 minutes
interop/check.sh 7 8            # needs cargo: live comparison with Rust, for the given seeds; 23 minutes for one
blood build interop.main --lto thin -o /tmp/interop && /tmp/interop bench [NAME]
/tmp/interop client [NAME]      # client proofs: leanPCS, the Keccak GKR and leanSPHINCS
/tmp/interop cores [NAME]       # WHIR, BEEP and the membership proof
/tmp/interop rvm [NAME]         # the recursive machine; run it in this directory, as it reads the fixtures of the crate
/tmp/interop bridges [NAME]     # the bridges and the aggregates, also in this directory
/tmp/interop verifiers [NAME]   # the L1 verifier and the chains of SP1 and ZisK, also in this directory
blood build cli.main --lto thin -o /tmp/starkryoshka && /tmp/starkryoshka verify all
blood build verifier_examples.zisk.main --lto thin -o /tmp/zisk && /tmp/zisk   # also sp1 and vmless, which needs a directory
blood build sdk_examples.pq_signature_verify.main --lto thin -o /tmp/example && /tmp/example
```

`interop` has the same commands in both languages (`interop/rust` is a standalone crate):

- `vectors` prints 614 deterministic results of all packages. Among them are the program digest, layout and key of every
  bridge, of its leaf programs, of both aggregates and of their shrink programs, compiled in both languages and compared with
  the registered constants.
- `prove SEED` prints Merkle openings, grinding nonces and openings of binary tables. `verify` checks such records
  from standard input, and checks that about 6,300 tampered copies of them are rejected.
- `guest SEED` prints what needs the 2^23 words of the leanVM guest: every cell of four aggregate witnesses, the
  operation counts, both real aggregate proofs, and openings of the whole program at the proofs' points and at
  points from the seed. `verify` takes its records too.
- `client-proofs SEED` prints 30 proofs: single and paired openings of leanPCS, memberships, and a transfer, a chain of
  64 hashes and a leanSPHINCS:160-v1 signature, each direct and indexed, in all three suites. `verify` takes them and
  rejects 5,413 tampered copies. It also prints every cell of 20 recorded verifications, for memberships of seven depths and
  three indexed circuits at both Poseidon2 rates. `digests` shortens such records from standard input.
- `core-proofs PART SEED` prints openings of `whir` (15: single, dual, private, with a pinned frontier, direct, with a
  terminal prefix, and with univariate terms, in both suites) and of `beep` (6: both row widths, with coefficients or
  folded to the end, and the recursive profile), or proofs of `membership` (4, in all three suites) with every cell of
  the recorded verifications. `verify` takes them and rejects 4,397, 1,185 and 1,332 tampered copies.
- `core-proofs rvm SEED` prints 10 proofs of the recursive machine: both kinds of small machines, a recursion step, the
  dedicated counter, four late tables and their bridge, and the production chain of adapter (n22), shrink (n20), core
  shrink (n19) and fixed n19 core. `verify` takes them and rejects 1,652 tampered copies.
- `core-proofs bridges SEED` prints the chains of fresh client proofs: leanVM, leanPCS at rate 1/16 and an indexed Keccak
  circuit at rate 1/4, each as first proof (n25), bridge (n22) and normalized shrink (n20). An aggregate of two and one of
  four of them follow, each with its shrink (n20) and fixed n19 core. `verify` takes the 15 records and rejects 2,304 tampered
  copies. The remaining lines are openings of the recorded tables and keys of five other circuits.
- `core-proofs l1 SEED` prints a chain from a random start: the n20 proof, the fixed n19 core and the n17 proof that the
  contract checks. `verify` takes the 3 records and rejects 391 tampered copies.
- `core-proofs zisk SEED` and `core-proofs sp1 SEED` print the chain of the proof that is checked in for each: the first proof
  (n22 and n26), the bridge (n22), the shrink layers (n20 and n19), the fixed core and the L1 proof. `verify` takes the 6
  records of each and rejects 835 tampered copies. The seed only chooses what the remaining lines open. The chain of SP1 needs
  3.5 GB.
- `bench [NAME]`, `client [NAME]`, `cores [NAME]`, `rvm [NAME]`, `bridges [NAME]` and `verifiers [NAME]` time the same work
  under the same names. A `$` in a name stands for its end.
- `trap KIND` (Blood only) reads a value that the witness recorder tags. It has to exit with 101.

`interop/fixtures` holds Rust's output, so `blood test interop` compares bytes without cargo. `check.sh` repeats it
live, adds `guest`, and lets each side verify what the other one proved. Of the client and core proofs, which are large,
the fixtures have only digests. `check.sh` also runs both command lines (`cli_check.py`) on 277 lists of arguments, 260 of
which have to fail: every route with every other route's proof, changed, cut and extended proofs, and files that cannot be
read. Output, errors and exit codes have to agree. The bridges take four minutes in each language, too long for `blood test`.
There, the tests verify and tamper the proofs that the Rust crates have checked in, and reproduce the fixed core of each
chain.

A client proof has fresh masks, so two of them never agree. `interop/rust` therefore replaces the randomness of the
operating system (`RUSTFLAGS='--cfg getrandom_backend="custom"'`, see `interop/rust/src/entropy.rs`), and Blood provides
the layers `interop.client.Seeded` and `interop.cores.Stream` for `std.sys.Random`. Neither touches the crates or packages themselves.

### Checks that the ported tests do not cover

For the L1 verifier, SP1, ZisK and the command line, 96 changes each removed or weakened one check. The tests now notice
95 of them, the exit code of the command line through `cli_check.py`. The last one is redundant on purpose. It is ZisK's
native verification before the circuit is filled, and the circuit refuses the same leaves. The tests taken over from
Rust missed the following. Rust has no other tests for them that reading found, but the changes were not repeated there.

- the comparison of the L1 verifier's final claim with its relation, without which a proof does not show that the relation holds
- ZisK's checks of the Merkle caps, of the constraint identity and of the last FRI layer, and the range of its output
- the sizes, coins and unwritten results in the tables of ZisK, and single instructions of the SP1 program
- the statement that the command line pins

Each has a test here.

## Speed

Apple M4 Pro, best of three interleaved rounds, one thread. Blood uses `--lto thin`, Rust its release profile
(fat LTO, one codegen unit). Nanoseconds per operation unless noted.

In the tables with twelve threads, some Rust provers have only eight. [Threads](#threads) says which, and compares them at eight.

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
use `prover_isa`. The gain in those rows would be open to a native Rust verifier too. Their Rust baseline was a build
without the witness recorder and the counters. `cargo build --no-default-features` gave that until the client crates
joined the harness: their `prover` features turn the recorder on, so the Rust verifiers in the tables below contain it.
For memberships it takes 5 to 6% with Poseidon2 and 12% with SHAKE.

### Client proofs

The same machine and builds. Every run alternates between the two languages with nothing else started. Blood's pool and
Rust's rayon use one thread or all twelve. Rust's provers for the recursive machine and the L1 verifier are an exception, see
"Threads" below.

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

### WHIR, BEEP and the membership proof

The same machine and builds, one process per row group, alternating between the languages. On twelve threads, a run
waited until nothing else was busy. Both languages get the same inputs and masks, so the bytes and the nonces are the
same. Rows are the best of 1 to 25 runs, and proofs of membership the mean over the masks of two seeds, with the better
of two runs for each. Nearly all repeated runs were within 10% of the best.

- WHIR opens one multilinear claim on a table of 2^n base elements, at rate 1/4, with folds of four variables and
  64, 62 and 41 queries after 16 bits of work (two rounds at 2^16). `DUAL_N22` is the production opening of two tables of
  2^22 elements with Poseidon2. Grinding is part of every proof.
- BEEP uses the production parameters: domains 2^22 and 2^21, 14 and 10 queries, 22 and 21 bits of work. Its table has
  2^17 elements with 32 rows and 2^18 with 64. The projection of the caller's weights is not in the time of the
  verifier.
- Membership is given by the logarithm of the rows. Three leanPCS openings belong to it, the largest of 2^(n+6) words.
  The production size is 2^22 rows with a path of 32, so 2^28 words. It did not fit the memory limit of this shared
  machine and is not measured. The paths here have length 0 (2^18) and 1 (2^19).

| WHIR, BEEP and membership, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| WHIR, Keccak, 2^16: commit | 7.64 | 7.55 | 0.99 | 1.18 | 1.27 | 1.08 |
| WHIR, Keccak, 2^16: prove | 24.3 | 27.1 | 1.12 | 5.50 | 7.91 | 1.44 |
| WHIR, Keccak, 2^18: commit | 31.7 | 31.6 | 0.99 | 3.98 | 4.22 | 1.06 |
| WHIR, Keccak, 2^18: prove | 62.0 | 76.9 | 1.24 | 15.1 | 21.2 | 1.41 |
| WHIR, Keccak, 2^20: commit | 130 | 128 | 0.99 | 15.5 | 15.7 | 1.01 |
| WHIR, Keccak, 2^20: prove | 228 | 291 | 1.28 | 40.8 | 51.8 | 1.27 |
| WHIR, Poseidon2, 2^16: commit | 14.6 | 15.5 | 1.07 | 3.08 | 3.60 | 1.17 |
| WHIR, Poseidon2, 2^16: prove | 83.1 | 92.4 | 1.11 | 13.6 | 17.9 | 1.32 |
| WHIR, Poseidon2, 2^18: commit | 59.3 | 62.3 | 1.05 | 9.12 | 10.3 | 1.13 |
| WHIR, Poseidon2, 2^18: prove | 200 | 228 | 1.14 | 33.4 | 43.8 | 1.31 |
| WHIR, Poseidon2, 2^20: commit | 241 | 253 | 1.05 | 30.1 | 31.8 | 1.06 |
| WHIR, Poseidon2, 2^20: prove | 525 | 609 | 1.16 | 75.9 | 94.1 | 1.24 |
| WHIR, `DUAL_N22`: commit | 1,985 | 2,089 | 1.05 | 235 | 243 | 1.04 |
| WHIR, `DUAL_N22`: prove | 2,140 | 2,664 | 1.25 | 278 | 347 | 1.25 |
| BEEP, 32 rows: commit | 12,076 | 11,814 | 0.98 | 1,491 | 1,447 | 0.97 |
| BEEP, 32 rows: prove | 7,541 | 7,953 | 1.05 | 936 | 959 | 1.02 |
| BEEP, 64 rows: commit | - | - | - | 2,913 | 2,944 | 1.01 |
| BEEP, 64 rows: prove | 8,091 | 8,447 | 1.04 | 1,017 | 1,056 | 1.04 |
| BEEP, recursive profile: commit | 71,609 | 71,093 | 0.99 | 7,755 | 8,199 | 1.06 |
| BEEP, recursive profile: prove | 17,078 | 18,153 | 1.06 | 1,939 | 2,219 | 1.14 |
| Membership, Poseidon2, 1/4, 2^18: preprocess, once | 351 | 883 | 2.52 | 82.9 | 625 | 7.54 |
| Membership, Poseidon2, 1/4, 2^18: prove | 9,198 | 11,073 | 1.20 | 1,450 | 3,461 | 2.39 |
| Membership, Poseidon2, 1/4, 2^19: preprocess, once | - | - | - | 171 | 1,286 | 7.52 |
| Membership, Poseidon2, 1/4, 2^19: prove | - | - | - | 2,887 | 7,132 | 2.47 |
| Membership, Poseidon2, 1/16, 2^18: preprocess, once | 1,185 | 1,724 | 1.45 | 189 | 724 | 3.82 |
| Membership, Poseidon2, 1/16, 2^18: prove | 32,053 | 34,346 | 1.07 | 4,680 | 6,593 | 1.41 |
| Membership, SHAKE, 1/2, 2^18: preprocess, once | 94.5 | 637 | 6.74 | 53.5 | 589 | 11.00 |
| Membership, SHAKE, 1/2, 2^18: prove | 1,616 | 3,355 | 2.08 | 491 | 2,488 | 5.07 |
| Membership, SHAKE, 1/2, 2^19: preprocess, once | - | - | - | 115 | 1,239 | 10.78 |
| Membership, SHAKE, 1/2, 2^19: prove | - | - | - | 1,061 | 5,216 | 4.92 |

| Verifier (serial in both) | Blood, ms | Rust, ms | Rust / Blood | Proof, bytes |
|---|---|---|---|---|
| WHIR, Keccak, 2^16 | 0.510 | 0.583 | 1.14 | 64,040 |
| WHIR, Keccak, 2^18 | 0.516 | 0.566 | 1.10 | 89,480 |
| WHIR, Keccak, 2^20 | 0.834 | 0.917 | 1.10 | 105,832 |
| WHIR, Poseidon2, 2^16 | 0.668 | 0.777 | 1.16 | 75,144 |
| WHIR, Poseidon2, 2^18 | 0.942 | 1.10 | 1.17 | 109,448 |
| WHIR, Poseidon2, 2^20 | 1.12 | 1.30 | 1.16 | 129,800 |
| WHIR, `DUAL_N22` | 2.54 | 2.72 | 1.07 | 300,584 |
| BEEP, 32 rows | 0.159 | 0.165 | 1.04 | 29,392 |
| BEEP, 64 rows | 0.162 | 0.187 | 1.15 | 32,544 |
| Membership, Poseidon2, 1/4, 2^18 | 13.02 | 15.94 | 1.22 | 766,248 |
| Membership, Poseidon2, 1/4, 2^19 | 13.67 | 16.94 | 1.24 | 792,552 |
| Membership, Poseidon2, 1/16, 2^18 | 10.80 | 13.12 | 1.21 | 614,368 |
| Membership, SHAKE, 1/2, 2^18 | 3.86 | 7.41 | 1.92 | 1,330,400 |
| Membership, SHAKE, 1/2, 2^19 | 4.21 | 7.88 | 1.87 | 1,389,440 |

| Peak memory, MB | 1 thread: Blood | Rust | 12 threads: Blood | Rust |
|---|---|---|---|---|
| WHIR, Keccak, 2^16 | 10 | 21 | 18 | 21 |
| WHIR, Keccak, 2^18 | 41 | 84 | 40 | 87 |
| WHIR, Keccak, 2^20 | 135 | 260 | 143 | 259 |
| WHIR, Poseidon2, 2^16 | 11 | 11 | 17 | 18 |
| WHIR, Poseidon2, 2^18 | 34 | 70 | 35 | 77 |
| WHIR, Poseidon2, 2^20 | 118 | 238 | 120 | 239 |
| WHIR, `DUAL_N22` | 333 | 429 | 342 | 441 |
| BEEP, 32 rows | 472 | 813 | 524 | 855 |
| BEEP, 64 rows | - | - | 535 | 889 |
| BEEP, recursive profile | 473 | 478 | 558 | 553 |
| Membership, Poseidon2, 1/4, 2^18 | 864 | 872 | 893 | 876 |
| Membership, Poseidon2, 1/4, 2^19 | - | - | 1,771 | 1,730 |
| Membership, Poseidon2, 1/16, 2^18 | 1,323 | 1,334 | 1,356 | 1,326 |
| Membership, SHAKE, 1/2, 2^18 | 876 | 792 | 904 | 793 |
| Membership, SHAKE, 1/2, 2^19 | - | - | 1,552 | 1,484 |

What to read from them:

- The membership prover. Apart from leanPCS, Rust runs it on one thread. Here the columns, the cosets, the chunks of the
  quotient and the layouts run in parallel. So the gain on twelve threads is mostly parallelism that Rust could have
  too. One thread compares the same work. There the Poseidon2 suites spend most of their time on hashing, where both
  languages are equal, and the SHAKE suite shows the rest.
- The membership verifier uses `prover_isa`, as in the sections above. Against a Rust build without the recorder (15.1,
  12.5 and 6.6 ms at 2^18), the ratios are 1.16, 1.16 and 1.70.
- BEEP is level. Its time goes into leaves, which are evaluations of every row at four million points, and into hashing.
  On one thread and with 32 rows, Blood's commitment takes 2% longer.
- WHIR's commitments are level too, and its openings take 10 to 30% less time. They need about half of Rust's memory from
  2^18 on, and three quarters for the dual one.

### The recursive machine

The same machine, builds and method as above. Proofs of this machine have no masks, so both languages always write the same
bytes and search the same nonces. Grinding is part of every proof.

- The production chain: the adapter (n22, two trees) proves a test program, the shrink machine (n20, two trees) verifies
  that proof, and the core shrink machine (n19, one tree) verifies the next one. Both recursion steps start from the proofs
  in `core/rvm/fixtures`. Their `witness` is the compiled and filled circuit.
- The fixed n19 core is the one-tree machine of 2^13 rows that L1 checks. `witness` lowers the n20 proof to its table,
  `prefix` is the lookup argument and the zerocheck, and `prove` is everything: the BEEP commitment, the prefix and the
  recursive BEEP opening. `verify` is the native check of the public part, 5,008 of the bytes, as L1 does it. It does not
  check the private tape.
- The two rows of test size show the fixed costs of small proofs. Their schedules are not secure.

| Recursive machine, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| two tables, 2^14 (test size): prove | 764 | 831 | 1.09 | 93.9 | 116 | 1.23 |
| adapter, n22, two trees: witness | 4.72 | 0.39 | 0.08 | 1.14 | 0.40 | 0.35 |
| adapter, n22, two trees: prove | 13,550 | 15,636 | 1.15 | 1,667 | 2,234 | 1.34 |
| shrink, n20, two trees: witness | 8.52 | 13.3 | 1.56 | 5.75 | 8.45 | 1.47 |
| shrink, n20, two trees: prove | 45,646 | 50,919 | 1.12 | 5,845 | 7,335 | 1.25 |
| core shrink, n19, one tree: witness | 4.43 | 6.99 | 1.58 | 2.88 | 5.06 | 1.76 |
| core shrink, n19, one tree: prove | 17,613 | 19,319 | 1.10 | 2,091 | 2,720 | 1.30 |
| fixed n19 core with BEEP: witness | 5.87 | 6.84 | 1.17 | 5.88 | 7.79 | 1.32 |
| fixed n19 core with BEEP: prefix | 423 | 1,031 | 2.44 | 54.7 | 129 | 2.35 |
| fixed n19 core with BEEP: prove | 84,468 | 85,831 | 1.02 | 10,198 | 10,866 | 1.07 |
| four late tables, 2^14 (test size): prove | 1,107 | 1,196 | 1.08 | 132 | 174 | 1.32 |

| Verifier | Blood, ms | Rust, ms | Rust / Blood | Proof, bytes |
|---|---|---|---|---|
| two tables, 2^14 (test size) | 0.189 | 0.208 | 1.10 | 16,808 |
| adapter, n22, two trees | 1.75 | 1.97 | 1.13 | 202,536 |
| shrink, n20, two trees | 1.18 | 1.32 | 1.13 | 124,424 |
| core shrink, n19, one tree | 0.780 | 0.945 | 1.21 | 86,784 |
| fixed n19 core with BEEP | 0.068 | 0.096 | 1.41 | 60,592 |
| four late tables, 2^14 (test size) | 0.435 | 0.522 | 1.20 | 45,076 |

| Peak memory, MB | 1 thread: Blood | Rust | 12 threads: Blood | Rust |
|---|---|---|---|---|
| two tables, 2^14 (test size) | 17 | 25 | 20 | 29 |
| adapter, n22, two trees | 726 | 735 | 762 | 757 |
| shrink, n20, two trees | 618 | 610 | 853 | 751 |
| core shrink, n19, one tree | 164 | 179 | 241 | 254 |
| fixed n19 core with BEEP | 532 | 514 | 731 | 873 |
| four late tables, 2^14 (test size) | 26 | 33 | 30 | 34 |

What to read from them:

- Time follows the codewords, which Poseidon2 hashes: two of 2^26 elements for n22, two of 2^28 for n20 and one of
  2^27 for n19. Both languages are close there, so on one thread Blood takes only 9 to 13% less time. On twelve
  threads it takes 20 to 25% less.
- The `prefix` of the fixed core takes less than half of Rust's time. The evaluation there skips blocks whose
  selectors are zero and reads the powers of `alpha` from a table, where Rust computes them again for each row. Rust
  could do the same. It is half a percent of the whole proof.
- The whole fixed core is level, as it is almost only BEEP: 2% less time on one thread and 6% on twelve. On twelve
  threads this row varies most. Six runs took 10.2 to 11.8 s with Blood and 10.9 to 13.3 s with Rust.
- Blood is behind in two places. The adapter's `witness` takes up to 5 ms, since Blood fills a table of 32 MB by rows
  and transposes it. Rust writes the few rows in use straight into columns and gets the zeros from the system. And the
  n20 proof needs 14% more memory on twelve threads.
- All verifiers are serial. Blood's take 9 to 29% less time.

### Bridges and aggregates

The same machine, builds and method. The n25 provers ran once on one thread and twice on twelve. Everything starts from the
proofs in `core/l1-verifier/fixtures`.

- A client's proof becomes one of the recursive machine in two steps. The first proof (n25, four late tables) states that the
  recorded verification of the client's proof holds. `record` runs that verifier and keeps its graph, and `tables` turns the graph
  into columns. The bridge (n22) verifies the first proof.
- leanVM's client is an aggregate proof with its guest opening, that of leanPCS a membership of 2^18 rows, and that of the
  Keccak GKR a path of depth 32.
- An aggregate (n22) verifies two or four normalized proofs (n20). `witness` is the compiled and filled circuit.
- `prove` at n25 does not include the commitment to the fixed columns, which is made once for each program.

| Bridges and aggregates, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| leanVM: record the verification | 93.0 | 107 | 1.15 | 95.6 | 109 | 1.14 |
| leanVM: fill the n25 tables | 83.8 | 80.1 | 0.96 | 76.3 | 76.8 | 1.01 |
| leanVM: prove n25 | 139,438 | 171,209 | 1.23 | 17,759 | 24,333 | 1.37 |
| leanVM: bridge witness, n22 | 28.1 | 38.2 | 1.36 | 17.4 | 22.8 | 1.31 |
| leanPCS, rate 1/16: record the verification | 83.2 | 99.5 | 1.20 | 85.1 | 102 | 1.19 |
| leanPCS, rate 1/16: fill the n25 tables | 79.2 | 78.4 | 0.99 | 72.5 | 73.7 | 1.02 |
| leanPCS, rate 1/16: prove n25 | 140,055 | 165,004 | 1.18 | 18,418 | 24,089 | 1.31 |
| leanPCS, rate 1/16: bridge witness, n22 | 28.1 | 37.8 | 1.35 | 19.5 | 23.9 | 1.22 |
| Keccak GKR, depth 32: record the verification | 96.5 | 109 | 1.13 | 98.5 | 111 | 1.13 |
| Keccak GKR, depth 32: fill the n25 tables | 45.6 | 40.2 | 0.88 | 37.0 | 34.6 | 0.94 |
| Keccak GKR, depth 32: prove n25 | 136,165 | 158,056 | 1.16 | 17,947 | 22,975 | 1.28 |
| Keccak GKR, depth 32: bridge witness, n22 | 28.0 | 37.7 | 1.35 | 18.2 | 22.6 | 1.24 |
| leanVM: prove the bridge, n22 | 15,205 | 17,677 | 1.16 | 1,877 | 2,535 | 1.35 |
| aggregate of 2, n22: witness | 11.7 | 14.0 | 1.20 | 6.28 | 9.64 | 1.54 |
| aggregate of 2, n22: prove | 26,900 | 30,308 | 1.13 | 3,351 | 4,453 | 1.33 |
| aggregate of 4, n22: witness | 19.5 | 27.6 | 1.41 | 10.2 | 18.8 | 1.84 |
| aggregate of 4, n22: prove | 45,780 | 50,968 | 1.11 | 5,684 | 7,546 | 1.33 |

| Verifier | Blood, ms | Rust, ms | Rust / Blood | Proof, bytes |
|---|---|---|---|---|
| leanVM: first proof, n25 | 5.07 | 5.65 | 1.11 | 621,812 |
| leanVM: bridge, n22 | 1.66 | 1.82 | 1.09 | 202,152 |
| leanPCS, rate 1/16: first proof, n25 | 5.24 | 5.53 | 1.06 | 619,412 |
| leanPCS, rate 1/16: bridge, n22 | 1.74 | 1.80 | 1.03 | 201,288 |
| Keccak GKR, depth 32: first proof, n25 | 5.14 | 5.57 | 1.08 | 618,836 |
| Keccak GKR, depth 32: bridge, n22 | 1.75 | 1.92 | 1.10 | 203,304 |
| aggregate of 2, n22 | 1.76 | 1.98 | 1.13 | 203,784 |
| aggregate of 4, n22 | 1.76 | 2.09 | 1.18 | 203,976 |

| Peak memory, MB | 1 thread: Blood | Rust | 12 threads: Blood | Rust |
|---|---|---|---|---|
| leanVM: prove n25 | 2,106 | 2,045 | 2,253 | 2,242 |
| leanPCS, rate 1/16: prove n25 | 2,163 | 1,976 | 2,261 | 2,243 |
| Keccak GKR, depth 32: prove n25 | 2,033 | 1,869 | 2,257 | 2,233 |
| leanVM: prove the bridge, n22 | 793 | 806 | 831 | 830 |
| aggregate of 2, n22: prove | 727 | 735 | 764 | 761 |
| aggregate of 4, n22: prove | 730 | 736 | 764 | 763 |

What to read from them:

- The first proof is nearly all of the cost of a bridge: 18 s on twelve threads, against 2 s for the bridge proper. On one thread
  Blood takes 14 to 19% less time for it, and 22 to 27% less on twelve.
- The n25 rows on twelve threads vary. A second round right after other work took 7 to 28% longer, with ratios from 1.20 to 1.27. The
  table has the better run of each language.
- An aggregate has the size of a bridge but takes 1.8 times as long with two children and 3 times with four. Its schedule asks for
  24, 22, 22 and 22 bits of work instead of 18 each. The search for these nonces, which are the same in both languages, makes up the
  difference, and it depends on the proof.
- The witness of an aggregate takes 16 to 29% less time on one thread and 35 to 46% less on twelve.
- Blood is behind when it fills the tables of the Keccak GKR: 46 instead of 40 ms on one thread and 37 instead of 35 ms on twelve. On
  one thread the n25 provers need 3 to 9% more memory.

### The L1 verifier, SP1 and ZisK

The same machine, builds and method. Each layer starts from the proof that the Rust crate has checked in, and both languages
reproduce these files. On one thread, both languages ran a row at the same time, each on a core of its own, once. Only the n26
provers ran one after the other, for their memory. On twelve threads, there were two rounds, and the better run counts.

- The L1 proof (n17, BEEP) covers the checks that the contract does not repeat: the whole private part of a fixed n19 core.
- The first proof of ZisK (n22) states that its final leaf of 370 KB is valid, and that of SP1 (n26) the same for a shrink proof of
  919 KB. `register` commits to the fixed columns, once for each program. Both first proofs then have a bridge (n22) and a
  shrink (n20).
- Rust's SP1 adapter decompresses its program of 13 MB in every call. So the rows for the native verification, the tables and
  the registration include loading it in Blood too.

| L1 verifier, ZisK and SP1, ms | 1 thread: Blood | Rust | Rust / Blood | 12 threads: Blood | Rust | Rust / Blood |
|---|---|---|---|---|---|---|
| L1 proof, n17: check the core and fill the table | 2.54 | 6.16 | 2.43 | 2.55 | 6.15 | 2.41 |
| L1 proof, n17: prove | 20,697 | 20,763 | 1.00 | 2,785 | 2,986 | 1.07 |
| ZisK: verify the leaf natively | 6.36 | 6.49 | 1.02 | 6.32 | 6.42 | 1.02 |
| ZisK: fill the n22 tables | 40.4 | 91.6 | 2.27 | 40.1 | 91.4 | 2.28 |
| ZisK: register the program | 1,041 | 1,134 | 1.09 | 160 | 231 | 1.45 |
| ZisK: prove n22 | 8,240 | 9,647 | 1.17 | 1,072 | 1,389 | 1.30 |
| ZisK: bridge witness, n22 | 30.4 | 42.1 | 1.39 | 18.6 | 27.0 | 1.45 |
| ZisK: prove the bridge, n22 | 16,015 | 18,670 | 1.17 | 2,163 | 2,728 | 1.26 |
| ZisK: shrink witness, n20 | 9.14 | 14.5 | 1.59 | 5.21 | 8.75 | 1.68 |
| ZisK: prove the shrink, n20 | 54,439 | 59,360 | 1.09 | 6,631 | 8,252 | 1.24 |
| SP1: verify the shrink proof natively | 117 | 169 | 1.45 | 116 | 168 | 1.44 |
| SP1: fill the n26 tables | 1,078 | 1,103 | 1.02 | 922 | 970 | 1.05 |
| SP1: register the program | 16,891 | 17,569 | 1.04 | 2,605 | 2,944 | 1.13 |
| SP1: prove n26 | 170,015 | 196,985 | 1.16 | 24,625 | 32,696 | 1.33 |
| SP1: bridge witness, n22 | 37.7 | 53.5 | 1.42 | 23.5 | 31.4 | 1.34 |
| SP1: prove the bridge, n22 | 16,140 | 19,011 | 1.18 | 2,235 | 2,932 | 1.31 |
| SP1: shrink witness, n20 | 9.38 | 14.5 | 1.55 | 5.32 | 8.78 | 1.65 |
| SP1: prove the shrink, n20 | 51,273 | 55,686 | 1.09 | 5,987 | 7,328 | 1.22 |

| Verifier | Blood, ms | Rust, ms | Rust / Blood | Proof, bytes |
|---|---|---|---|---|
| L1 proof, n17 | 0.295 | 0.344 | 1.17 | 39,040 |
| ZisK: first proof, n22 | 5.30 | 5.91 | 1.12 | 615,316 |
| ZisK: bridge, n22 | 1.96 | 2.09 | 1.07 | 203,208 |
| ZisK: shrink, n20 | 1.21 | 1.43 | 1.18 | 124,040 |
| SP1: first proof, n26 | 6.99 | 7.68 | 1.10 | 811,828 |
| SP1: bridge, n22 | 1.90 | 2.07 | 1.09 | 202,920 |
| SP1: shrink, n20 | 1.09 | 1.33 | 1.22 | 123,944 |

| Peak memory, MB | 1 thread: Blood | Rust | 12 threads: Blood | Rust |
|---|---|---|---|---|
| L1 proof, n17: check the core and fill the table | 10 | 5 | 10 | 5 |
| L1 proof, n17: prove | 477 | 548 | 527 | 569 |
| ZisK: verify the leaf natively | 8 | 5 | 8 | 5 |
| ZisK: fill the n22 tables | 156 | 727 | 156 | 726 |
| ZisK: register the program | 230 | 254 | 235 | 284 |
| ZisK: prove n22 | 353 | 329 | 392 | 358 |
| ZisK: bridge witness, n22 | 85 | 50 | 89 | 51 |
| ZisK: prove the bridge, n22 | 611 | 609 | 833 | 760 |
| ZisK: shrink witness, n20 | 33 | 22 | 35 | 22 |
| ZisK: prove the shrink, n20 | 515 | 516 | 856 | 707 |
| SP1: verify the shrink proof natively | 37 | 101 | 37 | 101 |
| SP1: fill the n26 tables | 1,510 | 1,521 | 1,682 | 1,693 |
| SP1: register the program | 1,449 | 1,266 | 1,450 | 1,258 |
| SP1: prove n26 | 2,955 | 3,883 | 3,553 | 3,717 |
| SP1: bridge witness, n22 | 90 | 54 | 93 | 55 |
| SP1: prove the bridge, n22 | 594 | 609 | 870 | 761 |
| SP1: shrink witness, n20 | 33 | 23 | 37 | 24 |
| SP1: prove the shrink, n20 | 541 | 572 | 806 | 715 |

The command line is level. These are whole processes, 150 of each language in turn, and most of their time is the start of a process,
as `--help` shows. The verifier is serial, so the number of threads only adds noise.

| Command line, best run, ms | 1 thread: Blood | Rust | 12 threads: Blood | Rust | Peak memory, MB: Blood | Rust |
|---|---|---|---|---|---|---|
| `--help` | 3.00 | 3.08 | 2.60 | 2.77 | 1.7 | 1.6 |
| `verify production` | 3.03 | 2.97 | 3.19 | 3.18 | 2.6 | 1.9 |
| `verify sp1 FILE` | 3.10 | 2.95 | 3.09 | 3.17 | 2.6 | 2.1 |
| `verify all`, seven proofs | 5.55 | 5.56 | 5.65 | 5.89 | 3.2 | 2.2 |

The program has 1.14 MB in Blood and 0.96 MB in Rust.

Blood builds the command line in 4.6 s, and the whole harness with every package in 17.5 s. Rust takes 8.9 s for its command line
when the dependencies are already built, and 4 to 5 minutes for the harness with `-j 4`.

What to read from them:

- The provers of SP1 and ZisK are those of the recursive machine, and so are the gains: 8 to 15% less time on one thread.
- The L1 prover is level on one thread. It is BEEP over a table of 2^17 elements, as in the fixed core.
- Blood checks a core and fills the table of the L1 proof in 2.5 instead of 6.2 ms, and fills the tables of ZisK in 40 instead of 92
  ms, with 156 instead of 727 MB. The native check of SP1 takes 31% less time.
- The native check of ZisK is level. It was 20% slower than Rust's until the sum in each partial round of the
  permutation took one reduction instead of sixteen.
- Blood needs more memory in several places. On twelve threads, these are the n20 shrink (13 to 21%) and the bridge (10 to 14%). On
  any number, they are the registration of SP1 (15%), the n22 proof of ZisK (7 to 9%) and the witnesses of bridges and shrinks, which
  are small but take 1.4 to 1.7 times as much (33 to 93 MB).

### Threads

Rust's `prover_pool` has at most eight threads, whatever its variables say. The provers of the recursive machine, its late
protocol and the L1 verifier use it, and so do the trees and openings of the guest. In the rows for these, "12 threads" therefore
compares twelve threads of Blood with eight of Rust. This holds for the tables of earlier sections as well. leanPCS, the Keccak
GKR, WHIR, BEEP and the membership proof, when they run on their own, use all twelve in both languages.

With eight threads for each, the better of two rounds. Other programs used some of the cores in the second one:

| 8 threads, ms | Blood | Rust | Rust / Blood |
|---|---|---|---|
| leanVM: prove n25 | 22,108 | 25,922 | 1.17 |
| recursive machine: prove n22 | 2,065 | 2,329 | 1.13 |
| recursive machine: prove n20 | 6,645 | 7,746 | 1.17 |
| fixed n19 core: prove | 13,452 | 13,272 | 0.99 |
| L1 proof, n17: prove | 3,038 | 3,096 | 1.02 |
| ZisK: register the program | 174 | 233 | 1.33 |
| ZisK: prove n22 | 1,174 | 1,376 | 1.17 |
| ZisK: prove the bridge, n22 | 2,226 | 2,927 | 1.31 |
| ZisK: prove the shrink, n20 | 6,618 | 7,367 | 1.11 |
| SP1: register the program | 2,669 | 2,803 | 1.05 |
| SP1: prove n26 | 24,771 | 30,446 | 1.23 |
| SP1: prove the bridge, n22 | 2,353 | 2,802 | 1.19 |
| SP1: prove the shrink, n20 | 6,730 | 7,439 | 1.11 |

So part of the gain in the 12-thread columns is the larger pool, although the other four cores of this machine are efficiency cores.
The fixed core and the L1 proof, which are BEEP, are level at equal threads. For the proofs of the recursive machine, Blood still takes
10 to 24% less time.

## What is not ported

- The test of membership with a table of 2^28 words, which Rust ignores by default too, and the example of `beep`, whose
  work `interop cores` times.
- Traits with one implementer: `AppPiop`, `Scalar`, `Channel` and `Gates` of `membership`. The const generic
  parameters of `beep` are one runtime number of row bits, which the verifier checks.
- `Arc<dyn Resident>` in `whir` and the trees of an encoder in `beep`. Both are handles here, and the owner calls
  `release`. A caller that imports a tree frees it.
- `Proof.decode` of `whir`. A proof is its bytes, and the verifier reads them in place.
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
- In `rvm`: the log of builder events for the Lean export and the three ignored tools that write fixtures or print sizes.
  The separate field arithmetic of the prover, whose shortcuts for base factors are part of `Native`. The generic scalar of
  the fixed machine, which only the symbolic GPU prover needs. The thread that unmaps a large registration in the background.
- In `rvm.aggregate`: `tests/lean_air.rs`, `tests/lean_certificate.rs` and `tests/lean_export.rs` (2,707 lines), with the test
  `lean_export_in_sync`. They write the Lean 4 files of `formal/rvm` from the relations and programs of the Rust crate, and
  compare those files with the checked-in ones. They take no part in proving or verifying. The Lean proofs are thus tied to Rust's
  programs. They hold for Blood's as far as `vectors` shows that both are the same.
- Two tools among the tests of `rvm.leanpcs` that Rust ignores by default: `real_membership_client`, which writes a new client
  proof, and `full_membership_n25`, which needs the membership table of 2^28 words.
- The embedded `verifier.z` of the SP1 adapter. Blood cannot embed a file, and a constant of 13 MB is no option. So
  `sp1_verifier.Bytecode.load` takes the compressed file from the caller and accepts only the one with the pinned SHA-256.
  Its result is passed to every function, where Rust decompresses the program in each call.
- The relation of the L1 verifier over other scalars than `Ef` (`evaluate_with`), which only the GPU prover needs.
- What `zisk-verifier` and `proofman-fields` have besides the one proof that the adapter admits, the uncompressed Poseidon2 leaf
  of `vadcop_final`: the hash families BLAKE3 and Poseidon1, Poseidon2 of other widths than 8 and 16, the quintic extension, the
  compressed stage, aggregates, STIR, multiproofs, the trailers with seeds, and the digests of pilfflonk. The adapter refuses
  all of these forms, and so does Blood.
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
- `try` wraps one kind of failure. A call with three needs a handler that names them. With two, state the type of the
  result (`let x: Option<T> = try ..`) or catch one inside. `try x.f() is .Err(e)` parses as `try (.. is ..)`.
- A type parameter can name a trait only once, and two implementations of one generic trait for the same type give
  `ambiguous_impl`. So a type that serves two suites needs a wrapper for each, such as `whir.Binary<H>`.
- A parallel worker cannot copy a generic `T: std.Copy` element out of a borrowed slice (`view_escapes`). A trait
  method with concrete implementations can, as `Scalar.load(mut out, part)` in `whir`.
- A constant can borrow ASCII `[u8]` literals only. Constants from functions with loops work.
- `from { .. }` belongs on the trait's method and is a syntax error on the implementation. A fallible call cannot
  return a borrow of a `move` parameter.
- A struct that keeps reassigning a borrowed slice passes `check` and fails in lowering with `LenderKilled`. Keep the
  slice and an offset, as `whir.Reader` does.
- A linear value cannot be overwritten or moved out of a borrowed struct. Use `std.mem.replace`, or functions that take
  and return the whole value. A `?` between `std.sync.Mutex.new` and `into_inner` is refused, since a mutex is linear:
  bind the result with `try`, take the mutex apart, then write `?`.
- A `_` cannot drop a generic payload of a `linear enum`. Use a plain `enum` and list it under `"affine"`.
- A layer of a `shareable service` cannot hold a view, not even of an atomic. Use `std.sync.Shared`, and release it.
- Passing `move x` to a parameter that only reads is refused. To free a table early, give it to a helper with a `move`
  parameter, as `membership.copy_words` does.
- There are no mutable bindings in patterns, no `&&=`, and no `std.slice.binary_search`.
  `Vec.binary_search` raises `std.NotFound`. `assert` takes no message.
- `@derive(Show)` fails on structs with slices, and `@derive(Clone)` is refused, as types that are not linear have it.
- `f(mut xs[..], g(xs))` is refused (`live_view`). Bind the second argument first.
- A trait with type parameters and default methods can carry a whole relation: `rvm.Arith<V, L>` runs the same constraints
  on field elements and on cells of a circuit. A list type `L` of a trait needs `std.Storable` to be passed as `mut`.
- A parent namespace reaches a child as `recursion.shrink`. The child has to write `rvm.X` for the parent. It may read a
  private field of a struct of its parent but not write it (`sealed_field_write`), so give the struct a method for that.
- All files of a namespace, tests too, share one set of names (`duplicate_definition`). `test` and `region` are keywords, and
  a local variable hides a function of its name.
- A provider whose methods have effects has to be a service, such as `rvm.late.Prover`, since trait methods have no `needs`.
  If it is not shareable, a closure that calls it can only go to an `@inline` function.
- A closure cannot fail with a named failure. Let it return `Result<T, E>`.
- A generic struct with a slice beside `mut a: A` fails in lowering with `LenderKilled` when `A` owns memory. Copy the slice
  into an array.
- A returned struct cannot hold `[]` literals as slices (`view_escapes`). Build it where it is used. A function that returns
  `A: Copy` in a struct with slices has to name it in `from { air, .. }`.
- `?` does not turn a failure into `.None`: write `(try f()).ok()?`. An untyped `[]` passed as a slice needs a type,
  `let none: [u8] = []`, and `b""[..]` has none either.
- A `for` element is a borrow, and `[part]` moves a parameter: both need `.clone()` to be kept. Only types with
  `@derive(Copy)` copy, and an enum can derive it only if all its payloads do.
- A pattern names every payload, `.Outer(_, _, _)`. A tuple field of a call result cannot move: take the tuple apart first.
- `std.bytes.store_u64_be` wants a `buf<u8>`. For a `Vec<u8>` use `push_u64_be`. Reading is `std.bytes.load_u64_be(b, at)`.
- State in a `std.sync.Mutex` cannot hold slices, and nothing borrowed leaves `with`. A test device moves its rows out,
  works without the lock, and moves them back (`rvm/accelerator_tests.blood`).

- A layer cannot be generic. `rvm.leanvm.Execution` is therefore one type with an `enum App` for its programs, and not generic over
  them.
- In a child namespace, a bare name of a package wins: in `rvm.leanvm`, `leanpcs.X` is the package. In the parent `rvm` the same
  words mean the child. `rvm.leanpcs.X` always works. A function may have the name of its namespace, but a test
  and a function of a namespace cannot share a name.
- A service that is not shareable cannot be used in a parallel closure. A free function that contains the whole `provide` can be
  called there.
- Closures that capture cannot be stored in a `let`. `std.sys.Host` can be provided only in the body of `main` or of a test. A `mut`
  method needs a named receiver, not the result of a call.
- `try f()` takes a call without `?` and gives a `Result`. A `catch` after a `match` does not see calls in its arms. A callback that
  may fail is simplest as `() -> Result<T, E>`, called with `{ try f() }`.
- `[a, b]` without a type is a fixed array. Write `let x: Vec<u64> = [a, b]`. Nested literals in a `for` need a typed first element.
  Names inside an array literal move, so a `str` in it twice needs `.clone()`.
- `let (x, y) = (e.w, b.zero)` moves out of `e`. With a type such as `: (view T, U)` it borrows. A `view T` becomes owned with
  `.to_owned()`, not with `.clone()`.
- `.NAME` works for the variants of an enum but not for constants of a struct. `fail .X` needs exactly one error type in the row.
- A `str` has no `.bytes()`. Use `std.bytes.of_str(s)`. A hole in a string takes one expression. `Vec.pop` raises and `try_pop` gives
  an `Option`. There is no `std.drop`: give a value its own function to end its life early.
- The package `cli` shares its namespace with `std.cli`, so a function `cli.run` is a `duplicate_definition`. Arguments come from
  `std.os.args()` or `std.sys.Env.arg(i)`. There is no `std.sys.Args`.
- A `str` constant is no pattern. A guard works: `x if x == ROUTE => ..`. A struct literal in the condition of an `if` needs
  parentheses. The count of a shift of an `i64` is an `i64`. `std.i64.rem_floor` and `div_floor` are Euclidean for positive divisors.
- `Map.get` raises `std.NotFound`. `Option<T>` does not turn into `Option<view T>`: write `if x is .Some(c) { f(.Some(c)) }`.
- `@derive(Show)` prints the bare name of a variant. Where Rust's `Display` or `Debug` reaches a user, write the implementation.
- A struct that borrows from two arguments cannot be moved out of another struct that owns something else (`LenderKilled`).
  Return a tuple, as `sp1_verifier.Execution.prepare_proof` does.
- A parallel closure can capture an `enum` whose variants hold a `view T`, but no closure.
- Tests of a program can `provide` `std.sys.MemFs` for its files and `std.sys.Stdio.Capture` for its output.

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
- `blood test` runs what it can reach and skips the rest, so a green run does not mean that `blood check` passes.
- `blood map --sig 'std.Vec.*'` lists signatures of the standard library.
- A path that only a device takes needs a test device, even when no device exists. The one of `rvm` found a condition that
  the port had lost, which spoilt device proofs of four tables with few rows.
- **The order of evaluation in a verifier is part of every program that is recorded from it.** The recorder numbers expressions as
  they appear, so two equal sums in another order give another program digest and another key. The port had this wrong in two
  places of `gkr_keccak`. The golden client of `rvm` showed only the first, since the other one depends on the depth and
  vanishes at 32. `client-proofs` therefore compares the whole recording for every shape of circuit.
- `blood test TARGET` picks every test that reaches the target. Exact names of tests pick only those.
- Tests read fixtures such as `../core/l1-verifier/fixtures`. To try changes on a copy of this directory, link `core`, `adapters`,
  `contracts` and `formal` beside it and run the unchanged copy first. Without them every test that reads a fixture fails, which
  looks as if each change had been caught.
- A mistake that prover and verifier share passes every roundtrip. The transcript of the SHAKE chain took its
  challenges from the wrong bytes, and only a vector from upstream showed it.
- `blood-lint.json` allows `large_copy_struct`. Vector bundles such as `WidePair` have to be `Copy` to stay in registers.
- Byte changes alone do not show that a verifier needs each of its checks. A changed proof moves all later coins, so most checks
  fail together, and one can be missing unnoticed. Call the function that holds the check with one changed value, or run a small
  program of your own, as the tests of `l1_verifier`, `sp1_verifier` and `zisk_verifier` do.
- Set the number of threads of both languages in a benchmark. Rust's prover pool never has more than eight, and a wrapper
  script may set `RAYON_NUM_THREADS`. Compare the processor time of a run with its duration to see what it really used.

For `prover_cuda`, the last crate:

- It records the relations with a symbolic scalar once for each mask of selectors: `rvm.Air`, the fixed machine and the L1
  verifier. The first works through `rvm.Arith`. `rvm.fixed` and `l1_verifier.evaluate` take `Ef` only and have to become
  generic over `rvm.Arith`, without changing the order of their operations.
- The devices plug in through the services `rvm.Accelerator`, `whir.Accelerator`, `beep.Encoder`, `leanvm_verifier.Accelerator`,
  `leanvm_verifier.NonceFinder` and `transcript.Grinder`. `rvm.start_rows` and `rvm.fold_session` are public for the sessions.
- `interop verifiers` has the chains that its wrap server proves, with expected bytes for every layer.
