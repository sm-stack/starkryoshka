# Starkryoshka in Blood

An experimental port of the Rust crates to Blood `0.0.30`. It lives on `exp/harry/blood-full-rewrite` only. The
Rust crates are unchanged, and every package here has to produce the same bytes.

| Package | Rust crate | Rust lines | Blood lines |
|---|---|---|---|
| `prover_isa` | `prover/prover-isa` | 1,028 | 1,188 |
| `statement` | `adapters/statement` | 44 | 50 |
| `field` | `core/field` | 1,863 | 1,388 |
| `transcript` | `core/transcript` | 2,778 | 2,401 |
| `merkle` | `core/merkle` | 1,557 | 1,289 |
| `leanvm_verifier` | `adapters/leanvm-verifier` | 9,150 | 8,065 |
| total | | 16,420 | 14,381 |

Lines include tests and comments. Part of the difference is x86-64 and AArch64 intrinsics, which Blood replaces
with `std.simd` and `std.u64.clmul`.

## Commands

Run these from this directory, with `~/.blood/bin` on `PATH`.

```sh
blood check && blood lint
blood test --release            # everything
blood test --skip-tag slow      # without optimization, except a proof about 2^23 words that then takes minutes
interop/check.sh 7 8            # needs cargo: live comparison with Rust, for the given seeds
blood build interop.main --lto thin -o /tmp/interop && /tmp/interop bench [NAME]
```

`interop` has the same commands in both languages (`interop/rust` is a standalone crate):

- `vectors` prints 349 deterministic results of all six packages.
- `prove SEED` prints Merkle openings, grinding nonces and openings of binary tables. `verify` checks such records
  from standard input, and checks that about 6,300 tampered copies of them are rejected.
- `guest SEED` prints what needs the 2^23 words of the leanVM guest: every cell of four aggregate witnesses, the
  operation counts, both real aggregate proofs, and openings of the whole program at the proofs' points and at
  points from the seed. `verify` takes its records too.
- `bench [NAME]` times the same work under the same names.
- `trap KIND` (Blood only) reads a value that the witness recorder tags. It has to exit with 101.

`interop/fixtures` holds Rust's output, so `blood test interop` compares bytes without cargo. `check.sh` repeats it
live, adds `guest`, and lets each side verify what the other one proved.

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

## What is not ported

- The Rust counters `permutations()`, `parents()` and `leaves()`, and the global counters and recorder of
  `leanvm-verifier`. Blood has no mutable globals or thread-locals. The service `leanvm_verifier.Trace` replaces the
  latter: its layers `Trace.Count` and `Trace.Record` see every operation, and the default `Trace.Off` costs nothing.
- The errors `AllocationFailed` and `WorkerPool`. Blood traps when memory runs out, and its pool falls back to the
  calling thread.
- The table butterflies of `opening.rs` for hosts without carry-less products: `std.u64.clmul` has its own fallback.
- The trait `Oracle`. `Tree` takes its place, and a device plugs in through the service `Accelerator`. leanPCS keeps
  only tile roots of its base oracle, so `Tree` still needs such a mode.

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
- Arrays are not `Hash`: use tuples as keys. There is no `enumerate`, `split_at_mut` or `div_ceil`.
- `try` wraps one kind of failure. A call with three needs a handler that names them.

Performance:

- **Build with `--lto thin`.** The compiler splits a program into shards, and even `@inline(always)` is ignored
  across them. The `Ef` transform lost 60% when the program merely grew. `--lto full` was slower on some kernels.
- `@inline` is not enough for hot arithmetic. Use `@inline(always)`.
- Keep vector state in `simd` values across a kernel's interface. Converting from word arrays cost Keccak grinding
  up to 35%, depending on the build mode.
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
