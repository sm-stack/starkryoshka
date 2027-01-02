# Starkryoshka in Blood

An experimental port of the Rust crates to Blood `0.0.30`. It lives on `exp/harry/blood-full-rewrite` only. The
Rust crates are unchanged, and every package here has to produce the same bytes.

| Package | Rust crate | Rust lines | Blood lines |
|---|---|---|---|
| `prover_isa` | `prover/prover-isa` | 1,028 | 669 |
| `statement` | `adapters/statement` | 44 | 50 |
| `field` | `core/field` | 1,863 | 1,388 |
| `transcript` | `core/transcript` | 2,778 | 2,401 |
| `merkle` | `core/merkle` | 1,557 | 1,289 |
| total | | 7,270 | 5,797 |

Lines include tests and comments. Part of the difference is x86-64 and AArch64 intrinsics, which Blood replaces
with `std.simd` and `std.u64.clmul`.

## Commands

Run these from this directory, with `~/.blood/bin` on `PATH`.

```sh
blood check && blood lint
blood test prover_isa statement field transcript merkle interop
interop/check.sh 7 8    # needs cargo: live comparison with Rust, for the given seeds
blood build interop.main --lto thin -o /tmp/interop && /tmp/interop bench [NAME]
```

`interop` has the same commands in both languages (`interop/rust` is a standalone crate):

- `vectors` prints 263 deterministic results of all five packages.
- `prove SEED` prints Merkle openings and grinding nonces. `verify` checks such records from standard input, and
  checks that about 5,200 tampered copies of them are rejected.
- `bench [NAME]` times the same work under the same names.

`interop/fixtures` holds Rust's output, so `blood test interop` compares bytes without cargo.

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
| GF(2^64) butterfly | 0.76 | 0.54 | 0.71 |
| GF(2^192) product | 7.55 | 4.17 | 0.55 |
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

## What is not ported

- The Rust counters `permutations()`, `parents()` and `leaves()`. Blood has no mutable globals or thread-locals.
- The errors `AllocationFailed` and `WorkerPool`. Blood traps when memory runs out, and its pool falls back to the
  calling thread.
- GF(2^64) products stay slower than Rust. `clmul` returns the low word only, so the high word costs a second
  product of bit-reversed factors, and the standard library has no intrinsic for it.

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

Performance:

- **Build with `--lto thin`.** The compiler splits a program into shards, and even `@inline(always)` is ignored
  across them. The `Ef` transform lost 60% when the program merely grew. `--lto full` was slower on some kernels.
- `@inline` is not enough for hot arithmetic. Use `@inline(always)`.
- Keep vector state in `simd` values across a kernel's interface. Converting from word arrays cost Keccak grinding
  up to 35%, depending on the build mode.
- Plain `+` and `-` on SIMD values check for overflow. Mark such functions `@overflow(wrap)`.
- Expressions select `eor3`, `rax1`, `xar` and `bcax` by themselves.

Tools:

- `blood test` builds without optimization. Use `--release` for heavy tests.
- Nothing embeds a file. Tests read fixtures through `std.sys.Fs`, relative to the current directory.
- `blood lint` warns about catch-all arms that drop a failure. Name the failures.
