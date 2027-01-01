# Route 4 client and native verifier

The implementation follows [leanPCS at 67e63be3](https://github.com/leanEthereum/leanPCS/tree/67e63be3/docs).
The suite is a trusted protocol parameter. The wire carries version 1 and the number
of variables, followed by the suite's root, the point and the value. Each extension
element uses 24 bytes in big-endian order. For a batch, bind the ordered statement
hash and verify all 1 to 16 claims, including duplicates.

| Rust suite | Rate | Root bytes | Base leaf order | App transcript |
|---|---:|---:|---|---|
| `Poseidon2Goldilocks` (default profile) | 1/16 | 32 | ascending | Poseidon2 duplex |
| `Poseidon2Rate4` | 1/4 | 32 | ascending | Poseidon2 duplex |
| `Shake256_320` (feature `shake`) | 1/2 | 40 | descending | Keccak sponge with suffix 0x02 |

The two Poseidon2 profiles have distinct transcript headers. The PCS verifier
builds with `no_std` and `alloc`. Enable `prover` for host proving and `witness`
for graph recording. The plain PCS reveals linear functions of the message.
Opening consumes the commitment. Never recommit a private table with the same
masks. The membership prover draws fresh entropy for each proof.

## Membership

Generate a trusted `Index::<H>::new(log_rows, depth)` once and distribute its
verifying key independently of the proof. The index construction checks P5z by
peeling the padded permutation. Verify against the expected PIOP address and
the SHAKE256-320 message for the expected tag and state root. All five message
words enter the transcript. The route exposes only the first 32 bytes as `pvh`.

The reduction accepts row logs 14 through 22. Small test circuits exercise the
same algebra at logs 14 through 17. The actual circuit needs two Keccak-f
permutations even at depth zero, so it starts at log 18. A path may have up to
32 siblings. Insufficient space for the circuit and 16 padding rows returns
`Error::Shape`. At log 22 and depth 32, the verifier checks W, wiring and T in
that order with 26, 24 and 28 variables respectively.

For both Poseidon2 profiles the first overwrite block contains lanes 0 through 8.
All nine carry masks on both W and T, including lane 8 of group 4. The binding term in the ideal-permutation
estimate is the leaf sponge's four Goldilocks capacity lanes, approximately
2^-256 per call per target leaf. The last block of a 64-word leaf absorbs only
lane 63, which is zero in both pruned layouts. The capacity margin still
comfortably exceeds the 128-bit hash security target.
The rank and layout tests check the algebraic conditions. A formal argument for
the Poseidon2 feed-forward construction remains open.

## IOP error budgets

Run `PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.leanpcs` from the repository
root. The tests compare the Rust schedules with exact rational error bounds.
Level zero uses unique decoding with no OOD sample. Internal levels use the
explicit BCHKS25 bound. Each query batch has 17 bits of work. The tables below
omit the zero fold grind at level zero. Bits are rounded to nine decimal places.

We apply BCHKS25 Theorem 4.2 as mutual correlated agreement for a
characteristic-2 interleaved Reed–Solomon code on an additive domain. The
bytecode opening of leanVM and gkr-keccak do the same, see
[Modeling assumptions](security.md#modeling-assumptions). Tail levels use
Johnson multiplicity `m = 2` for Rate16 at `n >= 22` (including production
sizes) and Rate4 at `n >= 27`.
This relies on the `m >= 1` relaxation that `ethereum/soundcalc` attributes to
the remark after BCHKS25 Lemma 3.1. Level zero applies the unique decoding bound
of BCIKS20 on the same domains. All three are modelling assumptions.

The tables and the calculator extend through `n = 32`. The
[RVM formalization](../formal/rvm/README.md) derives these errors in Lean only
for the production subset `n = 16..28`, and its `ValidOpening` refuses every
other size. It does not cover `n = 29..32`.

### Rate16

| n | Queries | Internal fold grinds | Bits per opening |
|---:|---|---|---:|
| 16 | 130, 40 | 0 | 134.840998156 |
| 17 | 130, 40, 24 | 6, 7 | 134.579020466 |
| 18 | 130, 40, 24 | 7, 8 | 134.579020466 |
| 19 | 130, 40, 24 | 8, 9 | 134.579020466 |
| 20 | 130, 40, 24 | 9, 10 | 134.579020466 |
| 21 | 130, 40, 24 | 10, 11 | 134.579020466 |
| 22 | 130, 41, 25, 18 | 0, 0, 0 | 134.683496170 |
| 23 | 130, 41, 25, 18 | 0, 0, 0 | 134.680303519 |
| 24 | 130, 41, 25, 18 | 0, 0, 0 | 134.673939336 |
| 25 | 130, 41, 25, 18 | 0, 0, 0 | 134.661294578 |
| 26 | 130, 41, 25, 18 | 0, 0, 0 | 134.636332764 |
| 27 | 130, 41, 25, 18, 14 | 2, 0, 2, 5 | 134.705259742 |
| 28 | 130, 41, 25, 18, 14 | 3, 0, 3, 6 | 134.684029540 |
| 29 | 130, 41, 25, 18, 14 | 4, 1, 4, 7 | 134.684029537 |
| 30 | 130, 41, 25, 18, 14 | 5, 2, 5, 8 | 134.684029530 |
| 31 | 130, 41, 25, 18, 14 | 6, 3, 6, 9 | 134.684029517 |
| 32 | 130, 41, 25, 18, 14, 12 | 7, 4, 7, 10, 15 | 134.657692062 |

### Rate4

| n | Queries | Internal fold grinds | Bits per opening |
|---:|---|---|---:|
| 16 | 175, 61 | 0 | 135.094550546 |
| 17 | 176, 61, 31 | 0, 0 | 135.319033650 |
| 18 | 176, 61, 31 | 0, 0 | 135.318878070 |
| 19 | 176, 61, 31 | 0, 0 | 135.318566960 |
| 20 | 176, 61, 31 | 0, 0 | 135.317944941 |
| 21 | 176, 61, 31 | 0, 0 | 135.316701707 |
| 22 | 176, 61, 31, 21 | 0, 0, 0 | 135.323446241 |
| 23 | 176, 61, 31, 21 | 0, 0, 0 | 135.303199099 |
| 24 | 176, 61, 31, 21 | 1, 0, 0 | 135.301810856 |
| 25 | 176, 61, 31, 21 | 2, 0, 0 | 135.299038370 |
| 26 | 176, 61, 31, 21 | 3, 0, 0 | 135.293509331 |
| 27 | 178, 60, 31, 21, 16 | 6, 0, 0, 1 | 135.057645483 |
| 28 | 178, 60, 31, 21, 16 | 7, 0, 0, 2 | 135.029630704 |
| 29 | 178, 60, 31, 21, 16 | 8, 1, 0, 3 | 135.014466429 |
| 30 | 178, 60, 31, 21, 16 | 9, 2, 1, 4 | 135.014466427 |
| 31 | 178, 60, 31, 21, 16 | 10, 3, 2, 5 | 135.014466423 |
| 32 | 178, 60, 31, 21, 16, 13 | 13, 4, 3, 6, 11 | 135.109856978 |

### Composition at depth 32

| Profile | Dedicated AIR | Wrapper | Client | End to end |
|---|---|---:|---:|---:|
| Rate16 | n25 | 129.111557397 | 133.079658327 | 129.022198488 |
| Rate4 | n26 | 129.084117025 | 133.617709314 | 129.023133022 |

The upstream SHAKE schedules use a separate integer Jo26 certificate. The
minimum per-message bits are 160.002242140 at n24, 160.000758529 at n26, 160.000016730 at n28.

Composition assumes the indicated dedicated AIR heights. Stage 2 must measure
the row counts and check the bridge. These IOP figures exclude hash collision
security. Both the Poseidon2 digest and the truncated public value have nominal
collision resistance around 128 bits. GPU latency has yet to be measured.
