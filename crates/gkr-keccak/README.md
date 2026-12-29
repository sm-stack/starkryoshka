# Experimental GKR Keccak membership

Use synthetic inputs. The arithmetic simulator assumes ideal hiding commitments.
End-to-end simulation of the concrete commitments, Fiat–Shamir transcript and
WHIR openings remains unproved. The interactive error calculation assumes the
model in `soundcalc_wrapper.leanpcs` and room in the n25 wrapper. It does not
certify post-quantum security of the noninteractive protocol.

## Interface

`GkrKeccakMembership::statement(mode, &secret)` derives the public inputs.
With the `prover` feature, `prover::prove::<H>(&statement, &secret)` returns a
`Proof<H>`. Call `verify(&statement, &proof)` with an independently trusted
statement. The verifier uses only core and alloc. The proof holds typed roots,
a vector of E scalars and two byte strings. No network framing is specified.

The two 32-byte tags are the ASCII strings `gkr-keccak/leaf/v1` and
`gkr-keccak/nullifier/v1`, right-padded with zeros. A true path bit places the
current node on the right. Depth zero binds the leaf as root. Both modes use
32-byte nodes. The SHAKE mode takes the first 32 bytes of SHAKE256-320.
The application mode is independent of the commitment suite.

## Reduction

The witness uses LSB-first coordinates (z, instance, lane). Lanes 0 through 24
store the permutation input, 25 stores the broadcast path bit, and 26 through
29 hold the digest. Lane 30 is unused. Lane 31 contains independent K words.
Batch sizes run from 4 to 64. Inactive instances permute the all-zero state.
The smallest witness is zero-extended before the full fourfold mask layout.

The 24 rounds reduce the four-lane output equality to a claim on the input.
Each round has a cubic sumcheck over z and instance, then a quadratic sumcheck
over z. The verifier evaluates the transpose of the linear layer using a
cyclic correlation recurrence. For an odd shift the low source bit determines
the carry. The wiring sumcheck moves predecessor reads to the corresponding
digest coefficients and the broadcast reference to z = 0. The three resulting
linear forms share one witness sumcheck and one consumed commitment.

## Masking argument for the arithmetic messages

For a private sum with public correction h, send the ordinary round polynomial
plus

    X h + ρ (a + b (X² + X) + c (X³ + X)).

Here c is zero for quadratics. The correction sums to h on {0,1}. Update h
to the correction evaluated at the challenge. Unrolling the recurrence gives
the suffix products. The random part has known cube sum zero, so there is no
separate mask-sum message. With nonzero ρ the random part ranges bijectively
over polynomials of the prescribed degree with Boolean sum zero. In particular
the constant is fresh even in the last round. Using only positive powers in
the suffix terms would leave this constant fixed and would add the first
variable's coefficients to the declared cube sum.

The two roots are absorbed before sampling points. Each private terminal lane
is shifted by a fresh E element. The digest and wiring endpoints have their
own shifts. The verifier records the endpoint discrepancy as a linear form in
the mask table. Its 638 product constraints cover 600 χ products, 30 squares
and 8 mux products. A 10-variable cubic sumcheck tests these products. Its
three terminal evaluations include independent random values in the last
row, whose constraint weight is zero. The verifier requires nonzero terminal
weight for this row. The witness evaluation includes the free lane. The
verifier checks that three of its K coefficients span E and rejects a zero
common factor.

There are 54 linear equations, batched after the product projections. Write
their aggregate as A·M = v. The prover sends s = A·Z for independent uniform Z
before γ. Conditional on s, the folded vector M + γZ is uniform on the
hyperplane A·x = v + γs for nonzero γ. The last quadratic sumcheck uses this
vector. A single opening scales by 1/(1+γ) and uses the selector γ/(1+γ).
Both denominators and the nonzero functional are checked. The limb selector
uses weights proportional to (1,Y,Y²,Y³).

At depth 32 the mask table uses 1,872 endpoint, product and dummy slots and
1,252 round coefficients (24 × 48 + 36 + 34 + 30). Each half has 4,096 E
slots. Four K words per slot, two halves and fourfold layout expansion give
2^17 K words. Even three-word packing of 3,124 slots per half would exceed
the 2^14 data words available at n = 16.

Under ideal hiding and independent uniform randomness the simulator draws
the free round messages and shifted endpoints uniformly. It draws s uniformly,
solves one coordinate of the folded vector and runs the final sumcheck.
The test replays these messages through the verifier reduction and checks
both resulting evaluation claims. This argument covers the arithmetic
transcript given ideal roots. The implementation uses OS-seeded ChaCha12.
The layout tests check support and rerandomization, which alone cannot prove
the joint distribution of adaptive WHIR openings.

## Reproduction

Run the locked release tests with all features. The ignored benchmark runs
one suite per process to isolate global operation counters. Set
`BENCH_SUITE` to `rate4`, `rate16` or `shake` and `RAYON_NUM_THREADS` to the
desired thread count. Select `benchmark -- --ignored --nocapture`.
The benchmark uses a fixed test seed. Opening time includes the self-check
in Layer 1. Verification is timed separately before enabling counters.
Proof payload bytes count encoded roots, 24 bytes per scalar and both openings.

## Depth-32 Keccak-256 measurements

Apple M4 Pro, release build, one process per sample. Times in milliseconds.
The historical column is the published total at `d5eebb0`. To account for
other workloads on this Mac, each new sample paired a fresh `d5eebb0` run
with the optimized build. Before and after are median totals over three
pairs. Speedup compares these two medians.

| Suite | Threads | Historical | Before | After | Speedup |
|---|---:|---:|---:|---:|---:|
| Rate4 | 1 | 1955.258750 | 2254.236542 | 993.223833 | 2.27× |
| Rate16 | 1 | 3554.889417 | 4114.530500 | 1957.943583 | 2.10× |
| SHAKE256-320 | 1 | 1104.772666 | 1225.483334 | 277.328917 | 4.42× |
| Rate4 | 8 | 510.784875 | 712.069791 | 272.198208 | 2.62× |
| Rate16 | 8 | 896.555667 | 1247.784000 | 474.623791 | 2.63× |
| SHAKE256-320 | 8 | 463.013458 | 656.527333 | 202.576125 | 3.24× |

Phase times from the optimized run with the median total. Verification is
timed separately and excluded from total proving time.

| Suite | Threads | Trace | Layout | Commits | Reduction | Openings | Total | Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Rate4 | 1 | 0.167916 | 5.707792 | 277.246750 | 89.522667 | 620.578708 | 993.223833 | 14.689083 |
| Rate16 | 1 | 0.198750 | 5.928625 | 1121.250875 | 89.736791 | 740.828542 | 1957.943583 | 12.611292 |
| SHAKE256-320 | 1 | 0.185333 | 5.527917 | 30.413833 | 88.042000 | 153.159834 | 277.328917 | 8.299500 |
| Rate4 | 8 | 0.190958 | 6.734000 | 58.558000 | 48.233750 | 158.481500 | 272.198208 | 16.196875 |
| Rate16 | 8 | 0.195500 | 7.207083 | 242.261292 | 46.361625 | 178.598291 | 474.623791 | 14.535459 |
| SHAKE256-320 | 8 | 0.179750 | 6.188250 | 12.819750 | 84.233875 | 99.154500 | 202.576125 | 8.245250 |

Layout consumes the seeded stream for W and M in order. Rayon runs the
commitments in parallel and later does the same for the openings. LeanPCS
retains encoded base rows and Merkle hashes when the codeword fits in 64 MiB
per commitment. The limit covers rows alone. At Rate4, W and M retain 16 and
4 MiB of rows. Larger codewords still stream one coset at a time.

Reduction includes wiring, both GKR sumchecks and all mask checks. The first
round of each χ sumcheck accumulates bit planes at 0, 2 and 3. The free
witness lane contains full K words. Dense products use the optional prover
ISA with scalar fallback. For each suite the fixed-seed test pins one
SHAKE256-320 digest over both encoded roots, the little-endian scalar stream
and both openings.

Payload sizes in bytes and native verifier counts. The three rightmost
columns are Poseidon2 permutations. These counts exclude row packing and
do not establish a circuit size.

| Suite | Stream | Roots | W opening | M opening | Total | E products | Sponge | Leaf | Node |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Rate4 | 60312 | 64 | 213768 | 196216 | 470360 | 79734 | 1628 | 4805 | 3289 |
| Rate16 | 60312 | 64 | 171064 | 157576 | 389016 | 71041 | 1645 | 3477 | 3355 |
| SHAKE256-320 | 60312 | 80 | 360960 | 309944 | 731296 | 107275 | 0 | 0 | 0 |

The interactive model gives 180.919849 bits for the arithmetic reduction.
Adding both openings and the assumed n25 composition gives 129.073025 bits
for Rate4 and 129.047775 for Rate16. The SHAKE schedules at these sizes lack
certificates in the reference calculator.
