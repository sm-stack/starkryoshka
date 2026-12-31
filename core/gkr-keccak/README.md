# GKR-Keccak V2

Experimental one-shot binary circuit and membership proofs over K = GF(2⁶⁴) and E = K[Y]/(Y³+Y+1).
Use synthetic inputs. The zero-knowledge result below is conditional on the
commitment and transcript model. The interactive soundness budget does not
certify a noninteractive implementation or post-quantum security.

## Circuit builder

Use `edsl::CircuitBuilder` for a straight-line binary relation. The same
immutable `blueprint::Blueprint` interprets native inputs, constructs a
witness with the `prover` feature and verifies with just core and alloc.
A verifier must compile or otherwise trust the intended circuit independently.
Keep secrets out of the circuit description, constants and public inputs.

```rust
use starkryoshka_gkr_keccak::{blueprint::Inputs, edsl::CircuitBuilder};
use starkryoshka_leanpcs::Poseidon2Rate4;

let mut c = CircuitBuilder::new();
let owner = c.private_digest();
let amount = c.private_word64();
let limit = c.public_word64();
let expected = c.public_digest();
c.assert_le64(amount, limit);
let note = c.keccak256(&[&owner[..], &[amount]].concat());
c.assert_eq_digest(note, expected);
let circuit = c.compile().unwrap();

let private = Inputs { words: vec![1, 2, 3, 4, 75], bits: vec![] };
// Example statement. In deployment the verifier supplies these five words.
let message: Vec<u8> = private.words.iter().flat_map(|x| x.to_le_bytes()).collect();
let digest = starkryoshka_leanpcs::sponge_block(&message, 1);
let mut public = vec![100];
public.extend(digest[..32].as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes));
assert!(circuit.eval_native(&private, &public));
let proof = circuit.prove::<Poseidon2Rate4>(&private, &public).unwrap();
circuit.verify(&public, &proof).unwrap();
```

* `Word64` is a packed binary lane. A `Digest32` contains four little-endian
  words. Declare private and public words or digests in the order they appear
  in their respective slices. Each `private_bit()` consumes one separate
  Boolean in `Inputs.bits`. Exact lengths are required. Handles are local
  to a builder. Use `const_word64` and `const_digest` for fixed literals.
* `keccak256` and `shake256_320_trunc32` absorb whole words at a 17-word rate. Each hash
  has its own suffix, including when the suffix and final pad share lane 16.
  A full last block requires one more permutation for padding.
  `shake256_320` returns all five words. `keccak_f1600` returns 25 lanes.
  `select_word64` and `select_digest` take the false branch first.
  `merkle_root` pairs siblings and bits leaf first. True puts the node on
  the right. The second child follows from XOR of the first and both inputs.
* `checked_add64` forbids overflow. `assert_le64(a,b)` derives a private
  difference and constrains its checked sum with a to equal b. It consumes
  no caller-supplied input. Use `assert_eq_word64` or `assert_eq_digest`
  to connect results to public values. Unasserted results remain private.
* `Word96` stores two little-endian words. The high word is constrained to
  32 bits. `checked_add96` propagates carry through three 32-bit digits,
  then checks that the final digit fits. `assert_le96`, `assert_eq_word96`
  and `select_word96` operate on canonical limbs.
* `merkle_frontier_root` computes a non-full root from a count and up to
  64 subtree roots, lowest height first. Empty leaves are zero. **Authenticate
  the count separately as a public input** or empty subtrees can be claimed
  as occupied, exhausting capacity. For a single authenticated commitment use
  `merkle_frontier_root_bound` on both sides of the update. It hashes
  `front/v1 || raw_root || count_le64` with the selected mode. Assert
  equality with the authenticated root before changing the frontier.
  `merkle_frontier_append` updates it and returns the checked count.
  `merkle_frontier_close` handles the final leaf and returns the full root.
* `verify_lean_sphincs` implements leanSPHINCS:160-v1 with Keccak-256,
  20-byte nodes, compressed addresses, 17 FORS trees of height 10 and
  hypertree heights 5, 5 and 20. Pack the 40-byte key, 40-byte message
  and 6,772-byte signature little-endian with four zero bytes at the end.
  The circuit depends only on `LeanSphincsParams`, so **one verifying key
  covers every signer, message and signature**. The WOTS+C digits stay
  private. Each chain computes all 15 steps and keeps its state until the
  step index reaches the digit. Eleven selections per digit derive the 15
  controls. Each layer constrains its digit sum to `target`. A standard
  signature takes 2,045 permutations with B = 4096 and n = 20.
  The tiny parameters are for tests only.
* Compilation picks the smallest power-of-two batch from 64 to 65,536.
  The default layout gives each permutation, group of six word selections
  or checked 64-bit add one row. Before doubling the batch, the compiler
  tries pairing selections that use the same selector. This fits up to
  twelve selections per spare row or eight alongside a checked add.
  Linear-only registers and extra output lanes also need space. The limits
  are 32B registers and 64B operations before placement.

### Applications

`edsl::merkle_membership(depth, mode)` takes the secret digest followed by
the sibling digests and a separate path bit vector. Public words encode root
then nullifier. Its input convention and hash tags match V2. The proof
uses the separate Blueprint transcript.

`edsl::shielded_spend(32, KeccakMode::Keccak256)` compiles one input and
two outputs. Both builders accept depths 0–32 and either hash mode.

| Input | Declaration order |
|---|---|
| Private words | owner secret, input value, input salt, siblings, then (key, value, salt) twice |
| Private bits | one direction per sibling |
| Public words | root, nullifier, output commitments 0 and 1, fee |

Values and fees occupy one word each. Keys, secrets, salts, siblings and
digests occupy four each. The note preimage is the eight ASCII bytes
`note/v1_`, then owner secret (output key for a new note), amount and salt.
The input owner key hashes `owner/v1` and the private spending secret.
The nullifier hashes `null/v1_`, that secret and the input commitment. See
[the builders](src/edsl.rs) and [working inputs](src/circuit_tests.rs).
The balance constraint in the builder is

```rust
let fee = c.public_word64();
let outputs = c.checked_add64(a, b);
let total = c.checked_add64(outputs, fee);
c.assert_eq_word64(total, value);
```

This is an example relation. A ledger still has to authenticate roots and
reject repeated nullifiers. The relation treats output keys as opaque bytes.
It does not establish ownership of an output through a public-key derivation.

### Blueprint reduction and security scope

SHAKE256-320 hashes a layout prefix and the ordered program. The default
layout uses `binary-circuit/v2`.
Opcodes, operands, hash suffixes, input lengths and constants use little-endian
u64 encoding. Arity is fixed except for length-prefixed hashes and bit projections. The tagged
duplex uses `0x4c45_414e_0000_0007` and header `(1 << 32) | LOG_INV_RATE`.
It absorbs five key words, (public length, n, 0), public words and the
commitment root before sampling any points. The ordinary leanPCS opening
seed is unchanged.

Unused hash slots can hold arithmetic
operands in their inputs. All permutation outputs at lanes 26–29 remain
bound by GKR. The compiler copies repeated registers and pins hash padding,
constants and public inputs. A broadcast selector equals its bit zero.
The compact layout uses the key prefix `binary-circuit/v3`. For each
selection it checks a placement equation `d = a XOR b` and an opcode
equation `out = a XOR (t AND d)`. Both products in a four-lane block
can share t. This uses the existing product masks and constraint budget.

Each addition uses lanes (a, b, sum, cin, cout) and checks

```text
sum  = a XOR b XOR cin
cout = (a AND b) XOR (cin AND (a XOR b))
cin  = cout << 1
cout[63] = 0
```

The transposed shift assigns cout bit i the weight for cin bit i+1,
giving cin bit zero no predecessor. The prover and verifier batch all
word identities with powers of one challenge and evaluate them with a
six-variable bit kernel. The wiring sumcheck is cubic over 6 + log2(B) variables.
For a raw permutation, all 25 outputs are bound. The first four use the
ordinary digest cells. The remaining 21 use arbitrary allocated cells.
Raw rows form a prefix so the first χ sumcheck restricts the extra
lanes to that prefix. An independent scalar batches the output claim
into the wiring sumcheck, sharing the six bit coordinates.

The 32 masked endpoints start at M[1968] through B = 4096 and at M[2560]
for larger batches. The next 47 entries hold 32 squares, 12 mux terms
and three carry terms. Together with the 120 χ products these fit below
dummy row 255. For B > 64 the product sumcheck masks start 80 entries
after the endpoints begin. One ring switch and one masked opening serve
the whole program.

| B | W words | W share of data | n | K rank required of Z |
|---:|---:|---:|---:|---:|
| 64 | 4096 | 1/4 | 16 | 78 |
| 128 | 8192 | 1/4 | 17 | 84 |
| 256 | 8192 | 1/4 | 17 | 84 |
| 512 | 16384 | 1/4 | 18 | 90 |
| 1024 | 32768 | 1/2 | 18 | 90 |
| 2048 | 65536 | 1/2 | 19 | 96 |
| 4096 | 131072 | 1/2 | 20 | 102 |
| 8192 | 262144 | 1/2 | 21 | 108 |
| 16384 | 524288 | 1/2 | 22 | 114 |
| 32768 | 1048576 | 1/2 | 23 | 120 |
| 65536 | 2097152 | 1/2 | 24 | 126 |

From B = 256, lanes 30 and 31 are reserved random words. Each parity
has B free positions per slice. The even positions must span 192 bits.
The odd columns are a common nonzero multiple of the even columns.
For the half-share layout, split W into four contiguous pieces and assign
them to blocks 0, 3, 5 and 6. The limb blocks 1, 2 and 4 alternate M and Z
words. Block 7 is zero. This interleaves masks across selector folds.
The final sumcheck has n − 2 rounds. Its rank guard checks 6(n − 3)
independent limb coordinates. The runtime WHIR guard still checks rank
18 and requires zero grind at level zero. These are conditional masking
checks. The transcript reconstruction tests cover the original size.

`soundcalc_wrapper.gkr_keccak.blueprint` models both N25 and N26.
The minimum conditional interactive bound across the three suites and
eleven layouts exceeds 129.05 bits. The standalone proofs include the
arithmetic and opening only.

### Indexed Blueprint verification

For a fixed program, preprocess once with the prover feature. The verifier
needs only its trusted key, the ordered public words and the proof.

```rust
use starkryoshka_leanpcs::Poseidon2Goldilocks;
let key = circuit.preprocess::<Poseidon2Goldilocks>().unwrap();
let vk = key.vk();
let proof = key.prove_succinct(&private, &public).unwrap();
vk.verify_succinct(&public, &proof).unwrap();
```

Pin the 40-byte `vk.commitment()` independently when using
`BlueprintVk::from_parts` or `BlueprintVk::from_bytes`. It hashes the program
digest, rate, shape and encoded public WHIR root with domain
`binary-circuit/index/v2`.
The indexed duplex uses tag `0x4c45_414e_0000_0008`, the rate header,
five key words, (public length, n, index log), public words and a fresh
masked root. Reuse only the public index. It contains one K word per
sparse term, padded with zeroes. Each term encodes an exponent or output
address, physical slot, lane, source and destination offsets, and an
operation selector. Through B = 4096 the original 20/12/7/6/6/12-bit
encoding is unchanged. Larger batches use all 64 bits (22/16/7/6/6/7). The last
seven bits select one of three groups and one of four kinds per group.
Preprocessing rejects exponents that exceed the field width or indexes
with more than 2²⁶ terms. The prover caches the commitment tree.
Challenge powers are evaluated after the root is fixed.

1. Evaluate the literal contribution before drawing the wiring point.
   Batch pins separately with a fresh scale and dense powers of alpha.
   Packing the 64 Boolean bits in the polynomial basis of K is injective.
   Bitness retains its own weight for every active cell.
2. Run the masked cubic wiring sumcheck. Send the 79 public endpoint
   weights before sampling their batching coin. Subtract the bitness
   diagonal by a geometric product and the ordinary raw output terms
   by equality kernels. Batch the literal with another independent coin.
   The zero-slot selector puts literal and ordinary terms on the same
   denominator-free footing. Its vanishing costs log2(B) / |E|.
3. Sum the remaining incidence terms over the public index. The first
   sumcheck has individual degree 11 through B = 4096 and 12 with the
   factored selector. Bind its 23 endpoint factors by a fresh power
   series. A second sumcheck multiplies up to seven or eight affine
   bit factors by an equality kernel, giving degree 8 or 9 respectively.
   All 64 bit columns now share a point. The Moore ring switch and a
   quadratic sumcheck yield one public evaluation claim.
4. Open both tables together. The common dimension is
   `n = max(blueprint.committed_n(), index_n + 1)`. If the masked table
   grows, insert zero coordinates below its two selectors and zero-pad
   each data group accordingly. The selectors are bits n−7 and n−6 in
   LSB-first order. Private data occupies quadrant 1. The public table
   occupies quadrant 0 when it fits, otherwise quadrants 0 and 2.
   Insert the corresponding zero bits in the index point, with any
   unused high coordinates also set to zero. Regenerate old indexed keys
   with `preprocess` before use. The depth-32 membership route retains its original format.

The paired PCS duplex uses tag `0x4c45_414e_0000_0009`, the version,
common dimension and rate. Absorb each root, point and value in order,
then the two cross evaluations W(q) and I(p), where W is the full masked
table, I the embedded public table, p the masked point and q the extended
index point. Draw gamma and eta. The only chain opens W + gamma I with
weight eq(p, x) + eta eq(q, x). The prover combines the row contractions
and the folded columns directly over E. Both base trees authenticate
the same positions. All subsequent levels have just one tree.

The literal, endpoint weights, address polynomials and I(p) are public.
W(q) uses only random pads. The joint masking condition below also
covers the lane messages and authenticated rows. Reconstruction tests
fit the masks to the simulated tape, including the B = 2048 half-share
layout. The commitment and transcript assumptions below still apply.

### N25 row budget

`starkryoshka_rvm::gkr_keccak::BlueprintExecution::new(vk, &public, &proof)`
records the paired opening on the existing binary verifier AIR. Rate16 is the
default. For Rate4 use `BlueprintExecution::<true>::new` with a
`BlueprintVk<Poseidon2Rate4>`.
The public values digest is the canonical Poseidon2 leaf hash of the
little-endian word `index/v1` followed by the public words. The fixed
program binds the index root and full commitment. A new program needs
its own trusted fixed columns. This route makes no deployment changes.

`BlueprintExecution::new_keccak` replaces that digest with the Ethereum
Keccak-256 of the 32 bytes `starkryoshka/blueprint/keccak/v1` and the
little-endian public words, computed by `blueprint_keccak_hash`. For B
Keccak blocks, B = floor((32 + 8 words) / 136) + 1, the statement takes
10 + 10,656 B + 136 (B - 1) rows. Up to 12 public words fit one block.
The fixed columns differ, so each mode has its own program key.

The exact preflight in `BlueprintExecution::rows` is checked against the
materialized trace. Arithmetic costs 8,192 range rows, one fixed zero,
ceil(wires / 4), ceil(checks / 4), and the cells below.

| Item | Rows |
|---|---:|
| Witness K or E | 1 or 3 |
| Pinned literal | 4 per limb |
| Materialized K or E result | 3 or 8 |
| Isolated E product | 8 plus one product wire |
| Isolated E sum | 8 plus two linear wires |
| Checked E inverse | 3 plus a product and one equality against shared one |

A result can fuse six products and sixteen linear terms. Native operation
counts alone cannot predict row counts. Each Poseidon2 permutation uses
three rows. A duplex block adds two per absorbed scalar, each challenge
draw adds two per four bytes and each nonce costs six including its
permutation, plus short-grind checks. A node costs five with routing and
feed-forward. A leaf of L bytes costs 3 ceil(L / 72) + ceil(L / 12)
plus framing. A complete path of depth d including query extraction uses
7 + ceil(d / 8) + 5d + 3 ceil(L / 72) + ceil(L / 12). The RVM expands
each path even when the native encoding shares siblings. Both base trees
share the same query ports, saving 2 + ceil(d / 8) rows on the second path.

For a pre-optimization diagnostic, keep the masked wiring sumcheck and
substitute 80 source scalars for the literal and endpoint computation,
without absorbing them. Include the public leaf hash and statement prefix.
These partial graphs isolate the wiring budget and cannot verify a proof.
The linear comparison uses fixed public values in the old transpose.

| B = 2048, n = 19 | Public words | Base rows | Headroom | Linear wiring increment |
|---|---:|---:|---:|---:|
| 1,121 permutations | 33 | 344,304 | 179,984 | 1,700,205 |
| 1,441 permutations | 44 | 344,362 | 179,926 | 1,894,253 |
| 1,200 permutations | 193 | 346,855 | 177,433 | 1,665,061 |

The release tests `indexed_blueprint_n25` and `indexed_blueprint_n25_rate4` use a standard leanSPHINCS
vector, seven depth-64 paths and a depth-64
frontier. The 2,557 permutations use B = 4096, n = 20 and index log 18.
With `test-vectors` both tests check the AIR on all 524,288 rows and
compare fixed columns across different witnesses and public inputs.
`soundcalc_wrapper.gkr_keccak.indexed` charges one opening, the two batching
challenges, the algebraic degrees and one N25 wrapper under the existing BCHKS25/Johnson model.

| Profile | Active rows | Equalities | Conditional interactive bits |
|---|---:|---:|---:|
| Rate16 | 410,331 | 103 | 129.079313911 |
| Rate4 | 458,106 | 110 | 129.092151152 |

The `large_indexed_blueprints_n25` release tests check fixed columns
across two inputs to a hash chain with a full first block. Run the
largest two sizes with `--ignored`. Row counts depend on the index
and public input sizes.

| B | Index log | n | Rate16 rows | Rate4 rows |
|---:|---:|---:|---:|---:|
| 8192 | 17 | 21 | 419,802 | 469,811 |
| 16384 | 18 | 22 | 436,855 | 487,960 |
| 32768 | 19 | 23 | 449,324 | 502,239 |
| 65536 | 20 | 24 | 460,585 | 515,062 |

These rows use the Poseidon2 public hash. Keccak-256 adds about 10,650 rows
for up to 12 public words, so B = 65536 at Rate4 no longer fits the 524,288
rows of N25. `BlueprintExecution::with_schedule` proves it at N26, with
1,048,576 rows, a separate shape tag and separate keys.

### Historical depth-32 Blueprint benchmarks (v1)

Apple M4 Pro, shared machine, release build, Keccak-256 application,
fixed synthetic seed [7; 32]. Each row reports the median proving run of
three fresh processes per thread count, with verification timed in that
same run. Proving includes native execution, trace, commitment, reduction,
opening and guards. It excludes circuit compilation and OS entropy.
A separate verification counts extension-field multiplications and sums
the Poseidon2 sponge, node and leaf permutations. Bytes include the root,
24 bytes per stream scalar and the opening, without transport framing.
Proof sizes and counts agreed across both thread counts for these inputs.
Random seeds change grinding time and can change Merkle path sizes.

| Circuit | PCS | 1T prove ms | 1T verify ms | 8T prove ms | 8T verify ms | Bytes | E muls | Poseidon2 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Membership | Rate16 | 812.994292 | 6.696000 | 375.941333 | 8.730375 | 164,192 | 56,391 | 3,629 |
| Membership | Rate4 | 783.011541 | 7.689250 | 366.265459 | 6.748416 | 195,808 | 60,258 | 4,072 |
| Membership | SHAKE | 385.792125 | 7.135167 | 340.502875 | 5.380625 | 295,248 | 73,384 | 0 |
| Spend | Rate16 | 912.433917 | 9.268708 | 392.165500 | 11.294333 | 164,416 | 56,477 | 3,629 |
| Spend | Rate4 | 1060.466583 | 6.843042 | 623.973167 | 6.858250 | 193,632 | 60,344 | 4,052 |
| Spend | SHAKE | 390.038584 | 4.129583 | 296.290875 | 11.246750 | 284,648 | 73,470 | 0 |

Run one case per process with APP=member or spend, BENCH_SUITE=rate16,
rate4 or shake, and RAYON_NUM_THREADS=1 or 8. The fixed seed is for
benchmarking synthetic inputs only.

```sh
APP=spend BENCH_SUITE=rate16 RAYON_NUM_THREADS=8 \
  cargo test --locked --release -p starkryoshka-gkr-keccak --features prover \
  circuit_tests::circuit_benchmark -- --ignored --exact --nocapture
```

## Registered V2 interface and transcript

Derive the public inputs with `GkrKeccakMembership::statement(mode, &secret)`.
With the `prover` feature, `prover::prove::<H>(&statement, &secret)` uses
OS-seeded ChaCha12 and returns a typed root, E stream and one opening.
Call `verify(&statement, &proof)` with an independently trusted statement.
The verifier uses core and alloc. There is no wire framing or V1 compatibility.

The two application tags remain the ASCII strings `gkr-keccak/leaf/v1` and
`gkr-keccak/nullifier/v1`, right-padded with zeros to 32 bytes. True puts the
current node on the right. At depth zero the leaf is the root. Nodes are 32
bytes, using Keccak-256 or the first 32 bytes of SHAKE256-320 independently
of the commitment suite.

The application duplex uses tag `0x4c45_414e_0000_0006` and header
`(2 << 32) | LOG_INV_RATE`. Poseidon2 sets the capacity with `Sponge::tagged`
(PCS seed ends in 04, membership in 05). SHAKE seeds the Keccak duplex with
SHAKE256-320 of the 16 bytes `leanpcs/app/v2__` followed by the little-endian
tag and header. Both absorb C's root, (depth, suffix, 16), then the root and
nullifier in four little-endian words each before drawing points. The opening
uses the unchanged leanPCS claim seed.

## Reduction and layout

* The GKR batch has 4 to 64 instances. Inactive permutations in the batch
  start at zero. The low 12 data coordinates index instance then lane, LSB
  first. Quarter zero holds 4,096 K words, one 64-bit z polynomial per lane.
  Lanes 0–24 are inputs, 25 broadcasts the path bit, 26–29 are digest words.
  Other lanes and out-of-batch words are random. The wiring sumcheck checks
  padding, the shared secret, muxes, predecessors, public digests, bitness
  and equality with the broadcast reference at z = 0.
* Each of 24 cubic sumchecks folds z, instance, then three row bits.
  The prover pads five rows to eight only at the row folds. It sends five
  shifted columns. Their random combination passes through the transpose
  of π, ρ and θ directly into the preceding χ weights. Iota contributes
  a public correction on lane zero. Only the input needs the six-variable
  linear-layer sumcheck and 25 shifted lanes.
* The digest, input and wiring claims generally have different z points.
  Contract each z kernel separately, then sumcheck the three products over
  the same 12 instance/lane variables. The terminal identity is
  `Σ_z A(z,p) s_z`, with `s_z = W_bit(z,p)`. The verifier recomputes all three
  projections from the 64 slices. Short batches have zero coefficient outside
  their range. The shared leanVM ring switch draws two groups of eight coins
  after the slices, giving `T = Σ_z x^z Φ(s_z) = Σ_i Φ(eq(p,i)) W[i]`.
* Each remaining quarter stores one limb of 2,048 M and 2,048 independent Z
  slots. Offset `2i+h` selects M at h = 0 and Z at h = 1. The three weights
  are 1, Y and Y². At depth 32, M uses 337 endpoint, product and dummy slots,
  plus 1,176 coefficients (24 × 45 + 12 + 36 + 24 + 24), totaling 1,513.
  The 158 products are 120 χ products, 30 squares and eight mux products.
* Batch the 31 mask equations to `A·M = v`. A fresh β combines this with T.
  The 14-variable quadratic sumcheck starts at `T + βv`. The witness weights
  are the ring weights, M weights are β times A times the limb basis, and
  Z weights are zero on the cube. Fold h first, then the two quarter bits,
  then the remaining 11 coordinates. The terminal coefficient must be
  nonzero, so division recovers C's value without a further message.
  Restore physical order, inserting 1 and 0 at positions 9 and 10.
  This selects the high 512 rows of each even lane among 64 lanes of
  1,024 rows. All other words are fresh K masks. The 16,384 data words
  expand to 65,536 words and one consumed n = 16 commitment.

## Conditional zero-knowledge theorem

For a fixed valid statement and fresh independent uniform masks, in the
ideal hiding commitment model with honest independent challenges, the joint
arithmetic and one-opening linear view is simulatable given the statement
on the good events below. More precisely, for each fixed adaptive tape
satisfying the rank and nonzero conditions, the real and simulated transcript
fibers have equal probability. This includes the complete first WHIR
contraction, so all subsequent oracles and messages can be coupled.

Extending the result to a Fiat–Shamir proof requires a programmable transcript
and a hiding, simulatable Merkle layer that can supply a root before the
challenges and consistent paths for the eventual queries. This assumes the
unopened masked leaves and internal hashes can be replaced in the hash
hybrid, with no premature oracle hits, collisions or inconsistent programming.
The concrete claim is conditional on that hybrid, pseudorandomness of the
private stream and the probability of bad events. No concrete ROM or QROM
advantage bound is claimed. Never open the same layout twice. The tests
check the linear algebra and replay under ideal roots, not these hash assumptions.

### Arithmetic coupling

For a private round with incoming correction h, add

    X h + ρ (a + b (X² + X) + c (X³ + X)).

Set c to zero for quadratics. The Boolean sum is h. Carry the correction at
the challenge into the next round. For nonzero ρ the fresh coefficients map
bijectively to the free messages at 0, 2 and (for cubics) 3. The ledger
unrolls the carry by suffix products. Independent endpoint shifts determine
the linear discrepancies, with pair products recorded separately. The
eight-variable product test has a zero-weight dummy at index 255 with three
independent entries. Its nonzero terminal equality weight lets the simulator
solve the three projections and then recover the earlier product-round
coefficients. These coefficients are fresh even conditional on the dummy.

For each parity h, restrict eq(p,i) to the 1,024 free positions in lanes
32–63 of that parity. The verifier checks binary rank 192 for even positions
and nonzero p[0]. The odd coefficients are a nonzero common multiple.
Independent bits therefore give 64 independent uniform E slices **per parity**.
This stronger condition matters because the first final g(0) includes the
even witness contribution plus βv. Both it and the sent slices are functions
of the two parity vectors. The structured equality weights are correlated,
so an independent random matrix failure estimate would be unjustified.

The first fold produces (1+r)M+rZ limb by limb. Uniformity of an E-valued
M+γZ alone would not justify subsequent quarter messages. Instead the prover
checks the actual K-linear map from Z to the 26 remaining free E messages
(first g(2), both messages in rounds 2–13 and last g(0)). It tests a public
subset of 192 limb columns for rank 78 over K and aborts on failure. Both
last Boolean weights must be nonzero. The last g(2) is then determined by
g(0) and the running sum, since these fix both final data endpoints. At
fixed coins, the rank test makes every translation of the 26 messages
solvable with the same number of preimages. Prefix constraints are rows
of the same map, so fixing an adaptive tape introduces no extra equations.

The simulator draws uniform private messages, uses an independent packed
table for the slices, solves one M coordinate for the nonzero batched
functional and runs the last sumcheck with fresh Z. To couple a witness,
match both parity vectors using free bits, recover shifts and round masks,
fill products and solve the dummy projections. Recompute affected round
coefficients with the same coins. Finally translate Z by solving the 78
equations. The reconstruction test runs the ordinary writer on the result
and compares every scalar and the opening claim.

### WHIR coupling

Fix the six lane coins and the distinct level-zero queries in a transcript.
For two data tables with equal opening claim, take their difference.

1. Cancel each even lane's queried evaluations using its low 512 free rows.
   This requires full row rank of the restricted additive RS evaluation map.
   The first 512 basis polynomials span degree below 512 and the distinct
   query counts are bounded by 176, 130 and 345 respectively for Rate4,
   Rate16 and SHAKE up to n = 26. At n = 27 the Rate4 bound is 178.
   The masked claim point ignores these low rows.
2. For each row, use the same K-linear right inverse on the 32 odd lanes
   to cancel the five lane constants after the parity round and the final
   contracted E word. This is the L4 rank-18 condition (six E outputs).
   Odd lanes have zero claim weight. Applying the same linear map to every
   row preserves the zero queried evaluations because encoding is K-linear.
3. The first constant equals the claim. In each later round the constant
   fixes the even endpoint given nonzero even weight. Working backwards
   from the contraction fixes the odd endpoint and quadratic coefficient
   given nonzero fold coin and folded weight. The first round follows too.
   Thus the six message pairs, full contracted table and opened base rows
   agree. A simulator can start from any dummy table satisfying the claim
   (requiring the claim coefficients to span E over K), add fresh layout
   masks and run WHIR in the ideal commitment model.

For paired openings fix the public table and subtract its contribution.
Preserve the entire contraction against q's row kernel in **each** lane.
The high row bit of q is zero, so every data difference initially has
zero contraction. In step 1 solve the query equations on the free low
rows subject to three additional K equations per lane. For t queries
the prover forms P(X) = product(X + query) in the additive novel basis.
P, XP and X²P vanish at every query, including duplicates. They fit
because t + 3 ≤ 2^(n−7). The prover checks their contractions span E
over K. This gives a correction for arbitrary contraction errors after
interpolating the distinct query values. Step 2 applies the same K-linear
map to each row, preserving all three equations and every query. Thus
W(q) and every lane message for the second weight agree as well.
The guard checks nonzero lane factors and rank 18 using the actual six
coins. A small-instance K-rank test includes both quadrant layouts,
the cross evaluation, mixed messages, full folded table and RS openings.
This argument concerns the linear view under the ideal commitment and
transcript assumptions above.

For single openings, the prover replays the first six WHIR message pairs from
the claim seed and discards the proof on a zero fold coin or odd-lane
K-rank below 18. Other nondegeneracy assumptions remain conditional. The small-view test includes encoded queries, all lane messages,
the complete folded table and claim. Its rank increases by three K dimensions
when data columns are added, exactly the E claim. This is separate from the
runtime arithmetic rank guards. The theorem gives no numerical bound for
aborts or exceptional opening coins.

## Interactive budget

`PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.gkr_keccak` sums exact
rational errors under the leanPCS unique-decoding and BCHKS25/Johnson
assumptions. The depth-32 arithmetic charge is 1,475 / 2¹⁹², or 181.473501
bits. The ring switch costs two linear tests. A nonzero slice difference
survives at least one Frobenius row by independence of the polynomial basis
(Moore matrix). Undoing that block's Frobenius gives a nonzero linear form
in g. Conditional on survival the remaining test is linear in f. The N25
wrapper uses measured depth-32 row and equality counts (306,810 and 91
at Rate16, 334,014 and 112 at Rate4). The N26 column keeps these equality
counts but charges all 1,048,576 rows as active. `indexed` instead takes the
measured rows and either schedule.
The RVM checks the masking rank during native admission. The binary AIR
does not certify this privacy condition. The registered wrapper comparison covers the two Poseidon2 suites.

| Suite | n = 16 opening | N25 total | N26 total |
|---|---:|---:|---:|
| Rate4 | 135.094550546 | 129.088926416 | 129.061909158 |
| Rate16 | 134.840998156 | 129.084618489 | 129.057681037 |

For comparison, 866a4e0 charged 180.919849 arithmetic bits. Its N25 totals
were 129.073025035 and 129.047775325 bits for Rate4 and Rate16. Substituting
N26 into the same two-opening budget gives 129.046301200 and 129.021510940.

## Depth-32 Keccak-256 measurements

Run one process per measurement to isolate global verifier counters.

```sh
for t in 1 8; do
  for h in rate4 rate16 shake; do
    RAYON_NUM_THREADS=$t BENCH_SUITE=$h cargo test --locked --release \
      -p starkryoshka-gkr-keccak --all-features benchmark -- --ignored --nocapture
  done
done
```

Apple M4 Pro, fixed seed `[7; 32]`. Payloads count encoded roots, 24 bytes
per E message and the opening bytes. The fixed-seed digest test covers all
three, including grinding nonces. E products and Poseidon2 permutations
are native verifier counts, excluding row packing. These counts are
independent of thread count.

| Suite | Version | Stream | Roots | Opening(s) | Total bytes | E products | Sponge | Leaf | Node |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Rate4 | 866a4e0 | 60312 | 64 | 213768 + 196216 | 470360 | 79734 | 1628 | 4805 | 3289 |
| Rate4 | V2 | 34728 | 32 | 159304 | 194064 | 50425 | 1018 | 2003 | 1034 |
| Rate16 | 866a4e0 | 60312 | 64 | 171064 + 157576 | 389016 | 71041 | 1645 | 3477 | 3355 |
| Rate16 | V2 | 34728 | 32 | 131112 | 165872 | 46558 | 1017 | 1480 | 1174 |
| SHAKE | 866a4e0 | 60312 | 80 | 360960 + 309944 | 731296 | 107275 | 0 | 0 | 0 |
| SHAKE | V2 | 34728 | 40 | 255240 | 290008 | 63551 | 0 | 0 | 0 |

The first χ pass contracts three bit planes over the instance kernel before
materializing any extension rows. The ring-weight expansion uses two
six-coordinate kernels per Frobenius term. Opening includes leanPCS's
self-check. Separate verifier timing excludes the subsequent counted run.
The Poseidon2 schedules have two 17-bit query grinds, down from six.
The shared four-way ordered nonce search is unchanged. Reducing its
16,384-nonce window can reduce speculative work in the last window but
increases Rayon launches on misses. The seed fixes the work for comparison
and timing does not predict the tail for fresh random commitments.

Paired runs in milliseconds on a shared machine. The baseline was built
from a clean archive of 866a4e0 with the same release flags. Each pair
ran the baseline then V2. Each row shows the run with the median proving
total of three, including that run's phase times. Concurrent builds and
other CPU jobs varied during the measurements. The earlier 866a4e0
README reported 8-thread totals of 272.198208, 474.623791 and 202.576125
ms for Rate4, Rate16 and SHAKE, respectively.

| Suite | Threads | Version | Trace | Layout | Commit | Reduction | Open | Total | Verify |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| Rate4 | 8 | 866a4e0 | 0.190583 | 9.740542 | 130.733500 | 68.259500 | 205.701792 | 414.625917 | 17.993625 |
| Rate4 | 8 | V2 | 0.461542 | 1.460250 | 12.476666 | 63.713792 | 118.341792 | 196.454042 | 9.029166 |
| Rate16 | 8 | 866a4e0 | 0.194084 | 9.951666 | 273.029042 | 76.982833 | 242.706834 | 602.864459 | 14.171083 |
| Rate16 | 8 | V2 | 0.198208 | 0.772459 | 30.877041 | 59.105709 | 63.897166 | 154.850583 | 8.048584 |
| SHAKE | 8 | 866a4e0 | 0.204208 | 8.719958 | 16.106292 | 107.281667 | 110.667541 | 242.979666 | 16.761042 |
| SHAKE | 8 | V2 | 0.405125 | 1.328500 | 4.852792 | 84.395208 | 42.772500 | 133.754125 | 5.922667 |
| Rate4 | 1 | 866a4e0 | 0.420083 | 9.709709 | 406.199166 | 201.576334 | 685.232458 | 1303.137750 | 15.257958 |
| Rate4 | 1 | V2 | 0.186209 | 0.718791 | 29.303167 | 85.343292 | 378.659166 | 494.210625 | 8.583709 |
| Rate16 | 1 | 866a4e0 | 0.194333 | 6.366875 | 1274.281750 | 113.274750 | 965.216792 | 2359.334500 | 19.363667 |
| Rate16 | 1 | V2 | 0.179708 | 0.713958 | 122.508334 | 96.057166 | 162.846709 | 382.305875 | 7.616583 |
| SHAKE | 1 | 866a4e0 | 0.195000 | 6.889334 | 34.858583 | 124.712792 | 182.582958 | 349.238667 | 9.992958 |
| SHAKE | 1 | V2 | 0.254084 | 0.734208 | 5.628125 | 102.142542 | 39.427791 | 148.186750 | 5.468209 |

A second V2 series ran 31 processes per suite at eight threads in round-robin
order. The fixed proof bytes stayed identical. The 100 ms goal was not met
at the median for any suite on this shared machine.

| Suite | Minimum ms | Median ms | Maximum ms | Below 100 ms |
|---|---:|---:|---:|---:|
| Rate4 | 146.699500 | 190.781333 | 241.201750 | 0/31 |
| Rate16 | 121.257333 | 162.266875 | 271.653834 | 0/31 |
| SHAKE | 89.501291 | 109.787583 | 261.321875 | 9/31 |

A disposable build reduced the grind window from 16,384 to 4,096 nonces.
All fixed-seed digest checks passed. In 11 eight-thread pairs per suite,
median opening time rose from 90.517250 to 98.766750 ms for Rate4 and
from 50.184667 to 58.830916 ms for Rate16. We retained the original window.
