# Track 2 dedicated leanVM AIR · design v2

This document records the protocol and the Case A measurements. The verifier
accepts a Case A execution for a registered guest and checks **both**
bytecode claims. The native oracle is `verify_aggregate`. Its reduction
alone leaves the raised and deferred claims outstanding.

The chain is `[leanVM AIR, bridge n24, shrink n20]`, innermost first.
The bridge is a generic `ADAPTER_N24` program. The remaining path through
`SHRINK_N20`, `CORE_SHRINK`, Stage B n18 and `registry/v2` uses the v2
freeze manifest. The historical operation census below is useful for
cross-checking instrumentation. It cannot select a height.

## Admission and statement

For this key, the eight announced scalars in upstream order are
`[18, 69915, 54276, 20476, 47896, 1444, 3662, 4]` with zero high
limbs. They specify memory log, the six table sizes and the execution
inverse rate log. Admit 23 bytecode variables, the layout derived by
`build_layout` from those exact sizes, four leanXMSS claims, one
leanSPHINCS claim and one DA root. Native `AggregateClaims::is_sorted` applies strict
lexicographic `<` to every adjacent pair of 80-byte claims **within each
list**, in parameter, root, message order. This rejects duplicates. The
singleton list passes vacuously. The AIR's `Builder::less` subtracts the
later claim from its predecessor, starting at the last byte, and requires
a final borrow of one. This proves the same ordering. Only the hash
preimage swaps the root and parameter.

Native `Sponge::limb` skips a challenge lane equal to p − 1 and retries.
The fixed AIR schedule **rejects** that execution. The recorder flags a
skip and `CANON` requires the high 32 bits of every draw lane to differ
from 0xffffffff. For a canonical lane this excludes exactly p − 1.
This restriction concerns challenge extraction. The nonce work lane has
its own low-bit check and canonical digest lanes may still equal p − 1.
The proof contains one deferred point of length 23, its value and
exactly one execution proof. Require canonical digests, exact scalar
counts, the prescribed query ladders and exhaustion of both cursors.
Expand compressed paths into one complete authentication path per draw
for the AIR. Repeated queries use the same root and position. Even
disjoint paths occupy the same rows. This fixes the synthetic maximum
without relying on a particular squeeze, nonce, proof length or sharing
pattern.

```text
policy_id = digest(admitted shape, policy)
vk = H(R_bc ‖ iv ‖ digest(admitted shape, policy))
pvh = statement_digest(iv, claims, deferred)
```

Use separate versioned Poseidon2 domains for the policy and key. Encode
integers as fixed-width unsigned words, prefix lists with their lengths,
and pack arbitrary bytes injectively in chunks of at most seven bytes.
Encode the four output lanes as canonical big-endian words (I-6).
`R_bc` commits the fixed guest's encoded bytecode and `iv` is its original
32-byte Keccak IV. At key generation check the guest encoding, derive
both from the same words and pin them together. Policy includes the
shape above, execution and bytecode opening parameters, AIR version,
trace height, PCS schedule, wiring commitment and padding rules.

The verifier derives the key from trusted parameters and compares its
four words and zkVM id 3 with the statement. The bridge constrains this
same check and the I-5 step. Neither the program nor the bridge accepts
a replacement policy from the proof. The fixed wiring table specifies
each row's operation, operand provenance, output, multiplicities, constants
and active slots. Its root and first cell are verifier constants.
Constrain the observed size limbs **in the sponge input** to the eight
constants above. Constrain all offsets, list lengths, sorting, padding,
query bits, nonce tests and hash transitions, including the equality of
the recomputed statement digest to the public words. Extra active slots,
free terminators and shorter transcripts are forbidden by the relation.
The witness builder's admission check is only an early error. A proof
for a different shape fails even if a different builder supplies it.

## Commitment order

After binding the description, trusted key, program and public words,
the exact order for a dedicated key is

```text
main → β,γ,ρ → Q* → (z,w) → late-1 → β′,γ′ → late-2 → α
```

Each table message includes its root and first cell. Each message and
draw has a distinct domain and fixed length. Main fixes all bits, carries,
multiplicities and operand choices. The first lookup round checks main
tuples including range and wiring information. The first late table
contains that argument's partial sums and the evaluations at (z,w)
used by the arithmetic circuit. The second lookup round checks tuples
containing those late values. Its sums go in late-2. The verifier samples
fresh row coordinates after α, checks the degree-eight zerocheck and
binds all openings before drawing their batching coin. Use two disjoint
dual WHIR openings with separate contexts bound to that transcript,
one for (fixed, main) and one for (late-1, late-2). Four tables are
authenticated even when a row of a particular table is unused.
The four-table implementation in `rvm::proof::late` starts from the
generic circuit's transcript tag. It absorbs the versioned program
digest of the trusted vk and the nine I-6 words. Tags 1 through 4
identify main, the quotient header (including length), late-1 and
late-2. The late pair opens first with tag 5. The base pair starts
from its verified final capacity with tag 6. A big-endian u32 byte
length precedes the late opening. Both readers require exhaustion.
Generic and core keys retain their own transcripts.

### Lifted arithmetic and quotient

Write a word as a polynomial of bits in x and an extension element
as three such words in y. A node with products and additive inputs L
must satisfy over the integers

```text
Σ A_j B_j + L = C + Q_m m + Q_n n + 2R
m = x^64 + x^4 + x^3 + x + 1
n = y^3 + y + 1
```

Reduce by n first, then m. With input degrees at most (63,2), Q_n has
shape 127 × 2 and Q_m has shape 63 × 3. Zero-pad K nodes to the same
shape. Number nodes in fixed program order from zero and form each
quotient sum with weights ρ^i. **Send all 443 extension coefficients
in the clear**, Q_m then Q_n, increasing x within increasing y.
Absorb the entire canonical encoding before either evaluation point is
drawn. A quotient chosen in a late table would invalidate the polynomial
identity test. At (z,w) the batched residual must equal
`Q*_m(z,w) m(z) + Q*_n(z,w) n(w)`. Constrain the powers, operands,
products and running total through the late tables, with both endpoints
fixed. Generate β powers through 192 by multiplication from the sampled
coin. Include the type and address in the compressed tuple.

Range-check signed carries by offsetting by 4096 and looking up a
13-bit integer. Split long sums into nodes of at most six products and
sixteen linear terms. Reducing each monomial over Z and summing absolute
multiplicities bounds one product's contribution to any coefficient
by 257 × 5 = 1,285 (x and y separately). Thus even at the caps the
reduced residual including the range-checked carry is bounded by
`6·1285 + 16 + 1 + 8192 < p`. Its vanishing mod p implies integer
vanishing, hence the correct binary field equation mod 2. The generator
must check this bound at its actual maximum fan-in.

## Sizing decision

Run the witness generator on the real Case A fixture and synthetic
maximum. Count source slots by provenance, all arithmetic nodes including
splits, their fan-in histogram, constants, additive receives, wiring rows,
range rows, hashes, input bits and path padding. Include the independent
bytecode opening. Fixed and late columns share row indices with main.
For worst-case rows U, choose n25 exactly when
`100 U ≤ 85 · 2^19`. Otherwise choose n26 with b0 = 4 and require
`U ≤ 2^20`. The old estimate of 496,749 rows (94.7%) fails the first
test. Stop on an n26 RSS over 4.5 GB, a bridge outside ADAPTER_N24 or
a Stage B proof of 40,000 bytes or more.

### Generator measurement (2C.2 and 2C.5)

**n26, b0 = 4.** `python3 scripts/track2_sizing.py` runs the Rust witness
generator with the checked-in execution and both bytecode claims.
`witness::tests::case_a_witness_size` prints the joint (products, linear
terms) histogram. `leanvm::tests::case_a_materialized` generates both
64-column base tables and compares every fixed cell across the runs. Every query
has its own path regardless of sharing in the serialized proof.
The synthetic run populates all sibling slots, selects distinct leaves
and recomputes the same arithmetic graph with dense source bits.
It exercises capacity and need not satisfy the terminal checks.

| Emitted item | Case A | Synthetic maximum |
|---|---:|---:|
| Arithmetic nodes | 88,523 | 88,523 |
| Constants | 162 | 162 |
| Product contributions | 298,631 | 298,631 |
| Additive receives | 114,917 | 114,917 |
| Wiring and equality rows | 103,407 | 103,407 |
| Expanded paths | 280 | 280 |
| Source rows | 24,872 | 24,872 |
| Arithmetic rows | 648,974 | 648,974 |
| Range rows | 8,192 | 8,192 |
| Hash, statement and routing rows | 184,600 | 184,600 |
| Total occupied rows | 970,045 | 970,045 |

The maximum is 185.02% of 2^19 and 92.51% of 2^20. The earlier
786,482-row schedule used eight edges per row and counted hash states.
The materialized circuit routes four contributions per row, each with
two operands and a node weight, and includes the byte-level connections
between hashes, scalar limbs and queries. The largest
operand count is 26 (six products and fourteen additive inputs).
`no_wrap_at_full_fan_in` exercises both this case and six products
with sixteen additive inputs. It derives the 257 and 5 bounds by
reducing every monomial pair and verifies the signed integer lift.

The independent opening is `crates/leanvm-verifier/fixtures/case_a.opening`,
SHA-256 `58c57811746993b0f75327d595f8ff3d861cf146504bc167bec7d38d40e7c102`.
It begins with the canonical root
`f188f61573aef1220f3d54f0cde3efd6d48915799f8c6e3be7f1bf2fa11259a3`,
then 135,320 bytes of binary WHIR proof. To reproduce, set
`TRACK2_OPENING` to an absolute output path and run
`cargo test --release -p starkryoshka-leanvm-verifier --features witness,test-vectors --lib generate_guest_opening -- --ignored`.
The generator verifies the opening against the two claims before writing.

The second aggregate uses different blob inputs with the same patched
`521e2b2` guest, bytecode and IV. The release test
`second_aggregate_has_registered_wiring` verifies it natively, records a
new graph from its own proof and two-claim opening and commits that fixed
table with the n26 WHIR setup. It compares all 32 root bytes and the first
cell with `case_a.key`. To regenerate its opening, use the command above
with `TRACK2_SECOND=1` and a separate `TRACK2_OPENING` output path.

| Additional file in `crates/leanvm-verifier/fixtures` | SHA-256 |
|---|---|
| `case_a_second.proof` | `79425e99eb42a40debb601af84843f93cd4327ad01992388838ff20e04b3469d` |
| `case_a_second.claims` | `6e8aa5051b83f82ab8cf93d52e1bacc7404952b25bc7b4073d4bc76754d34818` |
| `case_a_second.opening` | `070cc9a64b8fb780e27731f29856086eedeff9988a5b5707ecfc56fee66a30a0` |

### Row constraints and wiring

The fixed instruction stream has 16 addresses, 16 signed read counts,
eight parameters and 24 flags per row. Each emitted memory value has
a unique nonzero address. The main bus checks a value against every
read at that address. Address zero serves the 13-bit carry table. Its
multiplicities are fixed in main. The second bus uses separate address
ranges for evaluated operands and node weights. Both buses encode
`γ + β·value + β^192·address`, with fresh coins on the second bus.
The first bus has 24 slots per row and the second has 14. Each stores
one fraction per pair and one running sum, starting at zero and ending
at the zero extension beyond the final row.

Each source row holds one 64-bit limb. Each arithmetic row holds 24
output bits and 24 biased carries. K nodes have three chunks, with eight
high bits and eight corresponding carries constrained to zero after
removing the bias. E nodes have eight chunks. Late-1 columns 0–2 hold
the first bus sum, 3–5 the batched polynomial residual, 6–8 the current
node weight, and 9–14 the partial output and carry evaluations. Columns
15–50 hold the paired fractions. On wiring rows these columns instead
receive four triples of operands and weights, authenticated by late-2.
The final row of each node sends its evaluated output and its weight
with the exact fixed fan-out. A linear contribution requires a right
operand of one. Equality instructions get both operands and compare them.
The residual subtracts the quotient evaluation once at the first row.

Byte-valued memory cells connect the scalar limbs to 48-bit sponge
packing, challenge extraction, the canonical big-endian digests, and
the Merkle leaf image. Full Poseidon2 permutations use the generic
machine's three-row round equations. Path directions use the same bits
as the arithmetic query positions. The Keccak rows constrain parity,
theta, rotation and chi with iota. Subtraction with a final borrow
enforces strict byte order of claims. The recomputed statement feeds
both the execution sponge and the four I-6 public words.

The four-table zerocheck groups have disjoint ranges of powers of α.
Within a group, disjoint instructions may reuse powers. The largest
row degree is eight, including the fixed selector for a seventh power.
The registered table binds all selector values, constant cells, source
positions and padding independently of the supplied proof.

## Case A registration and replay

The following values identify the patched leanVM guest and the golden
aggregate in `crates/leanvm-verifier/fixtures`.

| Registration input | Hexadecimal bytes |
|---|---|
| Guest IV | `4a1bba0c3b89d025326ab28886da61f1f008e9db0b83abfc05037ce18ff6eed8` |
| Guest root | `f188f61573aef1220f3d54f0cde3efd6d48915799f8c6e3be7f1bf2fa11259a3` |
| Wiring root | `c18d707aee581c8c84940914abd535b76a0695628f2880dfd68a0040480b982f` |
| Wiring first cell | `0000000000000001` |
| Inner vk | `1959e63eca1e4db4d6eae324e25d0e1b36e69a98c8f0f53e2d21c857d93dd089` |
| Public values hash | `1f361583026c54ed31c33c355b5ad703fff5d50c6381a5bb0a2cd4b3cd807206` |

In `crates/stage-b-rvm/fixtures`, the 104 bytes of `case_a.key` hold
the last four rows of the table in order. Replay pins these independently
and recomputes vk from the guest and the policy. `case_a.json` lists
the three program digests in registration order, the inner vk, the public
values hash and the final chain key V. `case_a.statement` is the zkVM id
byte 3 followed by V and the public values hash.

**One governance `addChain` per distinct guest.** The generic n24 machine
runs a guest-specific program. `crates/rvm/src/recursion/late.rs::bridge`
compiles the trusted inner key and its I-5 step into constants and fixes
the wiring root and first cell for the base opening. Changing guest IV,
bytecode root or policy changes the key and program chain. Governance
must append that chain before registering the guest. Varying claims for
the same admitted guest and shape reuses its chain and L1 verifier.

The bridge uses 30,731 of 262,144 rows and 18,048 of 32,768 cells.
During generation its blank and populated circuits must produce the
same program digest. Each subsequent proof is verified before the next
layer starts. The pipeline checks the exact n20 layout, the frozen n19
key, the three I-5 steps and preservation of the public values hash.

| Layer | Verified proof bytes |
|---|---:|
| Dedicated leanVM n26 | 526,996 |
| Bridge n24 | 220,424 |
| Shrink n20 | 118,248 |
| Core n19 | 86,784 |
| Stage B n18 | **39,680** |

The serial n26 generation test took 1,834 seconds including guest
reconstruction. The RSS guard sampled a peak of 3.50 GiB for that
process. The four outer proofs took 403 seconds with a 1.06 GiB peak.
The guard samples once per second. Build the test executable first so
the 4.5 GiB proving limit applies to the standalone test.
The SHA-256 of the final proof is
`149a6477cc682a98fb21ce16c63791a55bca9d04b3fe8a03f4a072b27e242727`.

Foundry measured **6,315,506 gas** for the cold Osaka transaction
through `registry/v2` and the [pinned core](l1-backbone-interface.md).
This includes 5,659,970 execution gas, 634,536 calldata gas and 21,000
base gas. The EIP-7623 floor is 1,607,340. The test cools the registry
storage, Main and all three satellites, then warms the registry account
as the transaction target. Registration and the three negative calls
are outside the timed call. Both the wrong key and wrong chain index
have registry entries, so those cases exercise proof verification.

The golden AIR test checks every row. For 64 single-bit changes in
deferred, shape and execution scalars, the parity test sends the changed
proof bytes to the native oracle and changes the corresponding committed
source bit with the rest of the witness held fixed. It evaluates the
affected AIR row directly, bypassing host admission. An additional 13
changes exercise individual hash, arithmetic, lookup and public rows.

`rewitnessed_oracle_parity` separately changes 256 different extension
elements across 16 execution leaves at the last WHIR level. These bytes
come from the back cursor and leave the absorbed messages unchanged.
Each case checks the exact transport edit against the native oracle,
re-lifts every dependent node and carry, updates all 443 Q* coefficients
by weighted differences, and recompiles main, including paths and range
multiplicities. Fixed must compare equal. The test reruns both late row
builders wherever inputs changed and propagates prefix corrections through
every intervening row. It checks the first mutation against a clean Q*
and both complete late tables. The AIR scan covers affected rows, their
predecessors and endpoints. In each skipped interval a constant change
to a running sum cancels from its transition. Each case must fail exactly
one folded equality and one path-root equality, with both buses balanced.
The golden scan separately evaluates all 2^20 rows.

### Reproduction

Run the two generation tests in order with a fresh, absolute
`TRACK2_OUTPUT` directory. Use a release build, one thread, and separate
processes. The first test reconstructs the guest root, both bytecode
claims and their opening, compiles the fixed table, then proves and
verifies n26. The second reads those files and exports the rest of the
chain. Unset `TRACK2_OUTPUT` for normal replay and qualification.

```sh
export CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1 RUST_TEST_THREADS=1
export TRACK2_OUTPUT="$PWD/.context/tmp/track2"
mkdir -p "$TRACK2_OUTPUT"
cargo test --release -p starkryoshka-rvm --all-features --lib --no-run \
  --message-format=json > "$TRACK2_OUTPUT/build.jsonl"
binary=$(python3 -c 'import json, sys
paths = [m["executable"] for m in map(json.loads, sys.stdin) if m.get("executable")]
assert len(paths) == 1
print(paths[0])' < "$TRACK2_OUTPUT/build.jsonl")
LIMIT_GB=4.5 python3 scripts/rss_guard.py "$binary" --ignored --exact \
  leanvm::tests::production_n26 --test-threads=1 --nocapture
cargo test --release -p starkryoshka-stage-b-rvm --features prover --lib \
  tests::track2::production_case_a -- --ignored --exact --nocapture
unset TRACK2_OUTPUT
cargo test --release -p starkryoshka-stage-b-rvm --features prover --lib \
  tests::track2::case_a_chain_verifies -- --exact
forge test --root tarn/stage-b-rvm --match-test test_case_a_verifyFor_cold_osaka -vv
```

`make ci` includes the real and synthetic sizing tests, the full n26
row scan, the native oracle comparison, proof replay and the Foundry
test. `make qualify` regenerates the four outer proofs from the verified
n26 fixture and compares their bytes. Generating n26 from the guest
remains a separate, longer run.

## Historical operation counts

`crates/leanvm-verifier` with the `count` feature counts one Case A
reduction (`AggregateProof::reduce`): the statement digest, the execution
proof and the raised bytecode claim. The bytecode claims themselves are not
checked. The test pins every number in this section:

```sh
cargo test -p starkryoshka-leanvm-verifier --release --features count,test-vectors --test count -- --nocapture
```

K is GF(2^64) and E = K[y]/(y³+y+1). An inversion, and a product by a
tabulated factor, count as one operation.

| Operation | setup | bus | tables | keccak | ring switch | opening | **total** |
|---|---:|---:|---:|---:|---:|---:|---:|
| E·E | 419 | 10,674 | 1,285 | 52,503 | 1,096 | 11,636 | **77,613** |
| E·K | 0 | 0 | 0 | 2,701 | 0 | 2,151 | **4,852** |
| E² | 119 | 56 | 0 | 12 | 1,312 | 1,152 | **2,651** |
| E+E | 322 | 16,700 | 930 | 100,850 | 1,032 | 21,466 | **141,300** |
| K·K / K² / K⁻¹ / K+K | | | | | | 4,450 / 2,098 / 48 / 3,673 | |
| Poseidon2, sponge | 18 | 302 | 137 | 734 | 8 | 77 | **1,276** |
| Poseidon2, Merkle node / leaf | | | | | | 1,909 / 886 | **2,795** |
| Keccak-f | 13 | | | | | | **13** |
| challenges squeezed / scalars observed | 24 / 11 | 148 / 580 | 19 / 255 | 285 / 1,313 | 16 / 0 | 82 / 87 | **574 / 2,246** |
| leaf words / leaves / siblings | | | | | | 7,088 / 129 / 1,784 | |
| query bits / work checks (bits) | | | | | | 2,577 / 4 (68) | |
| **committed nodes** | 5 | 1,503 | 552 | 26,739 | 1,726 | 13,512 | **44,037** |

**Committed nodes** come from the counters' value dataflow. Additions and
squares are F2-linear, so a circuit carries them as linear forms of bits it
has already committed. A value must be committed when a product, square or
inversion uses it as an operand while it is still such a form. Of the
44,037 nodes, 40,062 are in E and 3,975 in K.

**Keccak-f.** The statement digest takes 12 permutations: the leanXMSS list
(3), the leanSPHINCS list (1), the DA digest (2, one of which hashes a
constant label) and the final digest (6). One more in `build_layout` has a
constant input. So 11 depend on the statement. The review's estimate was
about 7.

## Shrink row count

Each count is measured: the shrink circuit of a key, completed at 2^14 rows
(`used_rows`), with the example `Counter` AIR, whose own constraints cost
almost nothing.

| Inner proof | Rows of 16,384 | Fits `SHRINK_N20` blocks |
|---|---:|---|
| generic adapter n24 (the fixture chain) | 14,125 | yes (sized for it) |
| `Counter` n24 | 12,667 | yes |
| `Counter` n25, 4 rounds q[46,34,27,22] | 11,890 | no: transcript 311 > 264 |
| `Counter` n25, 5 rounds q[46,33,27,22,19] | 12,201 | no: ext folds 102 > 96, equality 364 > 352 |

The n25 rows were measured with an uncommitted schedule (`(true, 19)`,
`MAX_ROW_LOG = 19`). The 4-round schedule's final polynomial doubles to
2^9, which overflows the transcript block. A fifth round fixes that but
overflows the fold and equality blocks. Neither can change: `SHRINK_N20` is
part of `Key::CORE_SHRINK`.

The **I-7 bridge** verifies both dual openings in the generic n24
program. The [Case A measurements](#case-a-registration-and-replay)
use that verifier. The earlier counter example established the route.
`a_dedicated_air_bridges_through_a_generic_adapter` runs this path to
`Key::CORE_SHRINK`, and `pipeline_from_a_dedicated_air` proves a dedicated
n24 chain in production. That gives a Stage B proof of 39,776 bytes, under
40,000.

## Soundness budget

These are design bounds in the same algebraic and random-oracle model
as I-4. The execution proof's own error is separate. The bytecode
opening is part of the new link. Let F = p³, B = 2^192, h = n − 6,
H = 2^h, T = 24H + 9, and N ≤ H the number of arithmetic nodes.
For a w-bit Goldilocks work check use the exact inflation
`I(w) = 1 + (2^w − 1)/p` over the ideal 2^-w probability.

| Component | Upper bound or profile |
|---|---|
| n25 dual WHIR, twice | b0 = 5, folds [4,4,4,4], shrink [2,2,2,1], q [46,34,27,22], work [24,24,22,20] |
| n26 dual WHIR, twice | b0 = 4, folds [4,4,4,4,4], shrink [2,2,2,2,1], q [58,39,30,24,21], work [24,24,22,20,20] |
| Main to late-1 | 2·192·T / F for the β-power-192 tuples, rational identity and poles |
| Late-1 to late-2 | 2·192·T / F for the independent β′,γ′ check |
| Q* | (N − 1 + 130) / F for ρ batching then total degree 126 + 4 at (z,w) |
| Equality at (z,w) | 79·(63 + 2) / F for the recorded equality pairs, including the inverse check |
| Constraint batch and zerocheck | (4096 + h + 8h) / F, cap 4096 constraints |
| Opening batch and two terminal checks | (512 + 2(q_last + 2·residual_log + 128)) / F |
| Bytecode | ε_bc below, including the two-claim batch |

For each outer PCS use the exact WHIR JBR union with m = 6 and batch
size two, including list, fold, OOD, shift and final terms. The bound
is `ε_link = I(24) · (2 ε_PCS + Σ AIR terms) + ε_bc`. Conservatively
substitute H for N. A nonzero reduced remainder survives batching only
at a root of a degree ≤ N − 1 polynomial. Once Q* is fixed, a false
identity has a nonzero polynomial of total degree ≤ 130. The second
test depends on the commitment order above. Equality instructions compare
two evaluated words outside that residual. If the words differ, their
bit-polynomial difference has bidegree at most (63,2). Both words are
fixed in main. Union-bound all 79 pairs at the same random point, with
no independence requirement. The recorder counts native predicates at
`require` separately from recorded pairs and asserts agreement. The Rust
sizing test pins 79 for this shape.

### Bytecode opening

Authenticate both claims at R_bc with one separate binary WHIR session.
Bind the guest key, both points and both values before sampling their
linear combination. Use the Case A novel basis and 64 initial lanes.
The execution proof keeps the upstream query counts [56,32,23,18].
The **new** opening uses [66,38,26,21] and 17 work bits at each level.
On 23 variables the folds [6,4,4,4] give dimensions d = [23,17,13,9],
inverse rate logs b = [4,7,10,13], leaving five variables. At each
level set r = 2^-b, a = 4.5, L = a/√r, u = (9/8)√r. Use the
`ExplicitBounds` linear error J(r,D) with m = 4 over B. Charge

```text
ε_bc ≤ 128/B + Σ_i [
    L_i² d_i / (2B)
  + Σ_{s=1..k_i} (3 L_i / B + J(r_i, 2^(d_i−s)))
  + I(17) · 2^-17 (u_i^q_i + 4096·128/B) ]
```

The list-pair term uses multilinear OOD degree d and covers the initial
fixed root too. 4096 bounds every list and 128 bounds each shift batch
degree. The first 128/B covers the linear combination and degree-two
tail sumcheck. The resulting opening budget is 137.471 bits. As in I-4,
Merkle binding and Fiat–Shamir are assumptions. Neither hashing costs
nor honest-prover rejection probabilities count as algebraic error.

### Five-layer union

Add probabilities exactly before converting to bits. The generic n24
layer occurs once, as the bridge.

```text
ε_chain = ε_link + ε_bridge24 + ε_shrink20 + ε_core19 + ε_StageB18
```

| Layer or sum | n25 route (bits) | n26 route (bits) |
|---|---:|---:|
| leanVM AIR including bytecode opening | 132.462 | 131.964 |
| bridge n24 | 133.032 | 133.032 |
| shrink n20 | 133.681 | 133.681 |
| core n19 | 132.378 | 132.378 |
| Stage B n18 | 129.086 | 129.086 |
| **Union** | **128.702** | **128.659** |

Both profiles meet the requested 128-bit link floor and the existing
I-4 admission thresholds of 131 bits per added layer and 128.5 bits
composed. The measured height selects the CI profile. These figures
depend on enforcing the stated caps and schedules in the verifier.

### Separate execution accounting

The execution row in `soundcalc_wrapper.track2` uses
[leanVM revision 521e2b2](https://github.com/leanEthereum/leanVM/tree/521e2b2),
as ported in `crates/leanvm-verifier/src/whir.rs` (`WHIR_QUERIES`,
`derive_config`, `QUERY_GRINDING_BITS`) and `transcript.rs`
(`SECURITY_BITS`). The upstream 128-bit target is per verifier message.
It does not supply a 128-bit union bound.

For the admitted 23-variable execution stack, use the same conditional
binary WHIR model as above with **[56,32,23,18]** draws and **17** work
bits at each level. Assume that the explicit proximity and list bounds
apply to this additive encoding, with the stated OOD and shift model,
and assume the upstream non-PCS degree envelope. Charge at most 574
messages (the entire squeeze count pinned in `tests/count.rs`, including
PCS draws) at 2^(23+2)/B each, 512/B for the stacked claim cap, and
128/B for the tail. Concretely, ε_exec replaces 128/B in the ε_bc
formula with (574·2^25 + 512 + 128)/B and replaces the query counts.
The bytecode opening stays in the wrapper exactly once.

| Accounting | Bits |
|---|---:|
| Five-layer wrapper, I-4 gate | 128.659 |
| Execution ε_exec, conditional | 119.397 |
| ε_chain + ε_exec, conditional | 119.395 |

The first execution query term alone includes (9/32)^56 · I(17) / 2^17.
This conservative model cannot certify 128 bits end to end. It neither
changes wrapper admission nor establishes the actual error of upstream
leanVM. The combined figure assumes the same random-oracle and binding
conditions as the separate rows.
