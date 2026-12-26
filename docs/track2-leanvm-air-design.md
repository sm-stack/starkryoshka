# Track 2: dedicated leanVM AIR, counted design note

Review ruling R2: Track 2 is a dedicated leanVM AIR shrunk by the RVM. This
note counts its cost before any circuit is written. The operation counts are
measured on the real Case A proof. The cell costs are a model, and every
constant of the model is stated below.

## Decision

| Question | Answer |
|---|---|
| Trace height | **n25** (2^19 rows × 64). Modelled at **496,749 rows**, 94.7% of 2^19. n24 would need 1.9× its 262,144 rows. |
| Route to the core | **I-7 bridge.** An n25 proof does not fit the frozen `Layout::SHRINK_N20` blocks, under either schedule tried (measured). A generic n24 program verifies it instead, and that program's proof takes the generic path. |
| `SHRINK_N20` | Direct shrink, measured with a minimal n25 AIR: 11,890 rows (4 rounds) or 12,201 rows (5 rounds) of 16,384. The total fits, but one block overflows in each: transcript 311 > 264 (4 rounds); ext folds 102 > 96 and equality 364 > 352 (5 rounds). |
| Soundness | n25 PCS term **2^-133.51**, AIR algebra term **2^-159.83**, both ≤ 2^-131. Track 2 wrapper **128.758 bits** (≥ 128.5). |
| Chain (I-5) | `[leanVM AIR, bridge n24, shrink n20]`, depth 3 |

## Measured operation counts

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

**Poseidon2.** 4,071 permutations. With the bytecode opening below this
becomes 6,943. That agrees with the independent M4 dataflow estimate of
6,952.

## Blocks and their cells

A row has 64 cells and 24 lookup terms. A block costs the larger of
cells / 64 and lookups / 24 rows. `scripts/track2_sizing.py` holds the model.

### GF(2^64) arithmetic, lifted

A K value is committed as its 64 coefficient bits `c_i ∈ {0,1}`, read as an
integer polynomial `C(x) = Σ c_i x^i`. A node `N = Σ_j A_j B_j + L` (a fused
sum of products plus a linear form) is correct when, over `Z[x, y]`,

```text
Σ_j A_j · B_j + L = C + Q_m · m(x) + Q_n · n(y) + 2R
m(x) = x^64 + x^4 + x^3 + x + 1,   n(y) = y^3 + y + 1
```

Here `C` holds the result bits (192 for E) and `R` the carries (192
coefficients, range-checked to 10 bits with a LogUp table). The quotients
`Q_m` and `Q_n` do not need range checks. The identity is checked in F_p at a
random point `(z, w)`, after a random combination `ρ` over all nodes. So one
batched quotient `Σ ρ^k Q_k`, committed late, replaces the per-node
quotients, which would take 443 cells per E node.

Sketch of why this is sound. Both sides have small integer coefficients
except the quotients. Reducing by the monic `n` and then `m` over `Z` leaves
a remainder of degree below (64, 3) whose coefficients are below `p`. If the
F_p identity holds, that remainder is zero mod `p`, hence zero over `Z`. So
`ΣA_jB_j + L ≡ C` mod `(2, m, n)`, which is the product in E.

| Node | cells | lookups | rows |
|---|---:|---:|---:|
| E (bits + carries) | 384 | 192 | **8** (lookup-bound) |
| K | 128 | 64 | **2.67** |

The products' operands reach a node over the bus: two receives and one
contribution per product, 3 lookups each.

### Bit decomposition of inputs

- Observed scalars (E) take 192 bits, 3 rows each.
- Leaf words (K) take 64 bits, 1 row each.
- A challenge is six sponge lanes truncated to 32 bits. Its 192 bits are the
  low halves of the lanes. The high halves add 192 cells: 6 rows in all. The
  sponge skips a lane equal to `p − 1`. The circuit constrains lanes to differ
  from it instead. With 3,936 lanes per proof, that loses completeness with
  probability about 2^-52.
- Packing words into 48-bit Poseidon2 lanes is linear in the bits and costs
  no cells.

### Poseidon2

This is the RVM's 3-row chip. Merkle nodes add an 8-cell multiplexer for the
child order.

### Keccak-f statement permutations

Bits throughout. Per round: the 320 column parities (degree-5 XOR), the 1,600
θ outputs and the 1,600 χ outputs, which keep every constraint at degree 8 or
less. That is 24 × 3,520 cells = **1,320 rows** per permutation.

### Batched binary-WHIR opening of the bytecode claims

The reduction leaves two claims on the fixed 2^23-word bytecode: the raised
one and the deferred one. A circuit batches them into one WHIR opening of
the bytecode's fixed commitment at rate 2^-4. This opening has the shape of
the stacked opening the counters measured: 23 variables (2^23 words), 64
lanes, folds 6/4/4/4, queries 56/32/23/18. Its leaf words, 3,584 + 3,504 =
7,088, match the measurement. So it is charged the measured "opening" phase.

### Rows

Output of `python3 scripts/track2_sizing.py`:

| Block | execution | bytecode opening | Total |
|---|---:|---:|---:|
| E nodes | 320,496 | 76,296 | 396,792 |
| K nodes | 10,600 | 10,600 | 21,200 |
| inputs | 17,270 | 7,841 | 25,111 |
| operand links | 11,464 | 2,692 | 14,156 |
| Poseidon2 | 12,213 | 8,616 | 20,829 |
| Keccak-f | 17,160 | 0 | 17,160 |
| Merkle muxes | 239 | 239 | 477 |
| range table | | | 1,024 |
| **total** | | | **496,749** |

**n24 vs n25.** 496,749 rows is 1.895 × 2^18 and 0.947 × 2^19. n25 it is,
with 27,539 rows (5.3%) spare. If the margin is needed: nodes of at most two
products have carries of 8 bits, and range-checking two carries per lookup
against a 16-bit table cuts an E node to 6 rows. That saves 99,198 rows for a
65,536-row table, a net gain of 33,662 rows.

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

The leanVM AIR's evaluation adds what the generic AIR adds over `Counter`
(+1,458 rows at n24), so a direct shrink is ruled out. The **I-7 bridge**
verifies the n25 proof in a generic n24 program instead. That program is about
14,000 rows of its 262,144, so it fits easily. Its proof is an ordinary
adapter proof for `SHRINK_N20`.
`a_dedicated_air_bridges_through_a_generic_adapter` runs this path to
`Key::CORE_SHRINK`, and `pipeline_from_a_dedicated_air` proves a dedicated
n24 chain in production. That gives a Stage B proof of 39,776 bytes, under
40,000.

## Soundness budget

The two new terms, computed with `soundcalc` (`rvm.analyze_rvm_layer` on an
n25 profile plus the dedicated-AIR terms):

| Term | Bits | Composition |
|---|---:|---|
| A: n25 PCS and work, b0 = 5, folds [4;4], q[46,34,27,22], work [24,24,22,20] | **133.507** | the queries match each round's n24 error |
| B: dedicated AIR algebra | **159.83** | LogUp with 192-degree bit tuples 2^-159.8; lifted identities (130 + 57,549 nodes)/\|F\| 2^-176.2; zerocheck with up to 532 constraints 2^-182.5 |
| **Track 2 wrapper** = current wrapper (128.813) + A + B | **128.758** | the bridge is the n24 layer already in the wrapper |

The quaternary trees need an even height, so b0 must be odd at n25. b0 = 3
would need many more queries. b0 = 5 means a 2^30-element codeword, four
times n24's, at an estimated 5–6 GB peak. That is an estimate, not a
measurement.

## Prerequisites before writing the AIR

1. **Late columns.** The evaluations at `(z, w)` and the batched quotient
   depend on challenges drawn after `main`. They need AIR-defined columns in
   a late table. The `aux` table has 25 unused columns, but the identity also
   needs a lookup over late values, so it takes a second late round. This is
   a proof-system extension for dedicated keys only. Generic keys and
   `Key::CORE_SHRINK` would not change.
2. **Wide tuples.** Bit fingerprints need β powers up to 192. The `Air`
   trait receives 8 and must derive the rest.
3. **n25 policy.** The schedule above, `MAX_ROW_LOG = 19`, and its soundcalc
   entry.
4. **Statement mapping.** The leanVM claims and IV must map to I-1:
   `program_vkey` comes from the guest's IV, and `public_values_hash` must
   commit to the claims, the DA root and the deferred claim. The 11
   statement-dependent Keccak-f permutations bind these.

## What is measured and what is modelled

- **Measured:** every operation count, the node dataflow, the Keccak and
  Poseidon2 counts, the bytecode opening's shape, all shrink row counts and
  block fits, and the dedicated n24 pipeline.
- **Modelled:** the cells per node, Keccak round, input and link; the
  bytecode opening as a copy of the measured opening phase; the cost of the
  leanVM AIR's evaluation in the bridge; the n25 RAM.
- **The node count is the key risk.** It counts distinct values, so a
  circuit that recomputed shared values would commit more of them. Each 1,000
  extra E nodes cost 8,000 rows against the 27,539 spare.
