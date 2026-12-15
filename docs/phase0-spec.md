# Phase 0 · starkryoshka

The wrapper proves on Ethereum L1 that a selected zkVM verifier accepts an inner
STARK for a specific guest key and public-values hash. The inner proof is a
witness. The outer system uses multilinear GKR, sumcheck, LogUp-GKR and WHIR
over `Proth191_3`. The first L1 hash suite is full 32-byte Keccak-256.

This document specifies the design. Task 1 supplies type boundaries, an ABI
and build checks. The [Task 2 calculator](../soundcalc/README.md)
checks candidate schedules under explicit circuit budgets. The [field crate](../crates/field/src/lib.rs)
implements the arithmetic and transforms. The [security invariants](security-invariants.md)
apply before any production security claim.

## Field and domains

Let $F = \mathbb F_p$ with $p = 3 \cdot 2^{189} + 1$. The table uses hexadecimal
words in most-significant-first order except for the explicit limb array.

| Quantity | Value |
| --- | --- |
| Modulus | `0x6000000000000000_0000000000000000_0000000000000001` |
| Rust limbs, least significant first | `[1, 0, 0x6000_0000_0000_0000]` (3 × u64) |
| Bit length / spare capacity | 191 bits / 1 bit |
| Two-adicity $v_2(p-1)$ | 189 |
| Montgomery factor $-p^{-1} \bmod 2^{64}$ | `0xffff_ffff_ffff_ffff` (−1, since the low limb is 1) |
| $R = 2^{192} \bmod p$ | `0x3fffffffffffffff_ffffffffffffffff_fffffffffffffffe` |
| $R^2 \bmod p$ | `0x3555555555555555_5555555555555555_555555555555555d` |

**Primality and generators.** Proth's theorem applies because 3 is odd and
$3 < 2^{189}$. The certificate $a=5$ satisfies $5^{(p-1)/2} \equiv -1 \pmod p$.
Direct modular exponentiation gives $5^{2^{188}}=-1$ in $F$, so 5 has exact
order $2^{189}$. The smallest primitive root is $g=10$. Its powers at
$(p-1)/2$ and $(p-1)/3$ both differ from 1, which tests every prime divisor
of $p-1$. Each smaller positive candidate fails at least one test.

**Single-shift coset.** For $0 \le k \le 189$, set $\omega_k = 5^{2^{189-k}}$ and
$H_k = \langle \omega_k \rangle$. Use the coset $2H_k$ in increasing exponent
order for the shifted evaluation domain. Since $2^{(p-1)/2}=1$,
$2^{(p-1)/4}=-1$ and $2^{(p-1)/3}\ne 1$ in $F$, the order of 2 is exactly
$3\cdot 2^{188}$. Thus $2 \notin H_{189}$ and $2H_k$ misses every power-of-two
subgroup. Squaring preserves the order's factor of 3. After $s$ successive
squarings the induced shift is $2^{2^s}$.

**Root indexing.** For log size 32 the canonical root is
`0x34b45ced50a7b28140953a30a7c61cea9de7916551145354`.
The alternative $5^{(p-1)/2^{32}}$ is its cube,
`0x3dfea3c8447832cc50fdb606780e24f7d77c485f614dcef9`.
Both have order $2^{32}$. The cubed root maps index $i$ to $3i \bmod 2^{32}$,
so substituting it would change the evaluation order and Merkle commitments.

## Statement and protocol boundaries

The ABI is `verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes proof)`
with selector `0xdbce17ff`. The Rust `PublicInputs` fields map in order to
the first three arguments. Encode the ID in one byte (0 ZisK, 1 SP1,
2 Airbender), followed by two opaque 32-byte strings. This gives a 65-byte
transcript statement independent of ABI word padding and Rust memory layout.
An assigned ID alone does not enable an adapter.

1. The host adapter describes the pinned inner verifier in `circuit-dsl`.
   Constrain verification success and equality to all three public inputs.
   Commit to the witness and fixed circuit data before deriving their challenges.
2. Represent each padded layer of $N=2^n$ values by its unique multilinear
   extension on $\{0,1\}^n$. GKR reduces output claims layer by layer.
   Sumcheck checks the round polynomials and reduces sums to evaluations.
   LogUp-GKR enforces lookup multiplicities through rational identities.
3. WHIR binds the remaining evaluations to committed polynomials. For initial
   log blowup $b_0$, $|D_0|=N2^{b_0}$ and the initial rate is $2^{-b_0}$.
   Authenticate queried leaves, check folds and out-of-domain samples, and
   verify the final low-degree claim. The parameter set fixes all schedules.
4. `wrapper-core` coordinates the same statement and checks in Rust as the
   Solidity/Yul verifier. The CLI and circuit construction run on the host.
   Field, transcript, Merkle, WHIR, GKR, wrapper core and common adapter types
   default to `no_std`. The Merkle verifier needs one caller-owned scratch
   slot per unique leaf. The `alloc` feature adds tree construction and
   allocating verification helpers. The `prover` feature enables `std` and
   nonce search through WHIR's transcript dependency.

## Dual wrap mode

The verifier pins a mode for each parameter set. The 65-byte public statement
and external ABI stay unchanged. A proof cannot downgrade a private circuit.

| Mode byte | Policy | Intended use |
| --- | --- | --- |
| `00` (`NonZk`) | No wrapper hiding claim | Public validity or an already hiding inner proof, e.g. a suitably configured RISC Zero succinct proof or Airbender ZK compression exit |
| `01` (`Zk`) | Private inner proof, target statistical distance at most $2^{-128}$ | Non-hiding inputs such as ZisK `vadcop_final` or SP1 `shrink` |

Confirm the inner verifier and privacy configuration for each adapter. Reject
other mode bytes. The Phase 1B foundation provides binding, sizing and entropy
checks. Private proving requires the [release gates](security-invariants.md#zero-knowledge).

Let `base` be the trusted 32-byte digest of the versioned circuit, adapter,
schedule, labels, tree identifiers, masking basis and budget. Using the
framing below, compute
`param_digest = H(Init, [ASCII "starkryoshka/params/v1", base, mode])`.
Initialize with the **seven** parts in the table, including the mode again.
The three-part and seven-part frames have different counts and protocol
strings. Use Rust `WrapMode::init` and Solidity `Transcript.initWithMode`.
The original six-part `init` (omitting mode) remains only for Phase 1A
primitive vectors. Never try that format as a fallback.

### Masked sumcheck

For each sumcheck over $\ell$ Boolean variables with individual degrees
$d_i\ge1$, draw independent uniform $a_{ij}\in F$ for $1\le j\le d_i$.
Use a fresh mask for each instance, including lookup reductions.

$$
g_i(X)=\sum_{j=1}^{d_i}a_{ij}(X^j-1/2),\qquad
g_{\rm mask}(X)=\sum_{i=1}^{\ell}g_i(X_i).
$$

Each $g_i(0)+g_i(1)=0$, so the Boolean sum of the mask is zero. Commit
to the mask coefficients with a hiding, binding commitment and absorb the
commitment with label `zk/mask` and the scheduled instance number. After the
witness and mask are fixed, draw $\rho_{\rm zk}\in F^*$ with label `zk/rho`
and the same number, retrying zero. Run sumcheck on
$f+\rho_{\rm zk}g_{\rm mask}$ with the original claimed sum. At round $i$
the added polynomial is
$\rho_{\rm zk}2^{\ell-i}(g_i(X)+\sum_{j<i}g_j(r_j))$.
The fresh coefficients span the $d_i$ free directions left by the endpoint
sum. Reserve $\sum_i d_i$ fresh dimensions separately per sumcheck.

At the terminal point authenticate the **combined** evaluation and enforce
the committed mask basis, degree bounds and zero-sum constraint. Do not
reveal a separate mask evaluation that unmasks a private claim. Include
all auxiliary openings in the joint analysis. The round argument alone
does not prove hiding of the terminal check or of commitments.

### WHIR witness blinding

Reserve $m$ independent random coordinates in the padded witness table
of size $N$. For $L$ live coordinates require $L+m\le N$. In the
`Zk` encoding use the Lagrange basis $\lambda_j$ on $H_n$ in the pinned
root order. Commit on the shifted domain to the degree-below-$N$ polynomial

$$
W'(X)=\sum_{j<L}w_j\lambda_j(X)+\sum_{j<m}b_j\lambda_{L+j}(X),
\qquad b_j\gets F\text{ independently and uniformly}.
$$

Unused table entries are zero. If WHIR works in coefficient order, first
apply the inverse NTT to this padded table. Translate multilinear claims
on table entries to coefficient claims with the transpose of the forward
NTT. Enforce the linkage and live-coordinate selectors in the circuit.
Do not open an unmasked private table entry. If padding is insufficient,
resize and rerun soundness, sizing and rank checks.

For a fixed challenge history a point $x$ contributes mask row
$(\lambda_L(x),\ldots,\lambda_{L+m-1}(x))$. Apply the same linear fold,
interpolation or multilinear evaluation map to witness and mask columns.
Even if the initial coset rows are independent, later folds may lose rank.
Charge each potentially independent scalar response to the conservative cap

$$
E=t_0 2^{k_0}+\sum_i s_{\mathrm{OOD},i}
 +\sum_{i>0} t_i 2^{k_i}
 +(d-1)\sum_i k_i+2^{n-\sum_i k_i}+c_{\rm piop}.
$$

The terms count initial coset elements, all OOD samples, later opened cosets,
WHIR fold messages at constraint degree $d$, the entire final polynomial,
and GKR / LogUp-GKR terminal claims. Count repeated draws even when they
share an opening. The public setup contributes no private coordinates.
Use $d=3$ and the provisional $c_{\rm piop}=64$ for the current schedules.

| Profile | Initial | OOD | Later | Fold messages | Final | Terminal | Minimum $m$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| n14 | 144 | 1 | 256 | 14 | 128 | 64 | 607 |
| n16 | 208 | 2 | 320 | 18 | 128 | 64 | 740 |
| n18 | 216 | 2 | 624 | 22 | 128 | 64 | 1,056 |
| n20 | 240 | 3 | 632 | 26 | 128 | 64 | 1,093 |

Require $m\ge E$ with $m$ measured **after** masking constraints. Equality
suffices for a full-row-rank mask map with exactly $E$ rows. Dependent rows
require the exact joint test in the [ZK gate](security-invariants.md#zero-knowledge).
Increasing the count alone cannot correct a deficient span. Any additional
private responses must be budgeted and checked before enabling the mode.

## Encoding and domain separation

Encode each field element as exactly **24 big-endian bytes** of its least
nonnegative residue, including leading zeros. Thus one is 23 zero bytes and
`01`. Reject values $\ge p$ even when the spare bit is clear. Keep Montgomery
values internal. Digests are exactly 32 bytes and never pass through a field
reduction for storage or equality.

`transcript` owns `Digest = [u8; 32]`, `Domain` and `Hasher`.
`Transcript<H>`, `MerkleTree<H>`, `MerkleMultiProof<H>`, `MerkleVerifier<H>`
and `WhirVerifier<H>` use the same $H$ within a stage. The verifier fixes
the suite. For the initial suite,
`H(tag, parts)` hashes the following concatenation with Ethereum Keccak-256.
All counts and lengths are unsigned big-endian 32-bit integers. Reject overflow.

```text
tag:u8 || count:u32 || (length_in_bytes:u32 || part_bytes)*
```

| Tag | Rust variant | Ordered parts |
| --- | --- | --- |
| `01` | `Init` | ASCII `starkryoshka/v1`, stage ID, suite ID, mode byte, parameter digest, setup root, public statement |
| `02` | `Absorb` | prior state, message label, round, message bytes |
| `03` | `Challenge` | prior state, challenge label, round, draw index, retry index |
| `04` | `Leaf` | tree ID, leaf index, canonical payload |
| `05` | `Node` | tree ID, parent depth, left digest, right digest |
| `06` | `Grind` | prior state, round, nonce |

Tags are hexadecimal. Stage, suite and tree IDs are one byte each. The
initial single-stage Keccak suite uses stage and suite zero. Use big-endian
`u32` for rounds, depths and draw/retry counters. Nonces and leaf indices
use 8-byte big-endian `u64`.
Leaf indices must be below $2^{32}$. Check part counts and sizes before hashing.
Freeze the base parameter registry including message order and domain sizes
with each parameter set.

### Transcript transitions

Start with the full `Init` digest. Each successful operation replaces the
state with its full digest. Labels are exact byte strings without terminators.
For `Absorb`, a vector of fields is one message of $24m$ bytes for $m$ fields
in order, with no inner lengths. An empty vector is one empty message.

- **Bytes and fields.** Start each call with draw index 0 and retry index 0.
  A byte challenge accepts all 32 bytes immediately. For a field challenge,
  read the first 24 bytes as big-endian and clear bit 191. If the result is
  $\ge p$ or fails the prescribed filter (e.g. OODS exclusion), increment
  only the retry index and hash again against the unchanged state. Reject
  counter overflow. Commit the accepted digest with its original high bit
  and all eight trailing bytes intact.
- **Grinding.** Compute `G = H(Grind, [state, round, nonce])`. Require
  $0 \le w \le 256$ and the first $w$ bits of $G$ zero, MSB first.
  Failure leaves the state unchanged. On success set `state = G` directly
  before drawing queries. There is no additional `Absorb`. An explicit
  zero-bit check still binds the nonce. A schedule omitting a grinding
  step sends no nonce and makes no transition.
- **Indices.** For a batch of $q$ draws ($q$ fits u32), use draw indices
  $0,\ldots,q-1$, retry 0, the same label and round, and the state from
  the preceding transition. Each draw accepts one digest and returns its
  first $k$ bits as an unsigned big-endian index, equivalently
  `shr(sub(256, k), digest)` in Yul. The sampler supports $0 \le k \le 64$.
  Width 0 still advances the state and returns zero. An empty batch leaves
  it unchanged. Draw **with replacement** and preserve order and
  multiplicities for WHIR. Sort and deduplicate only the indices used for
  Merkle authentication.

### Canonical Merkle openings

Use a complete binary tree of height $0 \le h \le 32$. Number each level
from zero, left to right. Leaves have depth $h$ and the root has depth 0.
The verifier derives a nonempty, strictly increasing list of leaf indices
below $2^h$. Supply exactly one canonical payload per distinct index in
that order, then the sibling stream of raw 32-byte digests. The schedule
fixes payload widths. No direction flags, indices or per-level counts are
needed on the wire.

1. Hash the opened leaves into an ascending queue of (position, digest) pairs.
2. At depth $d$, scan left to right. If the next two positions are an even
   $i$ and $i+1$, consume both children without reading a sibling. Otherwise
   consume one child $i$ and the next proof digest at position `i XOR 1`.
   The even position is always the left child.
3. Emit one parent per pair at position $\lfloor i/2\rfloor$ using
   `Node` with absolute parent depth $d-1$. Finish the level before
   processing any parent. Stop at depth 0 for a root or the pinned depth
   for a frontier. Reject missing or trailing siblings and partial bytes.
   Compare every remaining digest with its trusted entry in ascending order.

For example, opening leaves `[0, 1, 6]` at height 3 requires exactly
`(depth, position) = [(3, 7), (2, 1), (2, 2)]`. The
[Merkle vectors](../crates/merkle/src/tests.rs) and
[transcript vectors](../crates/transcript/src/tests.rs) pin Ethereum Keccak
outputs for Solidity parity.

## Setup frontier

For the binary tree of fixed setup data, number the root at depth 0.
Store level 9 in left-to-right order in a dedicated L1 data contract.
Concatenate the digests unchanged, with entry $j$ at payload offset $32j$.
The payload is $2^9=512$ nodes × 32 bytes = **16,384 B**, below EIP-170's
24,576 B limit. Verify the reconstructed root against the pinned setup root
and bind the deployed code hash and payload offset. For a tree of height
$h \ge 9$, leaf $i$ authenticates through $h-9$ siblings to frontier entry
$\lfloor i/2^{h-9}\rfloor$. For multiple leaves, omit exactly the sibling
stream that would authenticate the distinct touched frontier positions
through the top nine levels. This optimization applies only to fixed setup
data. Witness trees still authenticate to their transcript-bound roots.

## Milestones

- **Phase 1** runs a Goldilocks ($2^{64}-2^{32}+1$) arithmetic and Poseidon2
  mini-circuit at $N=2^{16}$. Check against native reference outputs and
  record proving time, peak memory, proof bytes, verifier time and L1 gas.
  Use the Apple M4 Pro (12 cores, 24 GB RAM) as the local baseline. Label
  test-only `fast` runs separately from production PoW (R0 26 bits, R1+ 24 bits).
- **Before Phase 2**, pin the ZisK `vadcop_final` version and parameters
  (Goldilocks, Poseidon2, univariate FRI). Inventory columns by type, FRI
  queries and path depths by round, and Poseidon2 calls for both transcript
  and authentication. Apply measured Phase 1 gate costs, include range
  checks, lookups and padding, and report per-layer widths and peak padded
  $N$. Proceed only with a documented fit at $2^{16}$ or $2^{17}$. Missing
  counts or a larger circuit block implementation until the design is resized
  and the security budget rechecked.
- **Future two-stage micro-wrap.** Stage A can instantiate $H$ with
  `Proth191_3` Poseidon2. Since $\gcd(5,p-1)=1$, $x\mapsto x^5$ permutes $F$.
  Specify and analyze its parameters, byte packing and full digest extraction
  separately. Stage B verifies Stage A against the same public statement
  with Keccak-256, targeting $N=2^{14}$ and $b_0\in\{10,12\}$. Bind the
  stage and suite IDs separately and evaluate the composed security bound.
