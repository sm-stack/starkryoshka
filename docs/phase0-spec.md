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
   log blowup $b_0$ and encoded dimension $N_{enc}$, $|D_0|=N_{enc}2^{b_0}$ and the initial rate is $2^{-b_0}$.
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

### Setup mode and wide-row layer fusion

The verifier fixes a second policy, `SetupMode`, independently of privacy.
Let `base` be the trusted 32-byte digest of the circuit, adapter, schedule,
labels, tree identifiers, column layout, mask offsets, basis and budget.
Use `SetupMode::param_digest` or Solidity `Transcript.paramDigest(base, mode, setupMode)`
to compute
`H(Init, [ASCII "starkryoshka/params/v2", base, mode, setupMode])`.
Each mode occupies its own one-byte part. Pass that digest to the seven-part
frame below, with the privacy byte repeated. Bind the public inputs, setup
root and witness root before any GKR challenge. The internal GKR and WHIR
sessions still use `WrapMode::init` with
`H(Init, [ASCII "starkryoshka/params/v1", sessionBase, mode])`.
The WHIR base independently binds the tree count. Never retry under another
policy, parameter version or the six-part Phase 1A primitive frame.

- **DirectEval (0)** sets `batchSize = 1`, setup root and frontier depth zero.
  Compute each structured $\Phi_{setup}$ at the actual reduction point and
  check it before accepting. For a 12-bit identity table,
  $\widetilde T(r)=\sum_{i=0}^{11}2^i r_i$. For a repeating block of
  $2^b$ Poseidon2 constants or selectors $c_j$, evaluate
  $\sum_{j<2^b} c_j\operatorname{eq}(r_{<b},j)$. Multiply by the high-bit
  block selector for a restricted repetition and sum disjoint blocks.
  Pin the constants, block boundaries and any exceptional rows.
- **CommittedTree (1)** sets `batchSize = 2` and pins the fixed root.
  Open setup at the same query indices, optionally pruning to level 9.
  This supports irregular fixed data. No proof byte selects the mode.

For **wide-row layer fusion**, pack column $c$ at indices $4096c+j$,
$0\le j<4096$, $0\le c<16$. A column opening appends four low-bit-first
Boolean column bits to the twelve row coordinates. GKR operates on 4096
rows with a 12-bit range table. One gate batch and lookup use 90 cubic
rounds. WHIR still uses $N_{total}=2^{16}$ logical entries. Reserve space
*inside* that total for masks and constrain all other padding. A full mask
column leaves fifteen data columns. The calculator's width-16 terminal
budget can also include directly evaluated fixed columns. The synthetic
[parity fixture](../crates/cli/src/unified.rs) uses three gate terminals,
a multiplicity column, and a mask block beginning at $15\cdot4096+3$.
It exercises the core protocol independently of the circuit DSL.

### Phase 1D-2 mini-circuit

The [DSL](../crates/circuit-dsl/src/lib.rs) proves one width-four Goldilocks
Poseidon2 permutation. For this circuit only, ID 0 selects the demonstration.
Decode each of the key and public-values hash as four big-endian canonical
Goldilocks words. The former is the initial state and the latter must equal
the final state. This demo makes no claim about a ZisK proof. A real
adapter must have its own circuit digest.

Apply the initial external matrix, four full rounds, 22 partial rounds
and four full rounds. Each round adds constants, applies the seventh
power to the active lanes, then applies the corresponding matrix. Partial
rounds activate only lane zero. The external matrix has rows
`[5,7,1,3]`, `[4,6,1,1]`, `[1,3,5,7]`, `[1,1,4,6]`. The internal matrix
adds diagonal `[1,2,3,4]` to the all-ones matrix. For S-box index
$i=0,\ldots,53$ in round and lane order, reduce the full big-endian
Keccak-256 digest of `"starkryoshka/poseidon2/gl4/v1" || u8(i)`
modulo $p_{GL}$. This generates field constants only. All commitment
and transcript digests retain 256 bits. The permutation is a test
parameterization without a separate hash security claim.

| Column | Logical entries | Contents |
| --- | --- | --- |
| 0 | 0–4095 | Zero except in Zk, where 3813–3849 hold 37 gate mask coefficients and 3850–4095 hold 246 lookup mask coefficients |
| 1 | 4096–8191 | 256-row blocks 16–26 for operands A and B, quotient, remainder, linear quotient, constants, four canonicality auxiliaries and raw product. Blocks 27–31 are zero |
| 2 | 8192–12287 | One 4096-entry query column comprising 16 blocks of limbs, scaled high limbs and checks |
| 3 | 12288–16383 | Histogram committed before the lookup challenge |
| 4–15 | 16384–65535 | Zero padding |

View blocks 0–15 of the query column and blocks 16–26 of the arithmetic
column as periodic columns on 4096 rows. Gate terminal 27 is a fixed
selector for low-byte indices below 216. Thus the 28 gate terminals
use eight free coordinates and eight Boolean address bits. Lookup
terminals use twelve free coordinates and four address bits. DirectEval
checks the selector, 54 constants and identity table by their MLEs.
CommittedTree places them in setup blocks 16 and 21 and setup column 3,
respectively, with all other setup slots zero. Pair these three fixed
evaluations with the witness claims at exactly the same points. Private
setup expansion interleaves zeros, yielding a distinct pinned root.

The first 216 rows of each arithmetic block cover 54 groups of four
products computing $x^2,x^4,x^3,x^7$. Rows 216–242 pack two canonical
S-box inputs per row in the quotient and remainder blocks. Rows 243–255
encode zeros. For each product check $A B=v$ and $v=p_{GL} q+r$ using
the selector on the second identity to preserve quadratic degree.
Each of the two numbers has five 12-bit limbs and one high limb. Query
all six limbs and 256 times the high limb. Query block 14 holds the
remainder canonicality check. Block 15 holds the linear quotients for
the first 124 rows, zeros up to row 216, and then the first number's
canonicality check. The same block is copied to arithmetic block 20.

For canonicality let $d=2^{28}-1-\lfloor v/2^{36}\rfloor$ for the number
being decomposed. Require a table member $c=\ell_2+256-e-du$ and
$e(v-(p_{GL}-1))=0$. For $d\ne0$ one may take $u=256/d,e=0$.
For $d=0$ this excludes $\ell_2\ge3840$ except for exactly $p_{GL}-1$,
where $e=1$ works. Product quotients need only the limb bound since
canonical operands and the integer identity already imply $q<p_{GL}$.
All products and reconstructed right sides are below $2^{129}$.
Linear states between S-boxes may use signed representatives. Each
step grows their maximum absolute value by at most a factor of 16 plus
$4096\cdot2^{64}$ for the constant and quotient. Even over all 31
layers the tighter partial-round factor of 8 bounds the result below
$2^{180}$, so equality in Proth191 implies integer equality here.

After both GKR reductions, derive a fresh nonzero wiring coin. The
[wrapper](../crates/wrapper-core/src/mini.rs) walks transposed diffusion
matrices backwards, starting at the public output and ending at the
public input. Assign successive powers 1–688 to four output, 54 S-box
input, 432 operand copy and 198 padding equations. The merged mask
obligation uses power zero. This gives one contiguous linear claim
ending at 5632 exclusive. A fresh 15-coordinate point supplies prefixes
for up to twelve aligned zero subcubes covering unused regions. All
34 public or 41 private point claims and the one linear claim use
one WHIR opening.

The wrapper base is Keccak-256 of the exact `VERSION` bytes in Rust and
Solidity, with `/test-only-8` appended only for fast tests. Apply the v2
parameter frame above, initialize stage and suite zero with the full
65-byte statement and fixed root, then absorb the witness digest under
`witness` at round zero. The wire concatenates a 32-byte witness root,
1536/1584 bytes of zerocheck, 6912/7488 bytes of LogUp-GKR and the
compact WHIR body, in NonZk/Zk order. Require exact consumption. Setup
data and policy bytes are external to the proof. The Solidity ABI returns
false for a different adapter ID, reverts for malformed or invalid proofs
under the selected ID, and returns true on success.

### GKR reductions and transcript

[The Rust verifier](../crates/gkr/src/lib.rs) and
[the L1 verifier](../contracts/src/GkrVerifier.sol) return **obligations**.
The enclosing circuit pins the mode, dimensions, gates, column order and PCS
parameters. Its context digest must bind the public statement and all fixed
and witness roots, including the multiplicity and reserved mask columns,
before deriving coins. Use separate contexts for repeated instances. Authenticate every output
column at the returned point against those roots, binding the reduction's
final state into the PCS context. A successful reduction alone cannot
establish membership or gate validity. Rust `Reduction::claim` pairs one
witness with an optional setup column for WHIR.

Use low-bit-first Boolean tables. For $1\le n\le20$, start with
`mode.init(0, 0, context, zero32, "gkr/v2")`, absorb `shape` at counter 0
with three bytes (kind, n, width). There is no per-reduction root or PCS
tail. Unless specified otherwise, counters are zero. Field messages are canonical 24-byte values, arrays are concatenated
in order and absorbed as one message. No vector lengths or mode flags appear
in the proof. Reject truncation, noncanonical fields and any trailing data.

- **Product** uses kind 1 and width $d\in\{2,3,6\}$. Absorb the external
  claimed sum as `sum`. Run one degree-$d$ sumcheck over the product of the
  $d$ columns. Read all $d$ terminal factors and check their product.
- **Zerocheck** uses kind 2 and width 1–64. Absorb each public monomial as
  `term` at its zero-based index with bytes (gate, left, right) and a field
  coefficient. Operand 255 means constant one. Right operand 254 replaces
  the product by the fifth power of the left column, which must be an
  actual column. Any such term raises the sumcheck degree from 3 to 6.
  Draw `gate` $\beta$ and
  `row` coordinates $z_j$ at counters $j=0,\ldots,n-1$. Run sumcheck
  from zero on $\mathrm{eq}(z,X)\sum_a\beta^{a.\mathrm{gate}} c_a L_a R_a$.
  Here $\mathrm{eq}(z,X)=\prod_j((1-z_j)(1-X_j)+z_j X_j)$. Check this
  expression at the sampled point using the width terminal columns. A
  selector times two witness variables is cubic even for a fixed selector
  column. Introduce $t=ab$ in one gate and use $s_{mul}t$ in another.
- **LogUp-GKR** uses kind 3 and width 3. Draw `gamma`. At row $j$, leaves
  $2j,2j+1$ are $(M_j,\gamma-T_j),(-1,\gamma-Q_j)$. The root message
  `root` has two fields $(0,q)$ with $q\ne0$. A pole anywhere makes the
  product denominator zero. Start with the empty point $z$ and descend
  through parent depths $i=0,\ldots,n$. Draw `lambda` at $i$. From claim
  $p+\lambda q$ run $i$ cubic rounds on
  $\mathrm{eq}(z,X)(p_L q_R+p_R q_L+\lambda q_L q_R)$.
  Read the four terminal values in order $p_L,q_L,p_R,q_R$ and check the
  expression at the new point $r$. Depth zero is a direct check. Draw
  `branch` at $i$ and interpolate both children at this coin $u$. Continue
  with their interpolated claims at $(u,r)$. At the last layer enforce
  $p_R=-1$ and return $M=p_L,T=\gamma-q_L,Q=\gamma-q_R$ at $r$ and
  the fraction at $(u,r)$. No fractional columns are committed.

Each degree-$d$ round $j$ sends $h(0),h(2),\ldots,h(d)$ as
`round` at $j$. Recover $h(1)=C-h(0)$, draw `coin` at $j$ and interpolate
to update $C$. Counters restart at zero in each instance. Absorb terminal
values as `terminal` at the instance dimension $\ell$. An n16 gate batch and
one lookup use $16+\sum_{i=0}^{16} i=152$ cubic rounds.

### Unified single-WHIR private sumcheck masks

Before any coins, independently sample $1+d\ell$ uniform field elements
from the OS for each nonempty instance. In execution order concatenate
$c_0$ then $c_{jt}$ in variable-major, increasing-power order. Use `Statement::pack_masks` to fill
disjoint consecutive logical slots in $W$ before `Committed::new`. Each
single-use coefficient copy is consumed by its own reduction. The paired
WHIR masks are fresh, independent OS draws for every slot, including these
coefficients. Commit once to the entire expanded witness.
The mask and Boolean sum are

$$
g(X)=c_0+\sum_{j=0}^{\ell-1}\sum_{t=1}^d c_{jt}X_j^t,\qquad
H_g=2^\ell c_0+2^{\ell-1}\sum_{j,t}c_{jt}.
$$

Here $j$ ranges over the $\ell$ variables. Immediately before that instance
send $H_g$ as `mask-sum`, draw `rho` and reject zero, both at counter
$\ell$. Start with $C+\rho H_g$ and use $F+\rho g$. Round $j$ contributes
$\rho 2^{\ell-j-1}$ times the sum of the constant, fixed prefix, current
univariate mask and half the sum of all future coefficients. After the
last round and **before** the terminal columns send $y_g=g(r)$ as
`mask-eval` at $\ell$. Require $C_{final}=F(r)+\rho y_g$.

Within each reduction, after all terminals and branch draws sample nonzero
`mask-batch` $u$ (abort on zero). For instance $i$ in nonempty order take
$a=u^{2i}$, $b=au$. Return a deferred linear obligation with value
$\sum_i(aH_i+by_i)$. In each coefficient block its weights are
$a2^\ell+b$ followed by $a2^{\ell-1}+b r_j^t$. At row log 12 the gate
batch consumes 37 slots and the lookup 246. At row log 16 they consume
49 and 424. Every obligation must be authenticated.

For 1–64 ordered reductions, `batch_reductions` starts
`mode.init(0, 0, zero32, zero32, "gkr/batch/v1")`, absorbs `offset` (u32)
at zero and each post-reduction digest as `reduction` at its index. In
private mode draw nonzero `mask-merge` $\eta$ at zero. Concatenate blocks
scaled by $\eta^i$ and sum the correspondingly scaled values. Use the
post-merge state as the WHIR context. In public mode the merge offset is
zero and there is no merge coin or mask obligation. Bind the same ordered
roots and layout for every reduction. Derive all weights and values locally.
The compact wire has one witness root, the reductions, then one WHIR body.

The free round directions are hidden conditional on the Boolean sum and
fixed coins. The transmitted $y_g$ unmasks the terminal expression. Layer
fractions, the root denominator and column evaluations remain visible.
For instance, a public table and the root denominator expose a product
over queries. **This mode does not establish statistical ZK for a private
circuit.** Prove those disclosures simulatable or change the terminal
protocol before using it on secrets. Fixtures use public synthetic inputs.

### WHIR witness blinding

The PCS takes a length-$N=2^n$ multilinear evaluation table $f$. In
`NonZk`, use $A=f$ and $S=s$ for the optional fixed setup. In `Zk`,
independently sample $N$ uniform masks $b_j$ by OS rejection sampling and set

$$
(A_{2j},A_{2j+1})=(f_j+10^j b_j,b_j),\qquad
(S_{2j},S_{2j+1})=(s_j,0).
$$

The witness root commits to both coordinates before any PCS challenge.
Every committed table defines a unique logical witness by the projection
$A_{2j}-10^j A_{2j+1}$. Lift a logical claim weight $e_j$ to the pair
$(e_j,-10^j e_j)$. Thus the mask contribution to the Boolean sum vanishes
pairwise. Its contribution to the first round polynomial at $X$ is

$$
\sum_j b_j e_j ((1-X)10^j+X)((1-X)-X10^j).
$$

The first challenge $\rho_{\rm zk}$ mixes these coordinates after the
prover sends the masked round message. Subsequent folds propagate the
same committed randomness. Private proofs abort on any fold coin 0 or 1.
There is no separate mask opening. The first variable uses one of the
scheduled folds. The code dimension, every RS domain and the final table
double. Leaf widths and query counts stay fixed. The private setup requires
its own root and frontier. Never open the same private commitment twice.

Charge the following conservative number of field elements, with
$\nu_0=n+\mathrm{mode}$, $d=3$ and $c_{\rm piop}=64$ reserved for the
enclosing argument.

$$
E=\sum_i t_i 2^{k_i}+\sum_i s_{\mathrm{OOD},i}
 +(d-1)\sum_i k_i+2^{\nu_0-\sum_i k_i}+c_{\rm piop}.
$$

| Schedule | Initial | OOD | Later | Fold messages | Private final | Reserved | Private minimum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| n14 | 144 | 1 | 256 | 14 | 256 | 64 | 735 |
| n16 | 208 | 2 | 320 | 18 | 256 | 64 | 868 |
| n18 | 216 | 2 | 624 | 22 | 256 | 64 | 1,184 |
| n20 | 240 | 3 | 632 | 26 | 256 | 64 | 1,221 |
| fast (tests only) | 32 | 2 | 40 | 18 | 256 | 64 | 412 |

Count repeated draws even when they share an opening. Require
$N\ge\texttt{minDof}\ge E$ in private mode. The calculator checks the
expanded dimension separately and generates `EXPANDED_MIN_BLINDING_DOF`.
The unexpanded schedule uses `MIN_BLINDING_DOF` in its transcript.

**Linear disclosure check.** For fixed public claims and verifier coins,
differentiate all PCS field responses with respect to the independent
masks. The initial derivative in column $j$ is $(10^j,1)$ at pair $j$
and zero elsewhere. Propagate each column through the actual folds,
sumcheck messages, OOD evaluations and final coefficients. Transform
each unique opened coset to the invertible inverse-NTT basis
$u_l=\sum_h A_{l+Bh}(x^B)^h$ for width $B$. Shift values are functions
of these openings. On the last oracle omit $u_{B-1}$ per coset because
its coefficient in the fold is the product of nonzero round coins and
the final table fixes that fold. Omit the last $h(2)$ because the final
inner product fixes it with coefficient $r(r-1)/2$. These omitted values
are still transmitted and verified.

If one parity slice of the weights vanishes then $h(0)$ is zero or the
running claim. If both slices are nonzero and $W_1=cW_0$, then
$h(2)=(2c-1)(2h(1)/c-h(0))$. Omit those determined rows from the check.
Use the combined initial weights for all derivatives. Alongside the
cyclic minor and Boolean support blocks, include every first-fold block
touching the reserved mask slice for the gate and lookup schedules. For
larger intervals sample blocks within a 1024-column budget. The exact rank
test still applies to the selected minor.

The prover checks full row rank of the remaining responses over $F$
using a subset of mask columns. Full rank on a subset suffices for the
whole map. Abort on failure, including degenerate claim batches for which
this sufficient test fails. With fixed coins a surjective map of uniform masks
gives a uniform linear view for every witness satisfying the public claims.
The responses that were omitted from elimination are determined by this
view and public information. See the [privacy limits](security-invariants.md#zero-knowledge)
for commitments, adaptive histories and the enclosing PIOP.

### WHIR transcript and compact proof

All indices below start at zero. A table is simultaneously a Boolean
evaluation table (low bit first) and the coefficient vector of
$P(X)=\sum_l A_l X^l$. The caller binds the enclosing statement and
protocol in a 32-byte `context`, supplies the previously fixed witness
root, and pins the setup. For witness-only proofs use a zero setup root
and zero setup values. The proof body excludes these external inputs.

1. Compute `base = H(Init, parts)` with the eleven parts in order
   `"whir/v1"`, context, logical log degree (u32), initial log inverse
   rate (u32), the three bytes `[batchSize, 3, frontierDepth]`, minimum
   DOF (u32), then five byte arrays for folds, domain shrinks, queries,
   grinding bits and OOD counts. Use the seven-part mode initialization
   above with stage and suite zero, setup root and the witness root as
   the PCS statement. Absorb `point` and `values` at each claim index
   (the latter is the ordered witness/setup pair). For an optional sparse
   claim $(o,w,y)$ require $0<|w|$ and $o+|w|\le N$ with checked addition.
   At counter $m$ equal to the number of point claims absorb `offset` (u32),
   `linear` (packed field weights), then `value` (one field). In dual mode
   read one canonical field $y_s$ at the start of the proof body and absorb
   it as `linear-setup` at $m$. This is the same inner product on the fixed
   table, which can be nonzero. In single mode set $y_s=0$ implicitly.
   Draw `alpha` then `beta` at round zero. Use $A+\alpha S$, claimed sum
   $\sum_j\beta^j(y_j+\alpha y_{s,j})$ and weights
   $\sum_j\beta^j\operatorname{eq}(z_j,\cdot)$ lifted as above.
   Each bit contributes $z$ if set and $1-z$ otherwise. When present add
   $\beta^m(y+\alpha y_s)$ to the sum and $\beta^m w_j$ to logical weight
   $o+j$ before lifting. Thus both tables use the same folded weights, and
   $y_s$ is fixed before the mixing coins. The private projection uses
   $10^{o+j}$ at that slot. Fold omitted weights as zeros, including the
   sibling of an odd left boundary.
2. At iteration $i$, let $B=2^{k_i}$, $d_i=\nu_0+b_0-\sum_{a<i}\Delta_a$.
   Commitments use tree ID $i$ (128 for setup). Leaf $j$ contains
   $P_i(x\omega_{k_i}^l)$ in increasing $0\le l<B$, where
   $x=2\omega_{d_i}^j$ and $0\le j<2^{d_i-k_i}$.
   Send $k_i$ pairs $h(0),h(2)$, where $h(X)$ sums the products of
   linearly interpolated adjacent table and weight pairs. Derive
   $h(1)=\mathrm{claim}-h(0)$. Absorb each pair as `sc` at the global
   fold index. Draw `fold` at that index (use `rho_zk` for private index
   zero), update the claim to the quadratic interpolation $h(r)$, and
   fold both tables by $(a,b)\mapsto (1-r)a+rb$.
3. Unless last, send the next root and absorb `root` at $i+1$. Draw
   `ood` at $i+1$ outside $H_{\nu_{i+1}}\cup 2H_{d_{i+1}}$, where
   $\nu_{i+1}=\nu_i-k_i$. Send $P_{i+1}(z)$ and absorb `answer` at
   $i+1$. All supported profiles use one sample. On the last iteration
   send all $2^{\nu_M}$ coefficients (with the fixed zero suffix implicit
   for [Stage B](#stage-b-opening-and-transport)), absorb `final` at $i$
   and check their inner product with the fully folded weights against
   the running claim.
4. Send the eight-byte grinding nonce at $i$. Draw `query` at $i$ with
   width $d_i-k_i$, preserving order and repetitions. Send the canonical
   Merkle opening below, followed at $i=0$ in dual mode by the setup
   opening at the same indices. Only setup paths may stop at depth 9.
   Combine initial leaf values by $1,\alpha$. Invert each coset NTT
   and fold the $B$ residues with this iteration's coins to obtain the
   next polynomial's claimed value at $x^B$. On the last iteration
   check each value directly by Horner evaluation.
5. Otherwise absorb `shift` at $i$ with the folded values in draw order
   and draw `gamma` at $i$. For the OOD pair followed by the shift
   pairs $(x_j,v_j)$, add $\gamma^{j+1}v_j$ to the claim and
   $\gamma^{j+1}x_j^l$ to weight slot $l$. Continue at step 2.
   To evaluate a power weight at the terminal check, each later fold
   multiplies it by $1-r+rx$ and replaces $x$ with $x^2$. Finish with
   the final polynomial evaluated at the resulting point.

Concatenate only the sent items, using 24-byte canonical fields, 32-byte
digests and big-endian nonces. Reject any unread or missing bytes. For
each tree the sibling count is the sum of twice the active parent count
minus the active child count at each traversed level. No indices, challenges,
lengths, flags or implicit padding are serialized. The bounded verifier
supports 1–64 point claims and one optional sparse claim, 2–4 iterations,
1–5 folds and 1–32 draws per iteration, a final table of at most 256 elements and tree heights at most 32.
Only pinned schedules are eligible for deployment.

`N16WhirVerifier` fixes the schedule, mode and setup in the constructor.
Zero setup root selects single-tree mode. Zero frontier address selects
full paths. Otherwise deploy `STOP || frontier` and authenticate its
level against the root at construction. Each proof checks the pinned
code hash and reads only touched slots. The Rust verifier checks the
entire supplied level against the root.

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

## Stage A inner wrapper

Stage A runs the [Phase 1 mini-circuit](#phase-1d-2-mini-circuit) with
`stage_a::Policy`, DirectEval and one logical n16 witness. Its proofs are
off-chain inputs to the [native Stage B circuit](#stage-b-native-verifier).
Stage A v2 replaces v1 proofs. The existing Phase 1 Keccak encoding is
unchanged.

### Field permutation

The [parameter checker](../soundcalc/soundcalc_wrapper/poseidon2.py)
implements the statistical, interpolation and four Gröbner bounds in
[the Poseidon2 reference script](https://github.com/HorizenLabs/poseidon2/blob/main/poseidon2_rust_params.sage),
including the [2023/537 bound](https://eprint.iacr.org/2023/537).
For width 8, exponent 5 and a 128-bit target, six full rounds need at least
53 partial rounds. Interpolation requires $R_F+R_P \ge 1+56+2$.
Adding two full rounds and rounding $53 \cdot 1.075$ up gives **8 full
and 57 partial rounds**. The exponent is coprime to $p-1$.

Start with external diffusion. Each of four initial and four final full
rounds adds eight keys, takes all fifth powers, then applies external
diffusion. Between them, each partial round adds one key to lane 0, takes
its fifth power, then applies internal diffusion. The external matrix is
`[[2M,M],[M,2M]]` with rows of M equal to `[5,7,1,3]`, `[4,6,1,1]`,
`[1,3,5,7]`, `[1,1,4,6]`. All square minors of M are nonzero. The
8-by-8 matrix is invertible with determinant $3^4\det(M)^2$, but has
zero minors. Internal diffusion adds the sum of all inputs to each
coordinate scaled by the corresponding entry of `[1,2,3,4,5,6,8,16]`.
The checker verifies distinct nonzero diagonal offsets, invertibility
and irreducible degree-eight minimal polynomials for powers 1 through 16.

Initialize Grain with MSB-first fields `1:2, 0:4, 191:12, 8:12, 8:10,
57:10` (value and bit width) followed by 30 ones. Shift out the oldest
bit and append the XOR at zero-based positions 62, 51, 38, 23, 13 and 0.
Discard 160 steps. Of each pair of appended bits keep the second only
when the first is one. Read 191 bits MSB first and reject integers at
least $p$. The 121 accepted keys are in round and lane order.
Code generation converts them to Montgomery form. Independent Python
and Rust tests pin all eight output lanes for inputs 0 through 7.

### Field transcript

Use eight lanes, additive rate six and capacity two. Start with six zeros
and `(0x5354414745410001, domain)`. Before adding a seventh field, permute
and restart at lane 0. For each squeeze add the number of occupied slots
plus one to lane 6, permute and reset the cursor. Read at most six
successive rate lanes per squeeze. For a context digest, copy the duplex,
increment lane 7 and squeeze the first two fields on the copy.

A frame begins with one field encoded as `(op | label_length) u8 ||
round u32be || length u32be || label[15]`, right-padding the label with
zeros. Labels longer than 15 bytes fail. The length unit depends on the op.

- `0x10` binds bytes. Append 16-byte big-endian chunks as fields, padding
  the last chunk on the right with zeros. The length counts original bytes.
- `0x20` binds a field count followed by native field elements, including
  both lanes for a digest. `0x30` requests a specified number of challenge
  fields. Squeeze until filled. Filtered draws repeat the request on rejection.
- `0x40` uses label `grind`, iteration and difficulty $w$. Append the
  u64 nonce as one field, squeeze and require lane 0 below
  $\lfloor p/2^w\rfloor$ for $1\le w\le63$. This requires at least $w$
  leading zero bits in the 191-bit value and bounds acceptance by $2^{-w}$.
  Difficulty zero accepts any nonce. Continue from the accepted state.
- `0x50` binds the query count, followed by the index width $h$ as one
  field. For each group of up to $\lfloor189/h\rfloor$ draws, request one
  `bits` field at the same iteration and reject $p-1$. Its low 189 bits
  are uniform because $p-1=3\cdot2^{189}$. Take successive low $h$-bit
  chunks, discarding unused bits. Preserve repetitions in WHIR.

Domain 0 binds `mini/v3` with the ASCII value
`gl4-rf8-rp22-m4-d1234/12x16/3813/p191-t8-rf8-rp57/4ary/v2`, then
`policy` with bytes [mode, 0, fast flag, adapter ID]. Bind byte arrays
`folds`, `shrink`, `queries`, `work` with round numbers $b_0$, 16, the
generated mask budget and 0 respectively. Bind `key`, `output` and
`witness` (the root) in order. Unspecified round numbers are zero.

Domain 1 begins each subprotocol by binding the mode byte under its name
and the two-field `context`. Use the GKR frames above with names `gkr/v2`,
`gkr/batch/v1` and `mini/wiring/v1`. Draw the 12 row coordinates and 15
padding coordinates as single vector requests. For this suite only,
absorb the Keccak-256 digest of the concatenated 50 public 27-byte
monomials once as `terms` at zero. This is a fixed circuit constant.
After the first lookup lambda, request the branch and next lambda together
as `branch-lambda` at the current depth, except for the last branch which
uses `branch`. Start `whir/stage-a` from
the wiring context, absorb `witness`, then `degree` (round 16, payload
$b_0$ as u32be), then `schedule` at each iteration with four bytes
[folds, shrink, queries, work]. Draw two fields under `alpha-beta` at zero. This
specialization requires the enclosing context to bind **every** point,
value, offset and linear weight before batching. The mini-circuit derives
them deterministically from the public statement, pinned layout, GKR
messages and coins. Never supply independent claims under this context.

### Commitment and proof layout

Use two canonical 24-byte big-endian fields per digest. For a leaf in tree
$i$ at index $j$, initialize the last two lanes to
`((0x4c45414600000000 XOR (i << 32)) | j, field_count)` and the rest to
zero. Add consecutive blocks of up to six fields into the rate, permuting
after each block, at least once. Return lanes 0 and 1. A parent at depth
$d$ (root depth zero) flattens its four ordered child digests into $v$,
adds `0x4e4f440000000000 | (i << 32) | d` to lane 7, and returns
$((P(v)_0+v_0),(P(v)_1+v_1))$ using **one** permutation $P$.

Sort and deduplicate openings only. Send the unique coset payloads first.
At each level from leaves to root visit active parents in ascending order
and emit only missing child digests in lane order. Replace the active set
by those parents. Reject empty, repeated, unsorted or out-of-bounds leaf
lists, noncanonical words, leftover bytes and missing siblings. For $L$
unique leaves and $U$ distinct internal nodes the sibling count telescopes
to $3U+1-L$ per tree. The verifier uses one scratch slot per unique leaf.

Concatenate the 48-byte witness root, Phase 1 Zerocheck and LogUp bodies,
then [WHIR steps 2–5](#whir-transcript-and-compact-proof) with the above
duplex, four-way openings and 48-byte roots. Use one OOD answer and two
u64be nonces. The final polynomial has 128 coefficients in NonZk and 256 in Zk.

In v2, after binding the final coefficients and authenticating the last
queries, append a terminal sumcheck. Compute the folded answers in draw
order, absorb them as `shift` and draw `gamma` at the final iteration.
For answer $a_j$ at folded point $x_j$, add $\gamma^{j+1} a_j$ to the
current claim and $\gamma^{j+1}(1,x_j,x_j^2,\ldots)$ to the remaining
weight, starting at $j=0$. No OOD randomizer occupies the first power in
this iteration. Finish the inner product with 7 or 8 quadratic rounds
using `sc` and `fold` at consecutive global steps starting at 9. This
adds 336 or 384 bytes. Multiply the MLE of the final coefficient table at
the new coins by the evaluation of the entire weight at the appropriate
fold coordinates. Check equality to the final claim. These extra messages
are functions of already disclosed data. Charge an additional
$(q_{last}+2\log_2 |f_{last}|)/p$ for batching and sumcheck.

| Mode | Physical log degree | $b_0$ | JBR m | Folds | Shrink | Queries | Work | Four-way heights | Budget |
| --- | ---: | ---: | ---: | --- | --- | --- | --- | --- | ---: |
| NonZk | 16 | 12 | 4 | 4,5 | 1,1 | 18,15 | 26,24 | 12,11 | 979 |
| Zk | 17 | 12 | 3 | 5,4 | 1,1 | 18,14 | 26,24 | 12,12 | 1,139 |

The budget counts potential WHIR field disclosures. Zk uses 65,536
independent paired masks and the separate 283 GKR coefficients, subject
to the existing [privacy limits](security-invariants.md#zero-knowledge).
The test-only policy changes $b_0$ to 4, queries to 4,3 and work to 8,8.

### Measured Stage A costs

The [production fixtures](../crates/wrapper-core/tests/stage_a_vectors)
use input [1,2,3,4] on an Apple M4 Pro. T, L and U count transcript
permutations including work, leaf permutations and distinct parent
compressions. Products count native field multiplications including
squares and constant products outside the permutation. Fresh randomness
and grinding can change the paths. Fast measurements are illustrative.

| Inner policy | Proof bytes | T | L | U | Permutations | GKR and wiring products | WHIR products | Fifth powers |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fast NonZk | 22,504 | 175 | 30 | 45 | 250 | 4,279 | 3,284 | 30,250 |
| Fast Zk | 26,632 | 227 | 33 | 45 | 305 | 4,914 | 6,161 | 36,905 |
| Production NonZk | 73,720 | 183 | 144 | 308 | 635 | 4,279 | 6,496 | 76,835 |
| Production Zk | 79,432 | 235 | 150 | 316 | 701 | 4,914 | 9,417 | 84,821 |

The verifier shares four-bit root tables and inverse twiddles across
queries. Each butterfly on $a=f(z), b=f(-z)$ at coin $r$ computes
$((1-r)(a+b)+r(a-b)/z)/2$ at $z^2$. Native verification moves the
normalization to the end. The terminal evaluation shares common point
prefixes and folds the sparse wiring interval directly.

The duplex already buffered absorbs across frame boundaries in v1.
In v2 compact framing and joint independent draws reduce the number of
permutations, but 12 gate and 78 lookup rounds each need a fresh squeeze
after a prover message. Caching those coins in advance would change
Fiat–Shamir dependencies. Folds 3,4 would leave 512 or 1,024 final
coefficients, exceeding the 256-coefficient bound. The
[search](../soundcalc/README.md#two-stage-profiles) minimizes fixed
witness cells over two and three rounds. Both original fold schedules
remain optimal in that space. Even the compact production fixtures need
more than 65,536 S-box output cells. An independent lower bound
rules out n16 throughout this layout family. At log inverse rate $b_i$,
strict JBR requires at least $1+\lfloor 2(128-w_i)/b_i\rfloor$ draws for
work $w_i$. Even removing the final size limit and allowing two to four
iterations, enumerate 7–12 initial rate bits, folds 1–5, halving, even
index widths and up to 32 draws. Count only the 90 dependent GKR coins,
the final coefficients at rate six and maximally spread compact paths
with their leaves. The minima are 564 and 611 permutations respectively,
or 68,244 and 73,931 fifth powers before other constraints.

## Stage B native verifier

The [program](../crates/circuit-dsl/src/stage_b.rs) has one n17 witness
and four virtual columns $(X,A,B,Y)$ with one relation $X^5+AB-Y=0$.
Use zero product inputs for a fifth power and zero X for quadratic rows.
Each linear expression references committed cells, with constants multiples
of slot zero. The PCS opens that slot as one. Zero-pad the row domain.
The public policy fixes both schedules, adapter ID, key and output.

Replay the inner transcript, reductions, lookup, private mask equations,
fixed polynomials, copy constraints and full WHIR verification. Check
nonzero values by inverse witnesses. Require each nonce to fit 64 bits.
Constrain each bit by $b(1-b)=0$ and recompose the field element. Use
$191-w$ bits for work and 191 for each query sample. Exclude the high
pair 11 in both cases to enforce the exact work threshold and a unique
integer below $p-1$ for queries. The circuit accepts first-try query and
OOD draws only. It rejects a draw in either forbidden OOD set. In the
exceptional retry case an inner proof may verify natively but require
regeneration for wrapping.

The prover expands the compact multiproof into one path per draw. Each
parent witnesses all eight fields in order. Six products select the two
active fields from the constrained index bits. Check both against the
preceding digest, compress once and link both final lanes to the committed
root. Every index has a fixed number of rows regardless of shared prefixes.
Consistent paths follow from collision resistance. Compact byte parsing
and exact consumption occur when assigning the trace. The circuit proves
existence of authenticated openings and does not take a compact byte string
as a public input.

| Inner mode | T + L + expanded parents | Fifth powers | Products | Bits | Other cells | Cells | Rows | Spare cells |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 183 + 144 + 381 | 85,668 | 10,096 | 1,415 | 4,373 | 101,552 | 98,080 | 29,520 |
| Zk | 235 + 150 + 384 | 93,049 | 13,592 | 1,415 | 4,618 | 112,674 | 108,994 | 18,398 |

Other cells cover the unit, proof fields, paths and inverse witnesses.
Rows include 901 or 938 assertions without a fresh output. The [calculator](../soundcalc/soundcalc_wrapper/stages.py)
and Rust trace check the two dimensions independently.

### Stage B opening and transport

Use full Keccak-256, NonZk, DirectEval and one tree per iteration.
The initial context hashes the tag `starkryoshka/stage-b/n17/v3/mini-v2`
with the inner mode and outer test flag, the 65 public bytes, inner rate
log as u32be, folds, queries, work and outer root under Init. Run the
degree-six Zerocheck on 17 variables. Bind its context in
`stage-b/wiring/v1` and draw `columns` at zero. Combine the four terminal
values with successive powers starting at one. Absorb that value under
`direct` at zero after the unit point claim and before WHIR batching.

For the four fixed linear maps $M_i$, row challenge point $z$ and mixing
coin $a$, the prover derives the functional
$L=\sum_i a^i M_i^T \mathrm{eq}(z,\cdot)$. The reference implementation evaluates its
inner product with the WHIR terminal tensor by running the linear maps
forward. Replace each witness read at $j$ by
$\mathrm{eq}(r,j\bmod 512) f[\lfloor j/512\rfloor]$ for the nine
fold coins $r$ and 256 final coefficients $f$. Combine the four row values
and accumulate with the same row weights. This evaluates the fixed setup
without a setup commitment or LogUp. Production verifiers use the
[compiled projection](#compiled-stage-b-projection) of this same functional.

The [production profile](../soundcalc/params/stage_b_n17_keccak.json)
uses $b_0=12$, JBR $m=3$, folds 4,5, domain halving, 18,15 queries
and 26,24 bits of work. The wire concatenates a 32-byte root, 2,544 bytes
for $17\cdot6+4$ fields, and the WHIR body. The test profile reduces
outer blowup, queries and work to 4, 4/3 and 8/8 respectively.

The fixed layout reserves the first 224 tiles of 128 slots for control,
queries and assertions. It then uses 708 or 769 consecutive permutation
tiles. Each of the nine low-bit folds combines adjacent entries, so
terminal coefficient $j$ depends only on slots $512j$ through $512j+511$.
No assignment touches the blocks after the first
$\lceil(224+708)/4\rceil=233$ or $\lceil(224+769)/4\rceil=249$.
The honest trace initializes unused slots to zero. Alignment and gaps
inside tiles explain why dividing the live cell count by 512 would give
too short a prefix.

The prover checks every omitted coefficient is zero. The inner policy
fixes the prefix length without a length field. Restore zeros to 256
coefficients before absorbing `final`, grinding, checking the claim,
evaluating the polynomial or projecting. Expanding a valid short proof
yields a full proof with exactly the same transcript. The accepted terminal
polynomials form a subset of those allowed by the original degree bound,
so the same JBR upper bound holds. The suffix saves 552 or 168 bytes.

| Inner mode | Fast outer bytes | Production WHIR body | Production total bytes | KiB |
| --- | ---: | ---: | ---: | ---: |
| NonZk | 15,648 | 45,136 | 47,712 | 46.59 |
| Zk | 15,808 | 45,072 | 47,648 | 46.53 |

The measured paths have 367/277 and 358/272 missing siblings respectively.
All 33 draws are distinct within their rounds. The
[transport test](../soundcalc/tests/test_stages.py) recomputes the
multiproof size from recorded draws and prices the complete ABI bytes.
The model estimates 47,374 and 47,758 bytes on average and 48,224 and
48,608 at maximum spread. With 164 ABI overhead bytes and word padding,
the expected-size all-nonzero Pectra floors are 1,923,240 and 1,938,600
gas. The corresponding Glamsterdam floors are 3,064,584 and 3,089,160.
The [GPU schedules](../soundcalc/README.md#two-stage-profiles) are
estimates with separate grinding assumptions.

Charge $(17+6\cdot17+3+1)/p$ for row equality, sextic rounds, column
mixing and unit batching. The outer interactive bound is 129.461255 bits.
Adding the inner errors (129.760048 or 128.985781 bits) yields 128.602930
or 128.204018 bits without an independence assumption. Generic classical
collision work is separately limited by Keccak to 128 bits, with
$\log_2 p=190.584963$ bits for the two-field digest. The estimates assume
the hash and grinding model. They do not establish quantum security,
noninteractive security or privacy for arbitrary inner witnesses.

### Streaming the WHIR commitments

For a Keccak single-tree schedule with initial domain at least $2^{24}$
and expansion at least four, the [prover](../crates/whir/src/prover.rs)
streams every round. Let $D$ be the domain size, $L$ the coefficient count,
$R=D/L$ and $w=2^k$ the leaf width. Run an $L$-point NTT on each coset
shifted by $2\omega_{d_i}^c$ for $0\le c<R$, where $D=2^{d_i}$.
Row $r$ uses positions $r+\ell L/w$ for $0\le\ell<w$ in column $c$.
These are exactly the evaluations for leaf $rR+c$ of the dense transform.

Rayon workers reuse a coefficient-sized buffer and hash four consecutive
columns per group. Reduce the first two binary levels at depths $h-1$
and $h-2$ before transposing the group roots into natural order. The
retained trees take approximately 512 MiB and 128 MiB for the two rounds.
RSS also includes the transpose, scratch space and circuit. Neither the
$2^{29}$ nor the $2^{28}$ evaluation vector is materialized.

For each queried row and any needed lower sibling, reduce the original
polynomial modulo $X^w-x^w$ at the leaf base point $x$, then evaluate
the remainder with a width-$w$ coset NTT. Emit missing siblings in the
same bottom-up order, deduplicating before continuing in the retained
tree. The n12 differential test compares both roots and full proof bytes
against a dense NTT and checks row values by Horner evaluation.

### Compiled Stage B projection

Version 3 changes the slot permutation, terminal encoding and initial tag. Earlier
proofs cannot replay under this layout. The offline [compiler](../soundcalc/soundcalc_wrapper/projection.py)
exports the four linear maps from the Rust circuit at zero and each
of eight unit public lanes. This is exact because the framed key and
output chunks are pairs of big-endian lanes and the public terms in
`wiring_over` multiply fixed expressions by one lane at a time. No public
lane controls a branch after canonicality checks. All nonlinear results
are fresh committed slots. Consequently each matrix entry is affine in
the lanes, even when the computation on the actual witness is nonlinear.

Control cells precede slot 10,752. Each query receives 512 ordinary
slots starting there. Assertions start at 27,648. A permutation occupies
the first 121 positions in an aligned tile of 128, with the S-box output
and gate row assigned the same index. Transcript tiles start at 224.
Query permutations follow in execution order from tile 407 (NonZk) or
459 (Zk). The compiler checks that the occupied tile intervals are
$[224,932)$ and $[224,993)$ respectively.
The trace rejects overlapping cells and overlapping rows independently.

Split the row and witness indices into 7 low bits, 2 tile bits and 8
coefficient bits. For a tile at position $m$ in block $b$, write $R$
and $S$ for the row and low witness equality tensors. The multiplier for
the common, within-tile wiring is

$$
\sum_b R_{hi}(b) f[b] \sum_{m\text{ active in }b} R_{mid}(m) S_{mid}(m).
$$

Evaluate the internal diffusion on the low witness tensor once, replacing
each S-box output by its own low coordinate. The Y diagonal uses the same
multiplier. Round constants use only the row sum times the slot-zero
tensor value. The first eight input rows stay in the sparse map. Move
the first and last external diffusion matrices to the two low tensors
using the inverse matrices on the map. Fold contiguous geometric runs
of powers of two and signed powers of ten by multiplying binomials
$1+u_i(g^{2^i}-1)$ on aligned intervals, reversing the ratio for descending
powers. This preserves both the private lifting offset and fixed low bit.

For the remaining map, group terms by all indices except one digit,
take the dot product in that digit and share identical expressions.
The elimination order is column/public coefficient, low three row bits,
low three witness bits, paired bits 3–6, paired bits 7–8, final polynomial
and high row weights. Construct the high row tensor from two four-bit
tensors and share common suffixes of geometric runs. This factors repeated wiring without a lookup bus
or a second tree. No additional proof or random check is needed.
The prover still applies the full transpose. Rust checks the compiled
contraction against the original forward map on a separate statement.

| Inner | Template and setup | Seven contraction costs | Final add | Live FMAs | Padded FMAs | Registers |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| NonZk | 4,553 | 596 / 2,106 / 3,477 / 7,233 / 1,957 / 979 / 226 | 1 | 21,128 | 21,130 | 2,506 |
| Zk | 5,280 | 627 / 2,553 / 3,882 / 9,880 / 2,377 / 1,142 / 248 | 1 | 25,990 | 25,990 | 3,027 |

The exact projection cost is linear in the compiled instruction count.
For bounded digit width and at most $W$ distinct live multiply-adds
per contraction, this is $O(W\log N)$ including the bounded template.
Generation checks $W\le 10,000$ and at most 26,000 live instructions
for these layouts. With $q_i$ draws, path height $h_i$, fold width
$2^{k_i}$ and final length $F$, the remaining work is
$O(\log N + \sum_i q_i(h_i + q_i + 2^{k_i} + F + \log N))$
in field and hash operations, including sorting and evaluating shifts.
Here $F=256$, heights are 25/23, and queries are 18/15.
The verifier is logarithmic for bounded contraction width, fixed
query counts, folds and terminal length. The generator processes the
full graph offline. This analysis gives no width guarantee for an
arbitrary new circuit or a larger inner schedule.

### Fixed data and deployment

Compile with Solc 0.8.28 and the checked-in Foundry profiles. Only
`StageBProjection` uses the legacy code generator with 10,000 optimizer
runs. The default via-IR profile applies to the other verifiers.
For each mode split `contracts/src/generated/{nonzk,zk}.bin` into
24,512-byte chunks. The map sizes are 164,608 and 200,160 bytes.
Deploy each chunk separately with `FrontierData` as shown in
[the harness](../contracts/test/StageBE2E.t.sol). Its STOP prefix is
the first zero byte of the ABI offset word. Supply the remaining 31
offset bytes, the array length in words and the chunk. Starting with
32 zero bytes, repeatedly hash the previous digest concatenated with
each page's full code hash using Keccak-256. Both construction and
verification enforce the ordered digest.

Deploy `StageBProjection(mode, pages)`, `StageBWhirVerifier(projection)`
and `StageBWrapperVerifier(mode, gkr, pcs)` with the reviewed helpers.
The wrapper checks the map mode and generated digest. The first two
map words are the constant count and result register. Registers 0..295
hold zero, one, the row and fold challenges, the terminal polynomial,
four column weights and eight public lanes. Load constants from register
296. Each remaining word holds five 48-bit multiply-adds, low first,
with 12-bit addresses for the two factors, addend and destination.
Padding writes zero to register zero. The PCS checks the residual after
the unit claim and shifts against $\beta$ times this projection.
The setup pages have a one-time deployment cost and add no calldata to
a verification transaction.

| Deployed component | Runtime bytes |
| --- | ---: |
| GkrVerifier (shared) | 14,072 |
| WrapperVerifier (one stage) | 14,147 |
| N16WhirVerifier (one stage) | 18,319 |
| StageBWrapperVerifier | 3,199 |
| StageBWhirVerifier | 18,108 |
| StageBProjection | 2,811 |
| NonZk data pages | 6 × 24,576 + 17,600 |
| Zk data pages | 8 × 24,576 + 4,128 |

### Production comparison

DirectEval, Apple M4 Pro, 12 cores and 24 GB RAM. The one-stage rows
use the [Phase 1 n16 measurements](../README.md#production-n16-measurements). The two-stage rows use an n16
inner circuit and a public n17 outer circuit. Only the outer proof goes
to L1. The first time in each pair is the original Stage A measurement.
The second is a fresh Stage B run on that same production inner proof.
Both include grinding. Peak RSS is the larger of the two separate process
peaks. Two-stage Rust verification averages ten replays of the outer proof.
Fresh masks and the number of grinding attempts affect timings.

| Path | Mode | Prove s | Peak RSS B | Rust ms | Proof B | KiB | Foundry verify gas | JBR union bits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| One stage n16 | NonZk | 48.50 | 829,456,384 | 2.52 | 56,120 | 54.80 | 9,712,176 | 128.251214 |
| One stage n16 | Zk | 40.33 | 1,158,725,632 | 9.19 | 62,280 | 60.82 | 14,010,316 | 128.075425 |
| Two stages n17 | NonZk | 119.652 + 33.481 | 2,350,940,160 | 0.572 | 47,712 | 46.59 | 12,093,231 | 128.602930 |
| Two stages n17 | Zk | 174.199 + 27.024 | 2,463,678,464 | 0.593 | 47,648 | 46.53 | 13,891,693 | 128.204018 |

| Path | Mode | Tx B | Pectra actual mix | Pectra at 40/B | Glamsterdam at 64/B |
| --- | --- | ---: | ---: | ---: | ---: |
| One stage n16 | NonZk | 56,292 | 2,182,860 | 2,272,680 | 3,623,688 |
| One stage n16 | Zk | 62,468 | 2,504,810 | 2,519,720 | 4,018,952 |
| Two stages n17 | NonZk | 47,876 | 1,919,270 | 1,936,040 | 3,085,064 |
| Two stages n17 | Zk | 47,812 | 1,921,540 | 1,933,480 | 3,080,968 |

The outer proofs save 8,408 and 14,632 bytes over one stage. The new
two-round schedule saves 4,888 and 4,536 bytes over the previous n17
schedule. Streaming the cosets keeps the 2²⁹-point domain within the
following Stage B process peaks.

| Inner mode | Previous b₀ = 9 s | Peak RSS B | S1 b₀ = 12 s | Peak RSS B | Terminal fields sent | Terminal bytes saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 24.615 | 1,207,566,336 | 33.481 | 1,553,907,712 | 233 of 256 | 552 |
| Zk | 8.595 | 1,216,266,240 | 27.024 | 1,566,720,000 | 249 of 256 | 168 |

The floors include 21,000 gas.
The Foundry harness starts with cold helpers and forwards 15.5M gas.
Actual 4/16 calldata charges are 759,308 and 760,216 gas. In a separate
local Anvil 1.7.1 run with `--hardfork osaka --enable-tx-gas-limit`, each
direct verification succeeded in one transaction. Receipts including
intrinsic gas measured **12,925,956** and **14,725,396** gas respectively.
Deploying the NonZk stack took 44,589,801 gas across 11 transactions,
including a 3,095,888-gas shared GKR deployment. Adding the Zk stack
took 49,341,078 gas across 12 more transactions.
The interactive JBR bounds assume the documented grinding model.
Generic classical collision security is capped at 128 bits by Keccak-256.

### Tarn core and trust boundary

The [facade](../contracts/src/StageBTarnWrapperVerifier.sol) implements the
same four-argument interface. It returns false for an unsupported adapter.
It fixes the mode, core address and seven or nine page addresses in
immutables. Deployment and every call check the core's EXTCODEHASH and
the ordered chain of page hashes. Only a successful static call returning
exactly one 32-byte word equal to one counts as acceptance.

The [Lean entry](../tarn/stage-b/src/Main.lean) implements `verify(bytes)`
with selector `0x8e760afe`. It checks zero call value, offset 32, the
exact padded length and zero padding. The inner payload is a 32-byte mode
word (0 or 1), key, output, the original proof, then the full ordered page
runtimes. Those pages add 165,056 or 200,736 bytes to the internal call
only. At depth $d$ from the root, at most $\min(2^d,q)$ nodes are active.
Summing twice the active parent counts less the active child counts
bounds the two sibling lists by 374 and 286 digests. The largest proof
is therefore 48,608 bytes, giving a maximum payload length of 249,440
before the 68-byte ABI header. The caller never submits the pages as
transaction data.

The core consumes checked 24-byte fields, derives challenges with u32
retries and checks the sextic identity, unit claim, all WHIR relations,
OOD exclusions and both nonces. The four terminal columns are batched
after the Zerocheck. The two query stages keep repeated draws in
transcript order for the shifts and sort distinct indices for the
multiproof. Each distinct leaf uses one modexp inversion and a product
check. The 62-byte final transcript header plus the complete 6,144-byte
padded terminal are hashed together. The packed hash uses fixed
ranges for the first 233 fields (174 words and 24 bytes), the 16
additional Zk fields (12 words masked to zero in NonZk), and 168
constant zero bytes. Horner evaluation reads only the transmitted prefix
since all omitted high coefficients are zero.

The bounds for the array kernels follow from the fixed schedule. There are
17 row coordinates, nine fold coins, at most 18 draws, 19 terms including
the OOD pair, at most 32 leaf values and 256 terminal slots. Insertion
into the sorted set adds at most one index per draw. At each Merkle
level every parent consumes at least one child and the output cursor
never passes the input cursor. Proof positions increase by fixed amounts
or bounded counts. Equality of the final cursor with the first page
offset enforces exact consumption, including on zero-extending EVM reads.

The [projection](../tarn/stage-b/src/Projection.lean) loads the public
lanes, 916 or 1,055 constants and 4,226 or 5,198 instruction words.
Logical map word $j$ is at byte $64+32j+64\lfloor j/766\rfloor$ in the
page region. The core skips the ABI headers and reads five operations at
a time using CALLDATALOAD. Its local register array covers all 4,096
possible 12-bit addresses, including on arbitrary calls. The generated
programs use 2,506 and 3,027 registers. Each product and sum is reduced
with MULMOD and ADDMOD. The final residual must equal the projected value
times the WHIR batching challenge.

**Only the facade authenticates the program.** Never use a direct core
return as proof acceptance. The translation theorem establishes agreement
of the selected runtime with the Lean entry for every call in Tarn's
gasless EVM semantics. It assumes chain hash and precompile behavior.
The correctness of the verifier algorithm, the page compiler, deployment
and Solidity facade are separate obligations. Differential tests use the
unchanged Solidity verifier and real Rust vectors. Osaka transactions
check gas, stack and memory feasibility on those inputs.

#### Solidity and Tarn measurements

The two production proofs are unchanged at 47,712 and 47,648 bytes.
Foundry measures a cold `verify` call. The Osaka receipts include
intrinsic gas and transaction calldata. Ratios use the actual Pectra
byte mix and the 64 gas/byte Glamsterdam estimate.

| Inner | Foundry Solidity | Foundry Tarn | Osaka Solidity | Osaka Tarn | Tarn / Pectra | Tarn / Glamsterdam |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 12,093,231 | 6,321,441 | 12,925,956 | 7,134,614 | 3.717× | 2.313× |
| Zk | 13,891,693 | 7,261,368 | 14,725,396 | 8,075,520 | 4.203× | 2.621× |

Tarn reduced cold verification gas by 47.7% in both modes. The Osaka
receipts fell by 44.8% and 45.2%. Projection still takes 59.2% of core
gas, and both calls exceed the 3–5M target.

| Path | Executable runtime bytes per mode | Validation |
| --- | --- | --- |
| Solidity reference | Wrapper 3,199 + GKR 14,072 + WHIR 18,108 + projection 2,811 | Rust production vectors and Foundry tests |
| Tarn | Facade 2,420 + shared core 15,960, zero satellites | Differential Foundry tests plus fresh Lean kernel replay for the core |

The release command ran `tarn ship` through audit, then `tarn export --sol`.
Lean 4.36.0 checked 95 proof modules and the theorem
`∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (verify.asWords cd))`.
The exact axiom list was `[propext, Quot.sound]`. Both altered runtimes
were rejected. The compiled kernel type check and `leanchecker --fresh
AuditReplay` passed for the complete import closure. The runtime SHA-256
is `59e1600e01a546801a38191aa49386ff23bc64a97ad9ee1b1a7345d234a35dc1`.
The deployment test checks the actual returned code against its Keccak
pin because the Solidity constructor returns the verified bytes directly.

`make tarn-osaka` deploys a fresh local stack with transaction gas limits
enabled, shares each mode's pages across the two implementations and
checks for a true return before sending each transaction. The following
gas costs include deployment transactions. Standalone totals charge each
mode for all its dependencies.

| Contract | Runtime B | NonZk gas | Zk gas |
| --- | ---: | ---: | ---: |
| GkrVerifier | 14,072 | 3,095,888 | 3,095,888 |
| StageBProjection | 2,811 | 871,807 | 923,105 |
| StageBWhirVerifier | 18,108 | 3,973,948 | 3,973,948 |
| StageBWrapperVerifier | 3,199 | 766,980 | 767,004 |
| StageBCore | 15,960 | 3,526,907 | 3,526,907 |
| StageBTarnWrapperVerifier | 2,420 | 616,587 | 623,692 |
| FrontierData pages | 165,056 / 200,736 total | 35,881,178 | 43,677,009 |
| Solidity standalone | | 44,589,801 | 52,436,954 |
| Tarn standalone | | 40,024,672 | 47,827,608 |

The NonZk program occupies six 24,576-byte pages and a 17,600-byte tail.
Zk uses eight full pages and a 4,128-byte tail. Every runtime meets EIP-170.
Deploying both Tarn facades with one core and all 16 pages costs 84,325,373
gas across 19 transactions. Existing reference deployments can reuse the
same data pages.

#### Profile-guided layout

Tarn v0.1.0-beta.1 at `7dfdba89cf34b5ce9296c695442741264a1a5208`
ranks layouts using the two production packets with equal weight.
With 10,000 optimizer runs, bounded layout and automatic splitting, 11
candidates passed the benchmark filter. The cascade layout fit a shared
15,960-byte runtime without satellites. The selected core used 5,979,231
and 6,786,001 gas in revm, down from 6,543,192 and 7,430,800 in the fast
build. These figures exclude the facade and intrinsic transaction gas.

| Combined `tarn profile` category | Gas for both calls |
| --- | ---: |
| Copies | 6,522,835 |
| Compute | 4,416,007 |
| Memory | 969,930 |
| Control | 558,524 |
| Calls | 207,240 |
| Hash | 90,696 |
| Total | 12,765,232 |

The 9,424 projection iterations across both calls account for 7,558,048
gas (59.2%). Constant loading takes another 277,911 gas in 1,971
iterations. These loop figures overlap the opcode categories above.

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
- **Two-stage micro-wrap.** Rust, Wasm and Solidity verify both production
  policies with the [n17 circuit](#stage-b-native-verifier). Recheck the
  contraction width and transaction budget for every new layout.
