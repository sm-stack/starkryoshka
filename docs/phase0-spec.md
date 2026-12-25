# Phase 0 · starkryoshka

The wrapper proves on Ethereum L1 that a selected zkVM verifier accepts an inner
STARK for a specific guest key and public-values hash. The inner proof is a
witness. The outer system uses multilinear GKR, sumcheck, LogUp-GKR and WHIR
over Goldilocks and its cubic extension. The first L1 hash suite is full 32-byte Keccak-256.

This document specifies the design. Task 1 supplies type boundaries, an ABI
and build checks. The [Task 2 calculator](../soundcalc/README.md)
checks candidate schedules under explicit circuit budgets. The [field crate](../crates/field/src/lib.rs)
implements the arithmetic and transforms. The [security invariants](security-invariants.md)
apply before any production security claim.

## Field and domains

**Scope.** Every section describes the Goldilocks³ implementation. The
Proth191 implementation is archived at `b66be7f`. Its S3 measurements
appear only in the comparison tables.

| Quantity | Goldilocks v2 |
| --- | --- |
| Base field | $p=2^{64}-2^{32}+1$, `0xffffffff00000001` |
| Representation | Canonical unsigned 64-bit integer strictly below $p$ |
| Extension | $E=\mathbb F_p[u]/(u^3-u-1)$, order $p^3$ |
| Generator | $g=7$ in the base field |
| Two-adicity | 32 in both fields |
| Wire formats | `Fp` is 8 bytes, `Ef` is 24 bytes |

Use big-endian words. The encoding of $a+bu+cu^2$ is
`be64(a) || be64(b) || be64(c)`. Reject the entire value if any coefficient
is at least $p$. Multiplication uses $2^{64}=2^{32}-1$ and $2^{96}=-1$
in the base field. Reduce the cubic product with $u^3=u+1$ and $u^4=u^2+u$.
The [field certificate](../soundcalc/soundcalc_wrapper/field.py) checks
the prime divisors of $p-1=2^{32}\cdot3\cdot5\cdot17\cdot257\cdot65537$,
the order of 7 and the Frobenius identities $u^{p^3}=u$, $u^p\ne u$.
The cubic therefore divides a square-free polynomial whose irreducible
factors have degree one or three, and it does not split into linear factors.

For $0\le k\le32$, use $\omega_k=7^{(p-1)/2^k}$, with
$\omega_{32}=$ `0x185629dcda58878c`. Evaluate low-degree-first
coefficients at $s\omega_k^i$ in increasing index order. The default
shift $s=7$ lies outside all two-adic subgroups. Its odd-order component
survives repeated squaring. Both transforms use base-field twiddles.
Round 0 commits the base-field witness and setup on base-field cosets.
Folded leaves, OOD answers, sumcheck messages, challenges and the final
polynomial use the cubic extension. For Zk, budget up to three independent
base-field observations per extension response.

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
`H(Init, [ASCII "starkryoshka/params/v2", sessionBase, mode])`.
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
   send all $2^{\nu_M}$ coefficients (a caller may fix a zero suffix,
   which is then implicit), absorb `closing` at $i$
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

Concatenate only the sent items, using 8-byte base-field leaves in Round 0,
24-byte extension values elsewhere, 32-byte digests and big-endian nonces. Reject any unread or missing bytes. For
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

Use the canonical encodings above for all field messages. The schedule
fixes each payload type. Keep all 32 bytes of every Keccak-256 digest,
including leading zero bytes. Never reduce a digest for storage or equality.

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
| `01` | `Init` | ASCII `starkryoshka/v2`, stage ID, suite ID, mode byte, parameter digest, setup root, public statement |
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
For `Absorb`, a vector of fields is one message of $8m$ base or $24m$ extension bytes for $m$ elements
in order, with no inner lengths. An empty vector is one empty message.

- **Bytes and fields.** Start each call with draw index 0 and retry index 0.
  A byte challenge accepts all 32 bytes immediately. For a field challenge,
  parse the first 24 bytes as three canonical big-endian coefficients. If any
  coefficient is $\ge p$ or the extension element fails the prescribed filter (e.g. OODS exclusion), increment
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

### Field permutation

The reference is `p3-goldilocks` 0.8.0, functions
`default_goldilocks_poseidon2_12` and `default_goldilocks_poseidon2_16`.
Width 12 is the application helper. Stage A uses width 16, rate 12 and
four capacity lanes. Both use $x^7$ since $\gcd(7,p-1)=1$. Apply initial
external diffusion, four external rounds, 22 internal rounds and four
external rounds. Add a constant before each active power, then diffuse.
Only lane zero is active in internal rounds. This costs 118 and 150
S-boxes respectively. The four-word digest has 32 wire bytes. Its generic
birthday exponent is $2\log_2 p$ (approximately 128). This estimate is
separate from the algebraic error bound.

Generate keys as in [poseidon2.py](../soundcalc/soundcalc_wrapper/poseidon2.py).
Initialize the 80-bit Grain state by concatenating unsigned MSB-first
values `1:2, 0:4, 64:12, width:12, 8:10, 22:10` and thirty ones, where
each suffix gives the bit width. Shift out the first bit and append the
XOR of old positions 62, 51, 38, 23, 13 and 0. Discard 160 steps. Read
appended bits in pairs, retaining the second exactly when the first is
one. Assemble 64-bit candidates MSB first, discarding candidates at least
$p$. Assign accepted keys in round order and ascending active lane order.

External diffusion multiplies each four-lane column by the matrix with
rows `[2,3,1,1]`, `[1,2,3,1]`, `[1,1,2,3]`, `[3,1,1,2]`. Add the sum of
all resulting columns to every column. Internal diffusion adds the
all-ones matrix to a diagonal whose common prefix is
`[-2,1,2,1/2,3,4,-1/2,-3,-4]`. Append `[1/4,-1/4,1/8]` at width 12 or
`[1/8,1/16,1/32,-1/8,-1/16,-1/32,1/2^32]` at width 16. Fractions use
field inverses. Both Rust permutations have full Plonky3 test vectors.
An adapter must separately pin its ZisK version and check its vectors.

### Field transcript

The channel is an overwrite-mode duplex with 12 rate and 4 capacity lanes.
Every message starts a fresh block. Up to twelve lanes replace the rate,
padded with zeros, and one permutation follows. A long message takes
several blocks. The twelve output lanes hold four extension challenges
in order. Drawing past them processes an empty block. A new session
continues from the four capacity lanes, which are also the context digest.

The state holds no labels, counts or operation tags. The policy fixes the
whole sequence of messages and draws, so the
[initial capacity](../crates/wrapper-core/src/stage_a.rs) must bind its
description. `StageATranscript::description` hashes the length-prefixed
parts of that description from the capacity
`[0x5354414745410003, parts, 0, 0]`. A byte part starts with its length
and packs seven big-endian bytes per lane. Never use this channel for a
protocol whose message lengths depend on proof data.

Work absorbs the canonical nonce as one lane and requires the low $w$ bits
of output lane zero to be zero, which consumes the first triple. Since
$2^w$ divides $p-1$, this has probability $2^{-w}(1+(2^w-1)/p)$. The
calculator inflates the Stage A bound by that factor. Each query index
takes the low bits of the first lane of one triple and redraws on $p-1$.

### Commitment and proof layout

Serialize all four digest lanes as canonical big-endian words. A leaf is
an overwrite sponge with capacity `[0x4c45414600000001, 0, 0, 0]` and
twelve base lanes per block. A node concatenates its four ordered children,
adds `0x4e4f444500000001` to lane 15 and permutes once. Both add the first
four input lanes of the last permutation to its first four output lanes.

Neither hash includes the leaf index, the tree number or the depth. The
policy fixes the height and the leaf width of each tree and the transcript
binds each root in a fixed position. The path bits bind the index, so
the capacity only separates leaves from nodes. Consume missing children in
level, parent and lane order. A four-way level consumes two index bits.
The level-9 setup frontier applies to the binary Keccak suite only.

See the [G1 schedules](../soundcalc/README.md) for the query counts.
The framing change does not alter the WHIR schedule or its error terms.

## Stage B native verifier

Stage B proves that the Stage A verifier accepts. Its witness is a
[trace](../crates/circuit-dsl/src/stage_b.rs) of 2,048 rows by 64
Goldilocks columns. Slot $\text{row}+2048\cdot\text{column}$ of one n17
multilinear polynomial holds each cell. There is one Keccak witness tree
and no setup commitment, preprocessed column, permutation argument or
lookup. Unused rows and columns are zero in an honest trace. No constraint
reads them, so their values are free.

The Stage A challenges, terminal values and roots are public values of
the Stage B proof. Each is then a field constant during verification. This
makes every relation between distant rows linear in the committed cells,
so one batched linear functional replaces a wiring argument. They are the
Fiat–Shamir outputs and prover messages of a proof that is zero knowledge
in private mode, so publishing them reveals nothing beyond that proof.
The [privacy limits](security-invariants.md#zero-knowledge) of Stage A
still apply.

#### Rows

Permutation $i$ occupies rows $3i$ to $3i+2$. The states below follow
each linear layer.

| Row | Columns |
| --- | --- |
| $3i$ | input 0–15, full rounds one to three 16–63 |
| $3i+1$ | full round four 0–15, 22 partial S-boxes 16–37, round five 38–53, input carry 54–57 |
| $3i+2$ | rounds six to eight 0–47, chain state 48–53 and 58–60, input carry 54–57 |
| Fold row | leaf 0–47, $x^{-1}$ and four squarings 48–52, folded value 53–55 |
| Term row | $x$, $x^4$, $x^{16}$ 0–2, $x^{32},\ldots,x^{65536}$ 3–14, 32 base-four digits 15–46, inverse 47, two partial products and their product 48–56 |

The transcript comes first. One authentication chain per draw follows,
round zero before round one, each with its leaf blocks and then its
levels. Repeated draws repeat the chain. One fold and term pair per draw
and one pair per work check end the trace.

| Inner | Transcript | Chains | Permutations | Used rows | Claim powers |
| --- | ---: | ---: | ---: | ---: | ---: |
| NonZk | 105 | 534 | 639 | 1,995 | 1,679 |
| Zk | 137 | 509 | 646 | 2,008 | 1,506 |

#### Constraints

The [constraint polynomial](../crates/circuit-dsl/src/stage_b/air.rs) has
252 constraints of total degree at most eight including one public
selector. The rows open their own 64 columns, 20 columns of the next row
and five columns three rows ahead. All twelve
[selectors](../crates/circuit-dsl/src/stage_b/select.rs) are arithmetic
progressions of rows with step two or three. The verifier evaluates
their multilinear extensions from prefix sums by residue.

Three Boolean-constrained flags drive a chain. Absorb steps keep the
capacity and count down the remaining blocks. Route steps select the child
at the two low bits of the remaining index, multiply the coset point by
the matching power of the domain generator and count down the levels. The
remaining flag ends the chain, where the digest must equal the public root
and the next chain starts. The counters force each flag, so no
per-query constant is needed. Both flags of the last chain row are pinned
to zero.

A fold row proves $x\cdot x^{-1}=1$ and applies the native WHIR fold to
the whole leaf with the public coins. A term row evaluates
$\prod_t(1+c_t(x^{2^t}-1))$ as two products. It decomposes the transcript
lane into 32 base-four digits. Their upper 16 may not form $2^{32}-1$,
which makes the decomposition canonical and also excludes $p-1$, as the
native sampler does. The circuit has no redraws. If Stage A redraws an
index the outer prover fails and Stage A must be proved again.

#### Linear claims

The [claims](../crates/circuit-dsl/src/stage_b/claims.rs) have one fixed
order. They pin the public words, the initial capacity, both roots, every
published challenge and terminal value to their transcript cells. They
fix the first and last chain rows and check the Stage A Zerocheck, the
WHIR sumcheck chain with its terminal identity and the final polynomial.
For each draw they link the leaf, the answer, the coset point and the
index lane between the transcript, the chain and its query rows. A work
check links the nonce output and requires its low digits to be zero.

The verifier rejects the OOD points and the private coins that the native
Stage A verifier rejects. The
[stage test](../crates/wrapper-core/tests/stage_b.rs) checks that
mutated cells, publics and claims fail.

### Stage B opening and transport

Use full Keccak-256, NonZk and one tree per round. The Init context
hashes `starkryoshka/stage-b/air/v2/beep`, the inner mode and outer test
flag, the 65 public bytes, the BEEP schedule (domains $2^{22}$ and
$2^{21}$, work 21 and 21, queries 14 and 10), the Stage A schedule and
the root. The [BEEP](../crates/beep/src/lib.rs) out-of-domain samples
come next: four points $z_t\in E$ (`beep/z0`), then five row coins
$\beta_t\in E^5$ per point (`beep/b0`, coin $s$ of point $t$ at index
$5t+s$). The prover sends one combined answer per point,
$y_t=\sum_i\prod_s\beta_{t,s}^{i_s}\,\mathrm{row}_i(z_t)$ over the
bits $i_s$ of the row index (`y0`, 96 bytes). Then absorb the public
values as `publics`, draw `alpha` and eleven row coins `rho`.

Batch the constraints with powers of $\alpha$. The Zerocheck keeps
$\mathrm{eq}(\rho,\cdot)$ outside the round polynomial. Each of the eleven
rounds sends the coefficients $c_1,\ldots,c_8$ and updates the claim by
$\sum_k c_k(r^k-\rho_j)$. This enforces the sum rule without sending
$c_0$. Then send the 89 openings and draw `delta`. Its powers batch the
openings and all linear claims into one functional. The slot-zero claim,
the first word of the program key, joins the batch at $\delta^{1768}$.

BEEP commits the $2^{17}$-entry table as 32 rows of 4,096 coefficients,
each encoded on a public random domain $D_0\subset\mathbb{F}_p$ of
$2^{22}$ points (rate $2^{-10}$). A point is the first eight bytes of
`keccak256("starkryoshka/beep/domain/v1" || round || index)` shifted
right by one bit: a uniform 63-bit word, below $p$ without reduction.
The soundness proof averages over these words and tolerates up to eight
repeated points; a test checks that the production domains have none. Leaves are the 32 base values of one
point, eight bytes each. Five sumcheck folds of the row bits give 4,096
extension values, which are recommitted as 32 rows of 128 coefficients
on $D_1$ of $2^{21}$ points (rate $2^{-14}$) with 24-byte leaves. After
$z_1$, its row coins and `y1`, 21 bits of work and fourteen round-0
queries, the coin $\gamma$ batches the folded round-0 answers and the
query values into the claim. Five more folds end in the final polynomial
of 128 coefficients, sent in the clear, then 21 bits of work and ten
round-1 queries. A sumcheck message is $(c_0,c_2)$, from which the
verifier recovers $c_1$, followed by one split value $e_1$ per DEEP
point: the answer restricted to the rows whose current bit is one. With
that bit's coin $\beta$ the other half is $e_0=y-\beta e_1$, and the
answer folds to $e_0+r(e_1-e_0)$ at the sumcheck coin $r$, with no
inversion. The folded round-0 answers enter the $\gamma$ batch, and the
folded round-1 answers must equal the final polynomial at the $z_1$
points.

The functional is folded at the ten BEEP coins. A claim term reads one
of 1,024 equality weights, the product of two 32-entry tables, and at
most 64 of the 128 final coefficients (index row/1024 plus twice the
column). Openings one or three rows ahead use the shifted equality
kernel, a carry recursion over the ten bits.

| Inner | Root | Public values | DEEP `y0` | Rounds and openings | BEEP body | Total B | KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 32 | 1,408 | 96 | 4,248 | 28,944 | 34,728 | 33.91 |
| Zk | 32 | 1,480 | 96 | 4,248 | 28,784 | 34,640 | 33.83 |

The body varies with the number of distinct queries and shared Merkle
siblings. It holds both rounds of sumcheck messages (144 bytes each: two
coefficients and four splits), the round-1 root and `y1` (96 bytes), the
two nonces, both multiproofs and the final polynomial.

#### Unconditional soundness

The [Lean proof](../tarn/stage-b/soundness/BeepSoundness.lean) bounds the
Stage B acceptance probability, averaged over the two public random
domains, with no hypothesis. In the random oracle model the domain words
$x_0, x_1$ (63-bit points) are uniform; the committed word and the prover
may depend on them. A domain word is bad when some interleaving of the
code has more than $L=2^{96}$ codewords agreeing with a word on
$20{,}000$ points of $D_0$ or $942$ points of $D_1$ (about $4.88\rho$
and $7.36\rho$, 1% above the worst band budgets the certificates need).
[Beep/Domain.lean](../tarn/stage-b/soundness/Beep/Domain.lean) bounds the
bad words by $2^{-258}+n^{18}/2^{567}$ per round: the first term is the
Dual-LP occupancy count of
[recursion.fast](https://github.com/Layr-Labs/recursion.fast) (ePrint
2026/2930, the BEEP authors), vendored under
[Recmo/](../tarn/stage-b/soundness/Recmo) (Apache-2.0); the second covers
words with more than eight repeated positions, which lose at most eight
points of agreement. The occupancy count is driven by band certificates
for both codes, `Beep/Certs/Round0.lean` and `Round1.lean`, which
[scripts/beep_dual](../scripts/beep_dual/gen.py) generates (float column
generation, then exact rounding to the checker's integer semantics, with
at most two worker processes) and the kernel checks with `decide +kernel`.
The certificates handle 32-row interleaving natively: the marked family of
the occupancy argument counts interleaved lanes, so no reduction to a
single RS code is needed.

On good domains the kernel checks combined-row DEEP pretender elimination
($m=4$ points, each with its own split claim through every fold; the
multilinear row weights cost $(K-1+k)/|F|$ per point), all ten folds, the PIOP (Zerocheck, constraint batching, the $\delta$
batch), round-1 batching and both query phases with work, and composes
them with the exact Stage A rationals of soundcalc. The axioms are
`propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`, no
`native_decide` and no custom `axiom`.
[Params.lean](../tarn/stage-b/src/Params.lean) holds the shared constants
and [soundcalc](../soundcalc/soundcalc_wrapper/beep.py) recomputes the same
rational from it.

The field is proved in Lean as well
([soundness/Refine](../tarn/stage-b/soundness/Refine), Phase B7a).
`goldilocks_prime` is Lucas' test with witness 7, using kernel-checked
binary powering. `poly_irreducible` reduces $X^p$ modulo $u^3-u-1$ in the
kernel and refutes a root with an explicit Bézout identity. `card_F` gives
$|F_p[u]/(u^3-u-1)|=p^3$. `beep_stage_b_sound_concrete` instantiates the
theorem on this field, with the protocol's embedding of 63-bit domain
words, so its only remaining hypothesis is that the model has no valid
trace. `Refine.Packed` shows that the verifier's packed register operations
compute in that field: the `src/` definitions themselves, compiled
unchanged by a `StageBSrc` library.

Phase B7b (partial) proves stages of the verifier, loops and buffers
included, for any hash. An accepted challenge is a canonical register
(`challenge_coin`), and a domain point is `embed63` of a 63-bit word
(`point_embed`). For `sumcheck_spec` and `sumcheck_refines`, the verifier's
round polynomials have $c_1=v-2c_0-c_2$, so they pass `Beep.runOk`, and the
stored claim and answers are `Beep.runV` and `Beep.runY` over the stored
coins. `combine_spec` gives the round-one batching. `round1_spec` gives
the round-one points, row coins and answers. `at3_spec` and `checks_z1`
show that the final polynomial evaluates at each $z_1$ point to the folded
answer. Part 2, without Mathlib (`RefineRaw.lean`), proves the other
stages at word level: query sampling with its work flag, sort and dedup
(`sampleQueries_spec`), the leaf folds (`leaves0_spec`, `leaves1_spec`),
the Merkle ascent (`ascend_spec`: when the flag holds every queried path
ends at the one node left, after $\mathrm{alone}+((h-\mathrm{alone})\,\&\,31)$
levels, which is $h$ whenever two queries differ), `opening`, `deep0`,
`terminal`, `load`, `fields`, `evaluate` and `checks`, and
`finalStage_leaves`: a set flag means the packed final polynomial's value
word at each round-one point below the count is the folded round-one
leaf. In $F$ (`Refine/Glue.lean`), the slot power is $\delta^{1768}$ and the
`weights` table is the multilinear $\mathrm{eq}$ table of its coins, with exact
limbs.

**End to end (Phase B7c).** The bytecode bridge (`tarn/stage-b/bridge`)
imports the generated Tarn project and recompiles the refinement against its
`Sources`. `Bridge.bytecode_refines_beep` holds for an arbitrary
`Chain.hash`. A call on which the deployed `Verified.code` returns `res`,
with its satellites pinned, satisfies three things:

* it returns `[1]`;
* it is an accepting `verify` (`verify cd = .ok [1]`);
* for the arrays `A` of its run (`Refine.Decode.Run`, which `Bridge.verify_run`
  extracts from `verify`), the verifier of the game accepts:

$$\texttt{Beep.accept}\big(\texttt{withDomains}(\texttt{concreteModel}\,S,\ \texttt{embed63},\ x_0,\ x_1),\ \mathit{Pr},\ U,\ \omega\big).$$

Here $S$, $\mathit{Pr}$, $U$, $\omega$, $x_0$ and $x_1$ are the statement,
prover, round-zero word, coins and query domains read off the transcript
(`Refine/Decode.lean`). `Bridge.run_det` shows they do not depend on the
choice of `A`.

`Refine.Acc.accept_of_run` proves all eight conjuncts of `accept` from the
word-level stage specs, read in $F$:
* the PIOP check;
* both sumcheck runs with their claims, and both proofs of work;
* the terminal weight check $\langle W^{\mathrm{end}}_1, P_f\rangle =
  v^{\mathrm{end}}_1$, which is `Functional.project` plus the point and
  query terms of `Final.final`, against the entry's last `require!`;
* the final polynomial at the round-one points and queries.

The model is defined by the verifier's own formulas:
* `Term` is the batched AIR of `Air.lean`;
* `Op` is the opening kernels of `Functional.kernels`;
* `ClaimW` and `claimVal` are the coefficients of `Functional.project` and
  `Claims.claimValues`;
* `hBool` and `hDeg` are proved.

`Refine.Acc.run_sound` (`soundness/`) puts this on the event the soundness
theorems bound. If $S$ has no valid trace, the accepting event of
$(S,\mathit{Pr},U)$ has density at most `epsTotal` over uniform domains and
coins, and the composed Stage A + Stage B errors are below
$0.89\cdot2^{-128}$.

The bridge does not import the bound itself: its certificate modules peak
above the 3.8 GB build budget. Both packages compile the same `Refine`,
`Beep` and `src/` files at the same Tarn revision.

Axioms:
* `Verified.bytecode`: exactly `[propext, Quot.sound]`.
* Every bridge and refinement theorem: at most
  `[propext, Classical.choice, Quot.sound]`.

There is no `sorry`, `native_decide`, custom `axiom` or `extern`.

The one step not proved in Lean is **Fiat–Shamir**. The bound is over
uniformly random domains and coins, while `verify` derives them from Keccak
of the transcript. Reading the theorem as "an accepted call is unlikely for
a false statement" therefore assumes the random-oracle model for the hash.

The list size forces $m=4$: the fold term needs
$e^3|F|^m\ge|F|^3L^3(K-1+k)^m$, which with $m=3$ allows only
$L\le2^{44}$, far below what the certificates reach at the agreements the
queries can afford. With $m=4$, $e_0=2^{49}$ and $e_1=2^{42}$.

| Term | Bits |
| --- | ---: |
| DEEP round 0 / 1 | 528.0 / 547.8 |
| PIOP | 180.95 |
| Folds round 0 / 1 | 140.68 / 147.68 |
| Round-1 batching | 187.83 |
| Queries round 0 / 1 (with work) | 128.97 / 132.22 |
| Bad domains round 0 / 1 | 171.0 / 189.0 |
| Stage B union | **128.828112** |
| Composed with Stage A NonZk / Zk | **128.189655 / 128.227189** |

The bounds assume the hash and grinding model. Keccak caps generic
classical collision work at 128 bits. They do not establish quantum
security, noninteractive security or privacy for arbitrary inner
witnesses.

### Streaming the BEEP commitments

The [prover](../crates/beep/src/prover.rs) never materializes a codeword.
It evaluates each block of domain points with a transposed
subproduct-tree multipoint evaluation of all 32 rows, hashes the leaves
and drops the block. The opened leaves are recomputed at the end. The
[verifier](../crates/beep/src/verifier.rs) is `#![no_std]` and
allocation-free, with fixed scratch for the Merkle multiproofs.

### Solidity reference and deployment

The reference [wrapper](../contracts/src/StageBWrapperVerifier.sol)
replays the transcript and the Zerocheck, then calls
[StageBAir](../contracts/src/StageBAir.sol) for the constraint value and
[StageBClaims](../contracts/src/StageBClaims.sol) for the claim values
and the functional. [StageBBeepVerifier](../contracts/src/StageBBeepVerifier.sol)
draws the DEEP points and replays the BEEP opening; the wrapper then
checks the residual against the functional at the final polynomial.
[StageBShape](../contracts/src/StageBShape.sol) fixes both layouts. There is no data contract, page chain or setup root.
Deploy the three helpers once, then
`StageBWrapperVerifier(mode, air, claims, pcs)` per inner mode.

Compile with Solc 0.8.28 and the checked-in Foundry profile.

| Deployed component | Runtime B |
| --- | ---: |
| GkrVerifier (one stage) | 13,259 |
| N16WhirVerifier (one stage) | 20,581 |
| StageBWrapperVerifier | 8,699 |
| StageBAir | 13,293 |
| StageBClaims | 24,093 |
| StageBBeepVerifier | 12,585 |

### Production comparison

DirectEval, Apple M4 Pro, 12 cores and 24 GB RAM. The two-stage rows use
an n16 inner circuit and a public n17 outer circuit. Only the outer proof
goes to L1. Each time pair is Stage A followed by Stage B on that same
inner proof. Both include grinding. Peak RSS is the larger of the two
process peaks. Rust verification averages ten replays of the outer proof.

| Path | Mode | Prove s | Peak RSS B | Rust ms | Proof B | KiB | JBR union bits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Proth191 one stage n16 | NonZk | 48.50 | 829,456,384 | 2.52 | 56,120 | 54.80 | 128.251214 |
| Proth191 one stage n16 | Zk | 40.33 | 1,158,725,632 | 9.19 | 62,280 | 60.82 | 128.075425 |
| Proth191 S3 two stages | NonZk | 119.652 + 46.548 | 2,350,940,160 | 0.487 | 47,360 | 46.25 | 128.602930 |
| Proth191 S3 two stages | Zk | 174.199 + 59.150 | 2,463,678,464 | 0.525 | 47,744 | 46.625 | 128.204018 |
| Goldilocks³ G3 two stages | NonZk | 3.578 + 7.016 | 859,701,248 | 0.794 | 41,552 | 40.58 | 128.555081 |
| Goldilocks³ G3 two stages | Zk | 16.992 + 5.982 | 860,274,688 | 0.921 | 41,816 | 40.84 | 128.603618 |
| G3 + BEEP Stage B (`951cad6`) | NonZk | B only: 8.587 | 534,069,248 | 0.692 | 33,288 | 32.51 | 128.960110 † |
| G3 + BEEP Stage B (`951cad6`) | Zk | B only: 7.243 | 534,069,248 | 0.816 | 33,712 | 32.92 | 129.024736 † |
| G3 + BEEP Stage B, unconditional | NonZk | B only: 34.118 ‡ | 497,729,536 | 0.663 | 40,136 | 39.20 | 129.109705 |
| G3 + BEEP Stage B, unconditional | Zk | B only: 25.170 ‡ | 497,041,408 | 0.847 | 40,080 | 39.14 | 129.181570 |
| G3 + BEEP Stage B, B6 combined-row DEEP | NonZk | B only: 6.388 § | 526,434,304 | 0.655 | 34,728 | 33.91 | 128.189655 |
| G3 + BEEP Stage B, B6 combined-row DEEP | Zk | B only: 6.696 § | 525,385,728 | 0.766 | 34,640 | 33.83 | 128.227189 |

† Conditional on the list-decoding hypothesis `h_ld` of the B1 proof,
which the [unconditional proof](#unconditional-soundness) removed; the
other bounds are unconditional (JBR for WHIR, Lean for BEEP). The
conditional rows prove Stage B over the checked-in Stage A proofs on 12
threads (one process for both modes, so one RSS peak); a second run took
7.97 s and 7.21 s. ‡ The unconditional rows run one process per mode on
2 rayon threads (capped to share the machine) and reproduce both
checked-in vectors byte for byte. Stage A is unchanged. § The B6 rows
run one process per mode on 12 rayon threads over the checked-in Stage A
proofs; a second run took 6.68 s and 6.66 s. Other jobs kept the load
average at 5–7, so these are not idle-machine times. Both reproduce the
checked-in vectors byte for byte.

A later prover speed pass (README, "Prover speed pass") keeps every
proof above byte for byte. It brings the B6 Stage B times to 4.19–4.35 s
NonZk and 5.37–6.37 s Zk, with peak RSS of 572–578 MB. Stage A NonZk
takes 4.26–4.49 s and Zk 16.2 s. Each was measured back to back against
`494480b` (6.87–6.90 s, 8.62–10.01 s, 5.17–5.24 s and 18.0 s) under a
load average of 8–24.

The Goldilocks³ rows are single runs after the safe-Rust prover pass and
Stage A PoW tuning. The NonZk Stage A and Stage B proofs matched the
checked-in vectors byte for byte. Zk Stage A draws fresh masks, so its
50,056-byte inner proof gave a 41,816-byte outer proof (the checked-in
Zk outer vector is 42,200 bytes; fewer or more shared Merkle siblings
account for the size variance).

Proving is 15.7 and 10.2 times faster than the Proth191 S3 sums. Peak
RSS falls by 63% and 65% from S3 (150.8 MB / 622.7 MB in Stage A,
peaking at ~860 MB in Stage B). Rust verification takes about 1.7× as
long as in S3, mainly for the 252 constraints and the claim walk.

| Path | Mode | Tx B | Pectra actual bytes | Pectra at 40/B | Glamsterdam at 64/B |
| --- | --- | ---: | ---: | ---: | ---: |
| Proth191 S3 two stages | NonZk | 47,524 | 1,905,700 | 1,921,960 | 3,062,536 |
| Proth191 S3 two stages | Zk | 47,908 | 1,925,620 | 1,937,320 | 3,087,112 |
| Goldilocks³ G3 two stages | NonZk | 41,732 | 1,676,600 | 1,690,280 | 2,691,848 |
| Goldilocks³ G3 two stages | Zk | 42,372 | 1,703,190 | 1,715,880 | 2,732,808 |
| G3 + BEEP Stage B | NonZk | 33,476 | 1,347,830 | 1,360,040 | 2,163,464 |
| G3 + BEEP Stage B | Zk | 33,892 | 1,364,140 | 1,376,680 | 2,190,088 |
| G3 + BEEP Stage B, B6 | NonZk | 34,916 | 1,404,470 | 1,417,640 | 2,255,624 |
| G3 + BEEP Stage B, B6 | Zk | 34,820 | 1,401,200 | 1,413,800 | 2,249,480 |

The G3 transaction rows use the checked-in proofs. The floors include
21,000 gas. A floor is a lower bound on transaction cost, never an
additional charge. The interactive JBR bounds assume the documented
grinding model. Generic classical collision security is capped at 128
bits by Keccak-256.

### Tarn core and trust boundary

The [facade](../contracts/src/StageBTarnWrapperVerifier.sol) implements
the same four-argument interface and returns false for an unsupported
adapter. It fixes the mode and the core address. Every call checks the
core's EXTCODEHASH against `STAGE_B_CORE_HASH`, then makes one static
call. Only a successful call returning exactly one 32-byte word equal to
one counts as acceptance.

The [Lean entry](../tarn/stage-b/src/Main.lean) implements `verify(bytes)`
with selector `0x8e760afe`. It checks zero call value, offset 32, a length
of at most 65,536, the exact padded length and zero padding. The payload
is a 32-byte mode word (0 or 1), key, output and the original proof. The
core decodes every field canonically, replays the Keccak transcript,
checks the Zerocheck rounds, evaluates the 252 constraints and the twelve
selectors at the row point, evaluates every claim, and runs the full
BEEP check: both DEEP rounds, the ten sumcheck folds, both nonces, both
multiproofs with canonical leaves and the final polynomial at the
$z_1$ points, the round-1 leaves and the round-0 terms. It then evaluates
the functional on the final polynomial and requires the residual to
equal that value. The final cursor must equal
the payload length.

Registers hold an extension element as three 80-bit limbs at bits 160,
80 and 0. Products reduce each limb with MULMOD. Sums of reduced values
are plain additions. Packed lane words place lanes at bit 134. The
[bound theorems](../tarn/stage-b/src/Bounds.lean) prove every unreduced
accumulation and subtraction bias in Lean, so no wrapped or unchecked
arithmetic depends on an informal bound.

Tarn splits the program into a bundle of four contracts. The main
contract replays the transcript, the Zerocheck and BEEP, and checks the
final polynomial. It calls each satellite at a fixed CREATE2 address
with a zero salt. The satellites evaluate the constraints, the claims
and the functional. The translation theorem covers the whole
bundle under the assumption that each address holds the verified code.

**The facade must check every satellite at deployment.** A call to an
account without code succeeds and returns nothing, which an unchecked
caller may read as a result. The constructor therefore calls
`stageBCoreReady`, which compares the code hashes of the core and of
every satellite with the generated pins. A CREATE2 address commits to its
creation code, and the runtimes cannot self-destruct or change, so one
check at deployment remains valid. The per-call check covers only the
core. Deploy the bundle with the generated
[deployment library](../contracts/src/generated/tarn/StageBCoreDeploy.sol)
before the facade.

**Only the facade is a public verifier.** The raw core reads the mode
from the caller. Never use a direct core return as proof acceptance.
The translation theorem establishes agreement of the runtime with the
Lean entry for every call in Tarn's gasless EVM semantics. It assumes
chain hash and precompile behavior. The correctness of the verifier
algorithm, deployment and Solidity facade are separate obligations.
Differential tests use the Solidity reference and real Rust vectors.
Osaka transactions check gas, stack and memory feasibility on those inputs.

#### Solidity and Tarn measurements

Each column uses the checked-in production proof of that inner mode.
The core gas is the execution of a direct call to the main contract in
revm with Osaka rules, excluding intrinsic and calldata gas. Foundry
measures the cold facade call. `make tarn-osaka` deploys everything on
a fresh Osaka Anvil with transaction gas limits enabled, checks for a
true return and sends one verification transaction per implementation.
Execution gas there is the traced total less intrinsic and calldata gas.

| Metric | NonZk WHIR | NonZk BEEP cond. | NonZk BEEP B5 | NonZk BEEP B6 | Zk WHIR | Zk BEEP cond. | Zk BEEP B5 | Zk BEEP B6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Tarn core execution gas, revm | 3,452,830 | 2,901,928 | 3,165,722 | 3,066,832 | 3,687,745 | 3,135,412 | 3,395,079 | 3,271,375 |
| Tarn Foundry verify gas | 3,495,908 | 2,934,792 | 3,206,949 | 3,101,365 | 3,731,679 | 3,168,752 | 3,436,221 | 3,305,794 |
| Tarn Osaka execution gas | 3,468,308 | 2,914,663 | 3,180,714 | 3,080,026 | 3,703,446 | 3,148,279 | 3,410,049 | 3,284,538 |
| Tarn Osaka receipt gas | 4,151,548 | 3,466,395 | 3,841,582 | 3,654,414 | 4,397,322 | 3,706,535 | 4,069,857 | 3,857,618 |
| Solidity Foundry verify gas | 11,790,174 | 13,237,466 | 14,467,357 | 14,191,074 | 12,978,735 | 14,435,348 | 15,639,477 | 15,369,335 |
| Solidity Osaka execution gas | 11,790,054 | 13,240,891 | 14,470,105 | 14,194,357 | 12,977,981 | 14,438,731 | 15,642,231 | 15,372,627 |
| Solidity Osaka receipt gas | 12,473,294 | 13,792,623 | 15,130,973 | 14,768,745 | 13,671,857 | 14,996,987 | 16,302,039 | 15,945,707 |
| Transaction bytes | 41,732 | 33,476 | 40,324 | 34,916 | 42,372 | 33,892 | 40,260 | 34,820 |
| Pectra floor, actual bytes | 1,676,600 | 1,347,830 | 1,620,670 | 1,404,470 | 1,703,190 | 1,364,140 | 1,618,020 | 1,401,200 |
| Glamsterdam floor, 64 gas/B | 2,691,848 | 2,163,464 | 2,601,736 | 2,255,624 | 2,732,808 | 2,190,088 | 2,597,640 | 2,249,480 |
| Tarn receipt / Pectra floor | 2.476× | 2.572× | 2.370× | 2.602× | 2.582× | 2.717× | 2.515× | 2.753× |
| Tarn receipt / Glamsterdam floor | 1.542× | 1.602× | 1.477× | 1.620× | 1.609× | 1.692× | 1.567× | 1.715× |

The WHIR columns are the G3 release before the BEEP drift, the
conditional columns `951cad6`, the B5 columns the unconditional schedule
at `5af178a` (four DEEP points with 32 row answers each, 14 and 10
queries, 63-bit points), and the B6 columns the combined-row DEEP
schedule with work 21 and 21. Against B5 the Tarn core costs 3.1% and
3.6% less: the row-answer folds and 5,952 bytes of DEEP hashing go away,
while 40 more coins and four split folds per sumcheck round are added.
Inlining the extension-field product at 50 hot call sites saves about
40k more and needs a third satellite. A one-reduction round-1 leaf fold
saves about 9k. A fused eight-point evaluation of the final polynomial
was 20–45% more expensive under the optimizer than eight separate Horner
passes and was dropped. The largest unchanged cost is the constraint and
claim evaluation (about 1.0M gas). The Solidity reference costs 20.4%
and 18.4% more than WHIR: it decodes the BEEP body with generic loops.

The Solidity reference evaluates the constraints and claims with generic
loops and memory arrays. It serves as the differential oracle and is not
tuned for gas.

| Contract | Runtime B | Deployment gas |
| --- | ---: | ---: |
| StageBCore main | 23,368 | 5,110,397 |
| Satellite, constraints | 15,893 | 3,482,669 |
| Satellite, claims | 9,927 | 2,196,221 |
| Satellite, functional | 15,696 | 3,444,113 |
| StageBTarnWrapperVerifier | 932 | 271,399 |
| StageBAir | 13,293 | 2,925,855 |
| StageBClaims | 24,093 | 5,261,874 |
| StageBBeepVerifier | 12,585 | 2,773,388 |
| StageBWrapperVerifier | 8,699 | 1,940,060 |
| Tarn standalone, one mode | | 14,504,799 |
| Solidity standalone, one mode | | 12,901,177 |

All runtimes meet EIP-170. Both facades share one bundle. The Zk facade
costs 12 more deployment gas because of its mode byte.

`make tarn-ship` ran `tarn build` and `tarn ship` with Tarn
v0.1.0-beta.1 at `7dfdba89cf34b5ce9296c695442741264a1a5208` and Lean
4.36.0. Lean checked 276 proof modules and the compositional bundle theorem

```
∀ cd (pin0 : cd.chain.codeAt 0xc066…de04 = ArtifactSat0.code)
     (pin1 : cd.chain.codeAt 0xad5d…0de9 = ArtifactSat1.code)
     (pin2 : cd.chain.codeAt 0x6f85…45f3 = ArtifactSat2.code),
  Tarn.Runs cd Verified.code (Tarn.Outcome.of (verify.asWords cd))
```

with exactly the axioms `[propext, Quot.sound]`. Both tamper checks
rejected altered runtimes. The kernel replay passed, and the audit found
the 23,368-byte runtime identical to `Verified.code`. A fresh
`leanchecker` replay of all modules passed. All 18 bound
theorems in `Tarn.toml` use `[propext, Quot.sound]` or no axioms. The
main runtime SHA-256 is
`b365bf17f6e0bc0415ba207e34c0b7c4ab0848f0377d6981eacfe73ede951ce0`.
The project contains no handwritten Yul.

#### Profile-guided layout

The build uses `split = "auto"` with at most four contracts,
`inline = "never"`, bounded layout and 10,000 optimizer runs, ranking
candidates on both production packets with equal weight. The 64,515-byte
monolith became a main contract and three satellites. Split PGO improved
the combined revm gas of the two packets from 8,142,678 to 6,338,207.
All 19 trial layouts were accepted by the bundle proof. A satellite runs
its stage on a private array allocated inside a total array transform and
copies back only its results. Each contract keeps its own copies of the
small field frames, so no call crosses contracts inside a hot loop.

| Metric | Proth191 S3 | Goldilocks³ G3 |
| --- | ---: | ---: |
| NonZk core gas, revm | 4,715,181 | 3,452,830 |
| Zk core gas, revm | 5,152,317 | 3,687,745 |
| Contracts | 1 | 3 |
| Runtime bytes | 19,745 | 62,284 |
| Data pages | 3 per mode | 0 |
| Standalone deployment gas, NonZk | 18,300,864 | 13,886,042 |
| Standalone deployment gas, Zk | 20,684,579 | 13,886,054 |

Removing the pages cut standalone deployment by 24% and 33% even though
the code tripled.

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
  policies with the [n17 trace](#stage-b-native-verifier), and the Tarn
  bundle verifies both on L1. Recheck the row budget, the error terms and
  the transaction budget for every new layout.
