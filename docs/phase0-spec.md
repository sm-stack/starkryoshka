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

**G1 scope.** The field, transcript, Merkle and schedule definitions here
supersede the corresponding sections of the archived implementation at
`b66be7f`. The downstream circuit, WHIR, deployment and measurement sections
describe that earlier implementation until G2 and G3 replace them.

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

Initialize the rate to zero and the capacity to
`[0x5354414745410002, domain >> 32, domain & 0xffffffff, 0]`.
Add each word to the next rate lane. Permute before absorbing beyond
the rate. To squeeze, add one plus the number of occupied rate lanes to
lane 12, permute and reset the cursor. To read a context digest, clone
the state, increment lane 15, squeeze and return lanes 0 through 3.

Each frame begins with `(op << 40) | (label_length << 32) | round`,
then a u32 count, then the label (up to 15 bytes). Pack labels and byte
payloads in seven-byte big-endian chunks with right zero padding.
The operations are bytes (0x10), digest (0x20), cubic elements (0x21),
base elements (0x22), cubic challenges (0x30), work (0x40) and indices
(0x50). Counts measure bytes, field elements, requested draws or work bits
as appropriate. A digest has four words. Each cubic squeeze returns up
to four consecutive coefficient triples. Query frames append the index
width. Use the low $k\le32$ bits of each rate lane, squeezing again on
$p-1$, since $2^k$ divides $p-1$. Work binds the high and low u32 nonce
halves in order and requires lane zero below $\lfloor p/2^w\rfloor$.

### Commitment and proof layout

Serialize all four digest lanes as canonical big-endian words. For leaf
index $i<2^{32}$ in tree $t$, initialize the capacity to
`[(0x4c45414600000000 XOR (t << 32)) | i, count, degree, 0]`, with degree
1 or 3. Add up to 12 successive base coefficients to the rate per
permutation, permuting at least once. Keep the first four lanes.

For an internal node concatenate its four ordered children. Add
`0x4e4f440000000000 | (t << 32) | depth` to lane 15, permute once and
add the first child to the first four outputs. Root depth is zero.
Consume missing children in level, parent and lane order. A four-way
level consumes two index bits. The level-9 setup frontier applies to
the binary Keccak suite only.

See the [G1 schedules](../soundcalc/README.md) for the proposed native
layout and the limits of its capacity estimate.

## Stage B native verifier

The [program](../crates/circuit-dsl/src/stage_b.rs) has one n17 Goldilocks
witness and four virtual columns $(X,A,B,Y)$ with one relation
$X^7+AB-Y=0$. Every row has one of five shapes.

| Row | X | A | B | Y |
| --- | --- | --- | --- | --- |
| S-box | input plus key | 0 | 0 | output |
| Product | 0 | left | right | output |
| Bit | 0 | $b$ | $1-b$ | 0 |
| Inverse | 0 | $x$ | witness | 1 |
| Assertion | 0 | 0 | 0 | difference |

Each linear expression references committed cells. Constants are multiples
of slot zero, which the PCS opens as one. Zero-pad the row domain. The
public policy fixes both inner schedules, the adapter ID, the key and the
output. An extension element is three base wires. The circuit has no limb
decomposition and no lookup.

#### Extension products

Multiply $a,b\in\mathbb{F}_p[u]/(u^3-u-1)$ in quotient form. Commit five
cells $c_0,c_1,c_2,t_0,t_1$ in an aligned octet and check
$a(x)b(x)=c(x)+(x^3-x-1)(t_0+t_1x)$ at $x\in\{0,1,-1,2,\infty\}$ with
five product rows. The right sides are $c_0-t_0$,
$c_0+c_1+c_2-t_0-t_1$, $c_0-c_1+c_2-t_0+t_1$,
$c_0+2c_1+4c_2+5t_0+10t_1$ and $t_1$. Both sides have degree at most four,
so five points determine the identity. The honest assignment uses the
schoolbook coefficients $p_0,\ldots,p_4$ with $t_0=p_3$, $t_1=p_4$,
$c_0=p_0+t_0$, $c_1=p_1+t_0+t_1$ and $c_2=p_2+t_1$. In the control
stream, an operand with more than 12 terms per coordinate is first
materialized as three cells with equality rows.

#### Inner replay

Replay the Stage A transcript, the Zerocheck and mask equations, the
fixed polynomials, the copy constraints and full WHIR verification over
the native width-sixteen Poseidon2 duplex. Fully constant permutations
are evaluated during compilation. Check nonzero values with inverse
witnesses. Constrain each bit by $b(1-b)=0$ and recompose the field element.

For work of $w$ bits, decompose both 32-bit nonce halves and lane zero
into $64-w$ bits. The low $32-w$ bits are unconstrained, so lane zero is
below $\lfloor p/2^w\rfloor=2^{64-w}-2^{32-w}$ exactly when its top 32
bits are not all ones. Each query lane gets a canonical 64-bit
decomposition whose high word is not $2^{32}-1$. This excludes $p-1$,
which the native sampler rejects. The circuit accepts first-try query
and OOD draws only and rejects either forbidden OOD set. In the
exceptional retry case an inner proof may verify natively but require
regeneration for wrapping.

#### Merkle paths

The prover expands the compact four-way multiproof into one path per
draw. Each path stops at a cap of sixteen digests at depth two. The
circuit hashes the cap once per tree. Each of the four depth-one nodes
comes from either the four cap digests or a witnessed upper node,
selected by a live bit. The resulting top must equal the committed root.
The leaf sponge absorbs the index bits in its capacity. At each level two
index bits route the running digest and three witnessed siblings by
conditional swaps, using three products per lane. A sixteen-way
multiplexer on the top four bits matches the cap, and the live bit of
the selected subtree must be one. Every index has a fixed number of rows
regardless of shared prefixes. Compact byte parsing and exact consumption
occur when assigning the trace. The circuit proves existence of
authenticated openings and does not take a compact byte string as a
public input.

#### Folds

Round 0 opens 32 base values per leaf. Write $m=m_1+8m_2$ for radix 4.
Commit the partial transforms $G[m_1][h \bmod 4]$ over $m_2$, then
combine them with the twiddles $\omega^{hm_1}$. Each fold coefficient
$D_h$ reads eight cells. Round 1 opens 16 extension values and uses the
radix-2 butterflies of the native `read_fold`. Each butterfly takes one
extension product by the inverse point and one by the coin.

| Inner mode | Cells | Rows | S-boxes | Products | Bits | Permutations | Blocks of 512 | Spare cells |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 111,785 | 105,907 | 84,450 | 17,928 | 2,454 | 563 | 223 | 19,287 |
| Zk | 117,410 | 111,170 | 88,800 | 19,104 | 2,262 | 592 | 256 | 13,662 |

The [stage test](../crates/wrapper-core/tests/stage_b.rs) pins these counts.
It also checks that no witness cell beyond the active prefix is nonzero
and that sampled mutations break the columns. The
[calculator](../soundcalc/soundcalc_wrapper/stages.py) projects 124,772
and 129,072 cells with a coarser model.

### Stage B opening and transport

Use full Keccak-256, NonZk, DirectEval and one tree per iteration.
The initial context hashes the tag `starkryoshka/stage-b/n17/v5/goldilocks`
with the inner mode and outer test flag, the 65 public bytes, and the
outer rate log as u32be, folds, queries, work and root under Init. Run the
degree-eight Zerocheck on 17 variables. Bind its context in
`stage-b/wiring/v2` and draw `columns` at zero. Combine the four terminal
values with $1,a,a^2,a^3$. The resulting claim is the WHIR value.

For the four fixed linear maps $M_i$, row challenge point $z$ and mixing
coin $a$, the prover derives the functional
$L=\sum_i a^i M_i^T \mathrm{eq}(z,\cdot)$ by running the transposed maps.
Verifiers evaluate its inner product with the WHIR terminal tensor through
the [compiled projection](#compiled-stage-b-projection). Each witness read
at $j$ becomes $\mathrm{eq}(r,j\bmod 512) f[\lfloor j/512\rfloor]$ for the
nine fold coins $r$ and 256 final coefficients $f$. This evaluates the
fixed setup without a setup commitment or LogUp.

The [production profile](../soundcalc/params/stage_b_n17_keccak.json)
uses $b_0=12$, JBR $m=3$, folds 5,4, domain halving, 18,14 queries
and 26,24 bits of work. The wire concatenates a 32-byte root, 3,360 bytes
for $17\cdot8+4$ extension elements, and the WHIR body. The test profile
reduces outer blowup, queries and work to 4, 4/3 and 8/8.

Terminal coefficient $j$ depends only on slots $512j$ through $512j+511$.
The honest trace leaves every block after the first 223 or 256 at zero.
The inner policy fixes the prefix length without a length field. The
prover checks that every omitted coefficient is zero. The verifier
restores zeros to 256 coefficients before absorbing `final`, grinding,
checking the claim, evaluating the polynomial or projecting. Expanding
a valid short proof yields a full proof with exactly the same
transcript, so the same JBR upper bound holds. NonZk saves 792 bytes.
Zk uses every block.

| Inner mode | Fast outer bytes | Production WHIR body | Production total bytes | KiB |
| --- | ---: | ---: | ---: | ---: |
| NonZk | 14,368 | 35,776 | 39,168 | 38.25 |
| Zk | 15,224 | 36,408 | 39,800 | 38.867 |

The calculator estimates 39,628 bytes on average and 40,440 at maximum
spread. With 164 ABI bytes and word padding, the all-nonzero Pectra
floors are 1,594,280 and 1,619,880 gas. The Glamsterdam floors at 64
gas per byte are 2,538,248 and 2,579,208.

The outer interactive bound is 129.445877 bits, with the Zerocheck term
at 184.705379. Stage A contributes 131.589943 or 129.445877 bits. Their
union is 129.151634 or 128.445877 bits without an independence
assumption. Keccak caps generic classical collision work at 128 bits.
The estimates assume the hash and grinding model. They do not establish
quantum security, noninteractive security or privacy for arbitrary inner
witnesses.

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

The offline [compiler](../soundcalc/soundcalc_wrapper/projection.py)
exports the four linear maps from the Rust circuit at zero and at each
of eight unit public lanes. Both uses of the public words go through
public wires, so the structure and term counts do not depend on the
statement. All nonlinear results are fresh committed slots. Consequently
each matrix entry is affine in the lanes.

#### Layout

The witness is a sequence of 512-slot blocks in the order control,
transcript permutations, round-0 query groups and round-1 query groups.
Every query group is block-aligned with the same internal layout. Each
block holds three permutations. Permutation $k$ puts the 64 S-boxes of
its first four full rounds at $128k$, the 64 of its last four at
$128k+64$ and its 22 partial S-boxes at $384+32k$. Each S-box output
and its gate row share an index. Extension products take five slots of
an aligned octet. Single cells fill the three spare slots of earlier
octets at positions fixed by a dry run, so the numbering depends only on
the schedule and mode.

#### Contraction

The row weight is $\rho(r)=\mathrm{eq}_{lo}(r\bmod 512)\,\mathrm{eq}_{hi}(\lfloor r/512\rfloor)$
and the witness weight is $w(x)=\mathrm{eq}(c,x\bmod 512)f[\lfloor x/512\rfloor]$.
Each permutation contributes the same interior wiring at its tile
offsets. Simulate that interior forward once per tile position on the
low tensors, including the external diffusion on the first and last
layers and the round keys. Group the permutations by block occupancy and
multiply by the high row weight and terminal coefficient. The remaining
sparse map is grouped by all indices except one digit. The compiler takes
the dot product in that digit and shares identical expressions. The
elimination order is column and public coefficient, low row bits, two
groups of low witness bits, middle row bits, the tile factors, the
terminal polynomial and the high row weights. The prover still applies the full transpose.
Rust checks the compiled contraction against the forward map on a
separate statement.

The compiler then reassociates products, emits long sums in chunks of
ten and schedules ready operations within a window of 48 nodes. It packs
them into the S3 bundle shapes within 2,048 registers of 11 bits.

| Inner | Live FMAs | Padded | Registers | Literals | Bundles | Words | Bytes | Pages |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 14,877 | 14,892 | 1,825 | 596 | 2,003 | 2,154 | 68,928 | 3 |
| Zk | 16,418 | 16,502 | 1,854 | 856 | 2,220 | 2,436 | 77,952 | 4 |

Proth191 S3 needed 11,048 and 13,174 live FMAs in three pages each.
The Zk map exceeds three pages by 138 words.

The projection costs one linear scan of the compiled bundles and
literals. With $q_i$ draws, path height $h_i$, fold width $2^{k_i}$ and
final length $F$, the remaining work is
$O(\log N + \sum_i q_i(h_i + q_i + 2^{k_i} + F + \log N))$ field and
hash operations. Here $F=256$ and queries are 18/14. The generator
processes the full graph offline. This analysis gives no width guarantee
for an arbitrary new circuit or a larger inner schedule.

### Fixed data and deployment

> The Solidity contracts and runtime sizes in this section implement
> Proth191 S3 at `b66be7f`. Step G3 ports them to the G2 map format.

The G2 maps are 68,928 and 77,952 bytes, or 2,154 and 2,436 words. Split
them into pages of 766 words (24,512 bytes). NonZk needs three pages and
Zk four. The register layout is the same. Registers 0..295 hold zero,
one, the 17 row challenges, the nine fold coins, the 256 terminal
coefficients, four column weights and eight public words, all as cubic
extension elements. Literals start at register 296 as big-endian 8-byte
base-field elements, four per word. The count must be a multiple of four
and every literal must be canonical. The bundle tags and 11-bit operand
encoding below are unchanged. The Rust [reference](../crates/wrapper-core/src/stage_b/projection.rs)
reads `contracts/src/generated/{nonzk,zk}.bin`, and `WrapperParams.sol`
records the generated page counts, word counts and ordered page digests.

Compile with Solc 0.8.28 and the checked-in Foundry profiles. Only
`StageBProjection` uses the legacy code generator with 10,000 optimizer
runs. The default via-IR profile applies to the other verifiers.
For each mode split `contracts/src/generated/{nonzk,zk}.bin` into
24,512-byte chunks. The map sizes are 61,888 and 72,896 bytes.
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
296 in big-endian 24-byte groups, padded with zeros to a multiple of
four literals. Each subsequent word uses bits 253–255 as the tag and
packs 11-bit addresses from the low bit up. A product is encoded as
destination and two sources. A dot stores destination, initial value and
one pair per term. Execute each bundle in order.

| Tag | Bundle |
| --- | --- |
| 0 | Seven products |
| 1 | Five one-term dots and one product |
| 2 | Three two-term dots and one product |
| 3 | Two four-term dots and one product |
| 4 | One ten-term dot |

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
| StageBProjection | 3,389 |
| NonZk data pages | 2 × 24,576 + 12,928 |
| Zk data pages | 2 × 24,576 + 23,936 |

### Production comparison

> The G2 measurements are in the [README](../README.md#production-comparison).
> The Goldilocks³ two-stage proofs take 22.611 + 39.494 s and 65.079 +
> 25.346 s, peak at 951,451,648 and 1,642,659,840 bytes, verify in 0.656
> and 0.700 ms and send 39,168 and 39,800 bytes. The Proth191 S3 tables
> below are kept for comparison.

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
| Two stages n17 | NonZk | 119.652 + 46.548 | 2,350,940,160 | 0.487 | 47,360 | 46.25 | 9,042,524 | 128.602930 |
| Two stages n17 | Zk | 174.199 + 59.150 | 2,463,678,464 | 0.525 | 47,744 | 46.625 | 9,878,812 | 128.204018 |

| Path | Mode | Tx B | Pectra actual mix | Pectra at 40/B | Glamsterdam at 64/B |
| --- | --- | ---: | ---: | ---: | ---: |
| One stage n16 | NonZk | 56,292 | 2,182,860 | 2,272,680 | 3,623,688 |
| One stage n16 | Zk | 62,468 | 2,504,810 | 2,519,720 | 4,018,952 |
| Two stages n17 | NonZk | 47,524 | 1,905,700 | 1,921,960 | 3,062,536 |
| Two stages n17 | Zk | 47,908 | 1,925,620 | 1,937,320 | 3,087,112 |

The outer proofs save 8,760 and 14,536 bytes over one stage.
The table above uses the Solidity reference for every Foundry call.
The S3 outer prover uses the same streaming schedule as S1 and S2.
The new tag and root change the query paths and nonce search. Timings
are single runs with some concurrent compilation.

| Inner | S2 outer s | S2 RSS B | S3 outer s | S3 RSS B | Terminal fields sent | Terminal bytes saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 33.481 | 1,553,907,712 | 46.548 | 1,553,383,424 | 233 of 256 | 552 |
| Zk | 27.024 | 1,566,720,000 | 59.150 | 1,561,296,896 | 249 of 256 | 168 |

The floors include 21,000 gas. Actual 4/16 calldata charges are
753,880 and 761,848 gas. Foundry forwards 15.5M gas with cold helpers.
The Osaka runs use `--hardfork osaka --enable-tx-gas-limit`.
The interactive JBR bounds assume the documented grinding model.
Generic classical collision security is capped at 128 bits by Keccak-256.

### Tarn core and trust boundary

> This subsection and its measurements describe the Proth191 S3 core at
> `b66be7f`. Step G3 ports Tarn to Goldilocks³.

The [facade](../contracts/src/StageBTarnWrapperVerifier.sol) implements the
same four-argument interface. It returns false for an unsupported adapter.
It fixes the mode, core address and three page addresses in
immutables. Deployment and every call check the core's EXTCODEHASH and
the ordered chain of page hashes. Only a successful static call returning
exactly one 32-byte word equal to one counts as acceptance.

The [Lean entry](../tarn/stage-b/src/Main.lean) implements `verify(bytes)`
with selector `0x8e760afe`. It checks zero call value, offset 32, the
exact padded length and zero padding. The inner payload is a 32-byte mode
word (0 or 1), key, output, the original proof, then the full ordered page
runtimes. Those pages add 62,080 or 73,088 bytes to the internal call
only. At depth $d$ from the root, at most $\min(2^d,q)$ nodes are active.
Summing twice the active parent counts less the active child counts
bounds the two sibling lists by 374 and 286 digests. The largest proof
is therefore 48,608 bytes, giving a maximum payload length of 121,792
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
lanes, 524 or 608 padded constants and 1,539 or 1,820 instruction words.
Logical map word $j$ is at byte $64+32j+64\lfloor j/766\rfloor$ in the
page region. The core skips the ABI headers and reads one bundle at
a time using CALLDATALOAD. Its local register array covers all 2,048
possible 11-bit addresses, including on arbitrary calls. The generated
programs use 1,612 and 1,721 registers. Each product and sum is reduced
with MULMOD and ADDMOD. The final residual must equal the projected value
times the WHIR batching challenge.

**Only the facade authenticates the program.** Never use a direct core
return as proof acceptance. The translation theorem establishes agreement
of the selected runtime with the Lean entry for every call in Tarn's
gasless EVM semantics. It assumes chain hash and precompile behavior.
The correctness of the verifier algorithm, the page compiler, deployment
and Solidity facade are separate obligations. Differential tests use the
Solidity reference interpreter and real Rust vectors. Osaka transactions
check gas, stack and memory feasibility on those inputs.

#### Solidity and Tarn measurements

S3-B keeps a single degree-six Zerocheck and a single witness tree.
The new layout aligns the inner verifier's repeated operations and
contracts their wiring directly. The v4 transcript binds the layout
change. Each table column uses a real production proof. S2 and S3
share a schedule but have different roots, nonces and Merkle paths.

| Metric | NonZk S2 | NonZk S3 | Zk S2 | Zk S3 |
| --- | ---: | ---: | ---: | ---: |
| Live FMAs | 21,128 | 11,048 | 25,990 | 13,174 |
| Map B before headers | 164,608 | 61,888 | 200,160 | 72,896 |
| Data pages | 7 | 3 | 9 | 3 |
| Proof B | 47,712 | 47,360 | 47,648 | 47,744 |
| Tarn revm core gas | 5,979,231 | 4,715,181 | 6,786,001 | 5,152,317 |
| Tarn Foundry verify gas | 6,321,441 | 4,785,937 | 7,261,368 | 5,243,421 |
| Tarn Osaka receipt gas | 7,134,614 | 5,594,069 | 8,075,520 | 6,059,100 |
| Tarn standalone deploy gas | 40,024,672 | 18,300,864 | 47,827,608 | 20,684,579 |

The combined projection loop fell from 59.2% to 48.6% of core gas.
Cold verification fell 24.3% and 27.8%. The 3.8M and 4.3M Foundry
targets and 4.6M and 5.2M Osaka targets remain unmet. Three pages per
mode also exceed the two-page target. The pages alone exceed the 12M
standalone deployment budget.

Osaka receipts include intrinsic gas and calldata. Ratios use the
actual Pectra byte mix and the 64 gas/byte Glamsterdam estimate.

| S3 inner | Foundry Solidity | Foundry Tarn | Osaka Solidity | Osaka Tarn | Tarn / Pectra | Tarn / Glamsterdam |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 9,042,524 | 4,785,937 | 9,870,208 | 5,594,069 | 2.935× | 1.827× |
| Zk | 9,878,812 | 5,243,421 | 10,714,042 | 6,059,100 | 3.147× | 1.963× |

The release command ran `tarn ship` through audit, then `tarn export --sol`.
Lean 4.36.0 checked 70 proof modules and the theorem
`∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (verify.asWords cd))`.
The exact axiom list was `[propext, Quot.sound]`. Both altered runtimes
were rejected. The compiled kernel type check and `leanchecker --fresh
AuditReplay` passed for the complete import closure. The runtime SHA-256
is `ff4065b06e0f41fc50c793e9ba1110f2b8f00dbffd8a11de9045286df45e937f`.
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
| StageBProjection | 3,389 | 893,581 | 893,615 |
| StageBWhirVerifier | 18,108 | 3,973,948 | 3,973,960 |
| StageBWrapperVerifier | 3,199 | 766,980 | 767,004 |
| StageBCore | 19,745 | 4,337,434 | 4,337,434 |
| StageBTarnWrapperVerifier | 1,516 | 405,792 | 405,828 |
| FrontierData pages | 62,080 / 73,088 total | 13,557,638 | 15,941,317 |
| Solidity standalone | | 22,288,035 | 24,671,784 |
| Tarn standalone | | 18,300,864 | 20,684,579 |

Both modes have two 24,576-byte pages. The tail is 12,928 bytes in
NonZk and 23,936 in Zk. All deployed runtimes meet EIP-170. The core
grew from 15,960 to 19,745 bytes while the facade shrank from 2,420
to 1,516. Deploying both facades with one core and all six pages costs
34,648,009 gas across nine transactions. Both implementations can use
the same S3 data pages. The page hashes differ from S2.

#### Profile-guided layout

Tarn v0.1.0-beta.1 at `7dfdba89cf34b5ce9296c695442741264a1a5208`
ranks layouts using the two production packets with equal weight.
With 10,000 optimizer runs, bounded layout and automatic splitting, 11
candidates passed the benchmark filter. Tarn selected the cascade layout
in a shared 19,745-byte runtime with no satellites. The fast build used
4,876,740 and 5,315,378 gas in revm. The table compares selected releases
and excludes the facade and transaction intrinsic gas.

| Metric | S2 | S3 |
| --- | ---: | ---: |
| NonZk revm gas | 5,979,231 | 4,715,181 |
| Zk revm gas | 6,786,001 | 5,152,317 |
| Combined copies | 6,522,835 | 5,453,764 |
| Compute | 4,416,007 | 2,520,397 |
| Memory | 969,930 | 624,510 |
| Control | 558,524 | 970,939 |
| Calls | 207,240 | 207,240 |
| Hash | 90,696 | 90,648 |
| Combined gas | 12,765,232 | 9,867,498 |
| Projection loop gas | 7,558,048 | 4,798,625 |
| Projection share | 59.2% | 48.6% |
| Constant loads | 277,911 | 135,840 |

The last three rows overlap the opcode categories. The projection loop
ran 3,359 iterations across the two packets, down from 9,424. Literal
loading fell from 1,971 to 1,132 iterations. Fewer operations saved
compute and copy gas, but the five bundle shapes increased dispatch
cost. The loop alone still accounts for nearly half the measured gas.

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
