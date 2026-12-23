# Security invariants

These are acceptance criteria for the [Phase 0 design](phase0-spec.md).
The [Phase 1D-2 mini-circuit](phase0-spec.md#phase-1d-2-mini-circuit)
uses a public deterministic permutation, including in masked mode. Its
adapter ID is a demonstration only. The inner zkVM verifier and a general
private-witness simulation proof remain release gates. Deploy the wrapper
only with the reviewed GKR and WHIR implementations. The deployment pins
their addresses, so supplying different code changes the trust assumptions.

## Soundness and proof of work

- Require **at least 128 bits of provable round-by-round soundness** under
  the Johnson bound regime (JBR) of [ethereum/soundcalc](https://github.com/ethereum/soundcalc).
  Pin the revision, theorem references and parameters. For each code rate
  $\rho$, check $(1-\rho)/2 < \theta < 1-\sqrt{\rho}$ and every applicable
  theorem hypothesis. The analysis chooses $\theta$ independently of proof data.
- Report each round's error $\epsilon_r$ and require
  $\min_r(-\log_2 \epsilon_r) \ge 128$ before rounding. Account for all
  relevant errors within a round, including batching, GKR/sumcheck degrees,
  lookup compression and poles, WHIR proximity and list sizes, folds, shifts,
  out-of-domain sampling (OODS), queries and the final check. Document the
  composition argument and any additional losses. Fail on missing terms,
  heuristic substitutions, unsupported parameter ranges or nonfinite results.
- In each OODS round sample uniformly outside the excluded sets of sizes
  $N$ and $|D|$. Use the conservative denominator **$|F| - N - |D|$** with
  that round's sizes. Check positivity before division. For two distinct
  degree-below-$N$ candidates the single-sample agreement probability is at
  most $N/(|F|-N-|D|)$. Account for all candidate pairs and justify
  independence before exponentiating for repeated samples.
- Production L1 query grinding requires **26 leading zero bits at R0 and
  24 at each R1+** in the full `Grind` digest (Stage A off-chain Poseidon2
  grinding uses pinned even per-mode budgets: **18/16 bits** for NonZk and
  **22/22 bits** for Zk, verified under the composed 128-bit JBR union).
  Verify the nonce against the current
  state and round. Credit grinding only to the challenge it protects under
  the applicable theorem. The separate `fast` profile is test-only. Bind it
  to a distinct parameter digest and reject it in production, including on L1.
- The **128-bit post-quantum** target also requires a separate analysis of
  Fiat–Shamir in the quantum random oracle model, hash security, grinding and
  composition with the inner proof. The [upstream scope](https://github.com/ethereum/soundcalc/blob/aa654545cf8ce168d08a585a0e05876580e8bb21/README.md#non-interactive-vs-interactive-security)
  covers the interactive argument. A passing JBR report alone cannot establish
  the end-to-end claim. Track the inner proof's own security assumptions and
  any extra wrapping stage explicitly.

## Binding and verification

- Pin the allowed adapter, circuit, verification parameters, hash suite and
  setup root. Reject unsupported IDs and versions. Constrain the inner proof
  to accept the exact public key and public-values hash bound at initialization.
  Treat the proof and every witness-provided index, flag and length as untrusted.
- Pin `SetupMode` alongside `WrapMode` in the v2 wrapper parameter digest.
  DirectEval requires one tree and zero setup root, frontier and PCS setup
  values. Check the fixed MLEs independently, including the identity table
  $\sum_i 2^i r_i$ and each periodic Poseidon2 selector or constant block.
  CommittedTree requires two trees and a trusted setup root. Never fall back
  between these modes. The PCS transcript also binds the batch size.
- For the native mini-circuit, fix the 12 gate-row bits, the eight gate
  columns, the 512-slot blocks and the mask block below the gated half.
  Authenticate each returned evaluation at the correct packed point.
  Enforce the logical $2^{16}$ capacity including mask slots. Exclude those slots from circuit data, ordinary openings and
  zero-padding constraints. Recompute budgets if the layout changes.
- Enforce the [canonical wire format](phase0-spec.md#encoding-and-domain-separation).
  Reject noncanonical field elements, missing or extra bytes, oversized counts,
  counter wraparound and out-of-bounds reads before use. Check exact lengths
  before Yul calldata loads, which can silently zero-pad. Bound allocations
  and loops by verified parameters. Reject malformed inputs without panicking.
- Use full **32-byte Ethereum Keccak-256** throughout the L1 suite. SHA3-256
  has different padding. Never truncate commitments, compare partial digests
  or accept a proof-selected hasher. Keep tags, framing, labels, state updates,
  counters and rejection sampling identical across implementations. Derive
  each challenge after the corresponding commitments are fixed.
- Check canonical residues after arithmetic, account for carries and require
  nonzero divisors. Both stages are native over Goldilocks³, so no limb or
  range decomposition remains. An EVM verifier may accumulate unreduced
  64-bit products in a 256-bit word only under a proven bound below
  $2^{256}$, reducing modulo $p$ before any comparison, encoding or hash.
  Enforce the pinned Poseidon2 parameters and full FRI checks.
- In sumcheck, enforce the round count, degree bounds and
  $q_i(0)+q_i(1)=c_i$ before updating $c_{i+1}=q_i(r_i)$. Check the terminal
  evaluation against the layer wiring and authenticated openings. Constrain
  all padding, selectors, lookup tables and multiplicities. Reject zero
  lookup denominators and verify the LogUp-GKR terminal identities.
- Verify WHIR domain sizes, coset shifts, fold relations, OODS identities
  and final degree/evaluation checks. Authenticate every requested opening
  at its derived index. Preserve query multiplicities when sharing paths.
  Enforce ordered children, exact depths and complete consumption of siblings.
  Bind the setup frontier to its expected code hash, length, offset and root.
  Never substitute a setup entry for a dynamic commitment.

## Two-stage verification

- Pin the Stage A circuit and privacy policy, the adapter, both public
  words, the Stage B witness root and the published Stage A values before
  deriving row challenges. The WHIR point claim is slot zero, which must
  hold the first program key word. Recompute the direct functional from
  the fixed layout, including all constants and public inputs.
- Check all four lanes of every derived Poseidon2 digest. Expand the
  compact proof into full paths and enforce each path at the
  transcript-derived address, including repeated draws. Decompose each
  index lane into canonical base-four digits, excluding $p-1$, and require
  the low digits of each work output to be zero.
- Never reuse a challenge across dependent prover messages. Bind the last
  coefficient vector before grinding and the ordered folded answers before
  the terminal batching coin. Include the extra sumcheck error in Stage A
  and sum both interactive bounds before rounding. Report generic hash
  work separately. Stage B is public regardless of the inner policy.
- Pin the outer tag `starkryoshka/stage-b/air/v1/goldilocks3`, both
  generated schedules and the Stage A capacity. The only outer policy is
  public, with one witness tree and no setup openings. Bind the root and
  every public value before `alpha`. Verify the WHIR residual against the
  direct functional times the batching coin. A successful WHIR replay
  alone is insufficient.
- The Stage A transcript has no labels or counts, so its initial capacity
  must bind the whole script: circuit, gates, schedule, mode and policy.
  Never reuse that channel for a protocol whose message lengths depend on
  proof data. Leaf and node hashes omit the index, tree and depth, which
  is sound only because the policy fixes every tree height and leaf width
  and the transcript binds each root in a fixed position.
- Stage B publishes the Stage A challenges and terminal values. Pin each
  to its transcript cell with a linear claim. Reject every degenerate OOD
  point and private coin that the native verifier rejects, before using
  them. The circuit accepts first-try index draws only.
- Keep the 252 constraints, 12 selectors, 89 openings and the claim order
  identical in Rust, Solidity and Lean. The calculator charges $(251+11+88)/p^3$
  for the Zerocheck and the largest batching power plus one over $p^3$
  for the functional. Recompute both whenever a constraint, opening or
  claim changes. Cells outside the used rows and columns are free, so no
  constraint or claim may read them.
- Chains need no per-query constants. The counters and three flags force
  the route at every row, and both flags of the last chain row are zero.
  Check that every claim names the exact row and column of the cell it
  links, including repeated draws, the work rows and round-one corrections.
- Streaming must preserve absolute leaf indices, tree identifiers, depths
  and left-to-right sibling order. Compare roots and complete proof bytes
  with dense NTTs. Recompute missing lower levels from the same coefficients.
  Keep the 32-byte Keccak digests at every depth.
- Treat GPU schedules as estimates only. Charge each nonzero folding work
  entry separately. Never use their bounds to authorize CPU proofs.
- For the [Tarn path](phase0-spec.md#tarn-core-and-trust-boundary), use
  the facade as the sole public acceptance boundary. The raw core takes
  the mode from its caller. Require the full return word to equal one.
  Check both proof modes against the Solidity reference. Prove every
  unreduced accumulation bound in Lean rather than silencing checked
  arithmetic. Repeat the fresh kernel audit after any Lean or build
  input change.
- The Tarn core is a bundle that calls satellites at fixed CREATE2
  addresses. A static call to an account without code succeeds, so the
  facade constructor must compare the code hash of the core and of every
  satellite with the generated pins. Regenerate the pins with the bundle.
  Deploy the satellites before the facade, and never accept a bundle whose
  satellite set differs from the pins. The translation theorem assumes the
  verified code at each address.
- Require cold verification in a separate transaction from deployment.
  The [production comparison](phase0-spec.md#production-comparison)
  reports both n16 and n17 benchmarks and the [deployed sizes](phase0-spec.md#solidity-reference-and-deployment).
  Enforce the 15M call budget and 2^24 transaction cap including
  intrinsic gas and calldata on both production vectors. Re-measure
  after any compiler, schedule or layout change.

## Zero knowledge

Pin the [dual wrap mode](phase0-spec.md#dual-wrap-mode) in the parameter
digest and the seven-part Init frame. Only 0 (public) and 1 (private) are
defined. Reject an unexpected mode before accepting any proof. No retry
under a different mode or the six-part primitive frame is allowed.
Mode 0 offers no outer privacy guarantee. For mode 1 require the following
before accepting a circuit.

- Use the generated `EXPANDED_MIN_BLINDING_DOF` for the verified schedule and
  `ZkBlindingBudget::new` on the independent WHIR mask dimension. Reject
  missing or undersized budgets. Recompute for the actual number of terminal
  claims, OOD points, folded queries, final coefficients and extra openings.
  Reserve masks for the enclosing PIOP separately. Never reuse masks.
- For unified single-WHIR masking, sample every sumcheck coefficient before
  committing the witness. Use fresh OS randomness independent of the paired
  WHIR masks. The two families share no variables. Bind the root, exact
  disjoint layout, statements and multiplicities before any GKR coin.
  Check each Boolean sum and terminal mask evaluation via the deferred
  obligations. Combine only verified reductions in pinned order, with a
  nonzero merge coin after all responses. Require the resulting linear
  claim alongside all point claims in the one opening of that same root.
  In dual mode bind the corresponding setup scalar before $\alpha,\beta$.
  The new beta term has degree at most 64. Account for the extra merge
  challenge and the setup mixing error in the algebraic union.
- Check the PCS response matrix on independent WHIR masks using the combined
  point and sparse weights at absolute logical indices. Include the support
  blocks and propagate through the actual folds. Independence alone cannot
  certify the rank or hide the enclosing protocol's nonlinear disclosures.
  The current protocol exposes terminal evaluations and lookup fractions.
  Keep private inputs out until these disclosures are covered by a simulation
  argument or hidden by an additional protocol.
- For fixed public inputs and every permitted adaptive history, build the
  observation matrices over the exact field. Include every round, all
  polynomials, correlations between mask uses, and private terminal claims.
  A private linear response with a zero mask row fails unless constant
  across allowed witnesses.

Enable ZK mode only with an explicit masking argument. Count independent
random field elements after constraints and reuse. For linear observations
$y=Aw+Br+c$ of witness $w$ and uniform masks $r$, compute the **exact rank
over $F$** of the joint observation matrix for every allowed query pattern.
Restrict $A$ to witness differences consistent with the same public statement.
Require $\operatorname{rank}([B\;A])=\operatorname{rank}(B)$ so every secret
variation lies in the mask image. With $m$ independent mask variables the
remaining degrees of freedom are $m-\operatorname{rank}(B)$. Track conditional
rank across rounds, repeated openings, folds, OODS values and sumcheck messages.
Account separately for nonlinear leakage, commitment hiding and adaptive
queries. Raw randomness counts alone cannot certify ZK.

If the rank test holds, each allowed witness translates the uniform
distribution on the same image of $B$. Its linear view has statistical
distance zero even when no mask dimensions remain. The exact elimination
helper `check_mask_rank` checks one supplied pair of matrices. A few tested
histories cannot certify a circuit. Bound the sum of exceptional-history
probabilities and all other statistical simulation errors by $2^{-128}$
over the entire proof. For example, a nonzero degree-$D$ minor over
independent uniform field challenges fails with probability at most $D/p$.
Justify the distribution, adjust for exclusions and union-bound every event
before using that estimate. Account separately for nonlinear lookups,
adaptive challenges, commitments and the hash model. A binding Merkle root
alone provides no statistical hiding theorem.

Draw fresh independent masks for every proof from `OsRng` or its direct OS
source `getrandom`. Sample 8 big-endian bytes and redraw on values
$\ge p$. Fail closed on entropy failure. Never accept a seed or deterministic
RNG in private proving. Private fixtures use synthetic public test tables
and freeze one OS-random proof for reproducible verification.
Keep secrets and masks out of logs and proof metadata.

The [WHIR prover](../crates/whir/src/rank.rs) checks a sufficient
full-row-rank condition for the PCS field responses for the realized
coins. It can conservatively abort for degenerate points. The verifier
checks the public budget and algebraic relations. It cannot enforce
prover entropy or infer privacy from a valid proof. The public claims
themselves are outside the hiding guarantee. A full statistical ZK
claim still needs an analysis of Fiat–Shamir conditioning, abort
probabilities, the nonlinear hash view and integration with GKR and
LogUp-GKR. Do not treat the private profile as a certified ZK wrapper.

## Parity and release gates

- Require three-way parity among the prover, default `no_std` Rust verifier
  and Solidity/Yul verifier. Share vectors for field boundaries, public inputs,
  transcript states, rejection retries, PoW, indices, roots, openings and
  final decisions. Include valid proofs and mutations of every component.
  Both verifiers must reject malformed proofs and mismatched statements.
- Run `cargo check --workspace --all-targets`, `cargo test --workspace` and
  `cargo clippy --workspace --all-targets -- -D warnings`. Keep verifier
  dependencies free of default `std` and prover features. Exercise the prover
  configuration separately.
- Require zero warnings from `forge build` and `forge lint`, and passing
  `forge test`. Check deployed runtime bytecode with `forge build --sizes`.
  Every contract, including each generated helper and frontier data contract,
  must fit **EIP-170 ≤ 24,576 B**, including metadata and any data prefix.
  Measure final linked artifacts with production compiler settings.
- `make ci` runs parameter verification, Python tests, code generation drift
  checks and the Rust and Foundry gates. The [calculator](../soundcalc/README.md)
  uses provisional circuit budgets. Replace them with measured circuit counts,
  check the parity suite and measure deployed bytecode before release.
