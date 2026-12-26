# starkryoshka

## Phase 1 mini-circuit

The [Goldilocks circuit](docs/phase0-spec.md#phase-1d-2-mini-circuit)
proves one width-twelve Goldilocks Poseidon2 permutation natively, with
no limb decomposition and no lookup.
All four policies use one WHIR opening over 65,536 logical entries. ID 0
selects this demo only. It does not verify a zkVM proof. Both inputs and
outputs are public. Read the [privacy limits](docs/security-invariants.md#zero-knowledge)
before using masked mode.

Replay the saved fast fixtures without proving. The Wasm runner uses Node
and the Rust `wasm32-unknown-unknown` target.

```sh
cargo run --release -p starkryoshka-cli --no-default-features -- verify-e2e fast
make wasm-e2e
forge test --match-contract 'Wrapper(E2E|Negative)Test' -vv
```

To regenerate a case, use
`cargo run --release -p starkryoshka-cli -- emit-e2e fast direct-zk`.
Cases are `direct`, `direct-zk`, `tree` and `tree-zk`. The profiles are
`fast` (insecure, queries 4/3/2 and 8-bit grinding) and `n16` (generated
JBR schedule, queries 26/22/18 and grinding 26/24/24). Both keep the same
circuit, domain sizes and Keccak-256 commitments. The verifier pins the
profile and both policies. The fast Solidity subclasses live only in tests.

Run `make bench-e2e PROFILE=fast` to replace all four fast fixtures and
measure them. The separate, expensive production-schedule command is
`make bench-e2e PROFILE=n16`. It runs the CLI's `bench-e2e` subcommand,
times each child process with `/usr/bin/time -l` on macOS, replays the
new files with the release verifier built without prover features, calls
the Solidity ABI with `WRAPPER_N16=true` and prints runtime sizes.
Prover timing covers trace construction, commitments and proving.
Process peak RSS includes fixture serialization and replay. Each private
proof uses fresh OS entropy, so proof length and gas can change.

### Fast fixture measurements

The Phase 1 tables in this section were measured on Proth191 at `b66be7f`.
The regenerated Goldilocks³ fixtures have different sizes. Their timing
and gas measurements are pending.

One Apple M4 Pro run with the v3 circuit. These measurements apply only
to the checked-in test parameters. Sizes are bytes and include a separate
32-byte witness root in each total. Rust verification excludes JSON decoding.

| Setup | Mode | Prove (s) | Peak RSS (B) | Verify (ms) | Zerocheck | LogUp | WHIR | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 2.160877792 | 880558080 | 2.067792 | 1536 | 6912 | 10520 | 19000 |
| DirectEval | Zk | 4.344769417 | 1086832640 | 8.945458 | 1584 | 7488 | 13816 | 22920 |
| CommittedTree L9 | NonZk | 3.298329292 | 1052295168 | 2.040125 | 1536 | 6912 | 12720 | 21200 |
| CommittedTree L9 | Zk | 6.813383209 | 1464991744 | 8.988958 | 1584 | 7488 | 16400 | 25504 |

Foundry measures gas around the external call, with cold helper contracts.
Transaction bytes include selector, ABI fields, dynamic length and padding.
Calldata uses 4/16 per zero/nonzero byte. Floors include 21,000 intrinsic
gas. Pectra uses 10/40 per byte and Glamsterdam models a uniform 64.
The floor is a lower bound on transaction cost, never an additional charge.

| Setup | Mode | Verify gas | Tx bytes | Calldata gas | Pectra | Pectra at 40/B | Glamsterdam |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 5883876 | 19172 | 272336 | 701840 | 787880 | 1248008 |
| DirectEval | Zk | 9140035 | 23108 | 365696 | 935240 | 945320 | 1499912 |
| CommittedTree L9 | NonZk | 5846804 | 21380 | 307556 | 789890 | 876200 | 1389320 |
| CommittedTree L9 | Zk | 9142597 | 25668 | 406560 | 1037400 | 1047720 | 1663752 |

### Production n16 measurements

Apple M4 Pro, v3 mini-circuit, 26/22/18 queries and 26/24/24-bit grinding.
The proof components and totals are in bytes. Each total includes the
32-byte root. The same timing and calldata conventions apply as above.

| Setup | Mode | Prove (s) | Peak RSS (B) | MiB | Verify (ms) | Root | Zerocheck | LogUp | WHIR | Total | KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 48.50 | 829,456,384 | 791 | 2.52 | 32 | 1,536 | 6,912 | 47,640 | 56,120 | 54.80 |
| DirectEval | Zk | 40.33 | 1,158,725,632 | 1,105 | 9.19 | 32 | 1,584 | 7,488 | 53,176 | 62,280 | 60.82 |
| CommittedTree L9 | NonZk | 33.47 | 922,386,432 | 880 | 2.64 | 32 | 1,536 | 6,912 | 62,480 | 70,960 | 69.30 |
| CommittedTree L9 | Zk | 12.36 | 1,437,335,552 | 1,371 | 9.21 | 32 | 1,584 | 7,488 | 68,688 | 77,792 | 75.97 |

| Setup | Mode | Foundry verify gas | Tx bytes | Pectra | Pectra at 40/B | Glamsterdam |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 9,712,176 | 56,292 | 2,182,860 | 2,272,680 | 3,623,688 |
| DirectEval | Zk | 14,010,316 | 62,468 | 2,504,810 | 2,519,720 | 4,018,952 |
| CommittedTree L9 | NonZk | 10,237,469 | 71,140 | 2,773,720 | 2,866,600 | 4,573,960 |
| CommittedTree L9 | Zk | 14,582,111 | 77,956 | 3,123,190 | 3,139,240 | 5,010,184 |

For the production schedule, deploy the reviewed `GkrVerifier` and
`N16WhirVerifier(mode, root, data)`, then
`WrapperVerifier(mode, setup, gkr, pcs)`. Use zero root and zero data
address in DirectEval. In CommittedTree deploy `FrontierData` with the
16,384 raw frontier bytes for that mode. The constructor returns a STOP
prefix and the payload, so the deployed length is 16,385 bytes. The
PCS reconstructs the root and the wrapper checks the circuit-specific
root. Verify the helper implementations before pinning their addresses.

## Two-stage mini-circuit wrapper

Step G3 completes the move of both stages to Goldilocks³, using
$p=2^{64}-2^{32}+1$ and the cubic extension $X^3-X-1$. The
[off-chain wrapper](docs/phase0-spec.md#stage-a-inner-wrapper) uses
width-sixteen Goldilocks Poseidon2 with rate 12 in an overwrite duplex,
four-way Merkle trees and DirectEval. Stage B proves a
[narrow trace](docs/phase0-spec.md#stage-b-native-verifier) of the
Stage A verifier. It has 2,048 rows of 64 base columns at n17, 252
constraints of degree at most eight, and one Keccak witness tree. The
Stage A challenges are public values, so every link between rows is a
linear claim. One batched functional covers the claims and the 89 row
openings. This removes the compiled projection and all of its data
pages. Rust, `#![no_std]` Wasm, the Solidity reference and the formally
verified Tarn bundle verify both production policies. Stage B always
uses public mode. Its opening is now
[BEEP](docs/phase0-spec.md#stage-b-opening-and-transport), a row-matrix
Reed–Solomon commitment on public random domains of $2^{22}$ and
$2^{21}$ points with combined-row out-of-domain sampling, folds 5 and 5,
a 128-coefficient final polynomial, 14 and 10 queries and 21 and 21 bits
of work. Its 128-bit soundness is
[proved unconditionally](#beep-stage-b-unconditional-soundness) in Lean,
in the random oracle model, averaged over the random domains. The G3
table below is the WHIR release before that change.

The table compares the archived Proth191 S3 release at `b66be7f` with G3.
Both use the production schedules. Gas figures use the checked-in proofs.

| Metric | NonZk S3 | NonZk G3 | Zk S3 | Zk G3 |
| --- | ---: | ---: | ---: | ---: |
| Stage B trace | 98,146 gate rows | 2,048 × 64 | 109,060 gate rows | 2,048 × 64 |
| Projection data pages | 3 | 0 | 3 | 0 |
| L1 proof B | 47,360 | 41,552 | 47,744 | 42,200 |
| Composed JBR bits | 128.602930 | 128.555081 | 128.204018 | 128.603618 |
| Prove s, Stage A + Stage B | 119.652 + 46.548 | 3.578 + 7.016 | 174.199 + 59.150 | 16.992 + 5.982 |
| Peak RSS B | 2,350,940,160 | 859,701,248 | 2,463,678,464 | 860,274,688 |
| Rust verification ms | 0.487 | 0.794 | 0.525 | 0.921 |
| Tarn core execution gas, revm | 4,715,181 | 3,452,830 | 5,152,317 | 3,687,745 |
| Tarn Foundry verify gas | 4,785,937 | 3,495,908 | 5,243,421 | 3,731,679 |
| Tarn Osaka receipt gas | 5,594,069 | 4,151,548 | 6,059,100 | 4,397,322 |
| Solidity Foundry verify gas | 9,042,524 | 11,790,174 | 9,878,812 | 12,978,735 |
| Solidity Osaka receipt gas | 9,870,208 | 12,473,294 | 10,714,042 | 13,671,857 |
| Tarn contracts | 1 | 3 | 1 | 3 |
| Tarn standalone deployment gas | 18,300,864 | 13,886,042 | 20,684,579 | 13,886,054 |
| Transaction bytes | 47,524 | 41,732 | 47,908 | 42,372 |
| Glamsterdam floor at 64 gas/B | 3,062,536 | 2,691,848 | 3,087,112 | 2,732,808 |

Tarn core gas falls by 26.8% and 28.4%, and the cold Foundry call by
27.0% and 28.8%. Proving is 15.7 and 10.2 times faster than S3. The
proofs are 5,808 and 5,544 bytes smaller and the composed bounds stay
above 128 bits. Two numbers got worse. Rust verification is about 1.7×
slower, and the Solidity reference costs 30.4% and 31.4% more gas. The
reference uses generic loops and serves as the differential oracle.
The Zk proof time and RSS are single runs with fresh masks.

### BEEP Stage B (unconditional soundness)

Stage B replaces its WHIR opening with BEEP. The
[Lean proof](tarn/stage-b/soundness/BeepSoundness.lean) bounds the
Stage B acceptance probability, averaged over the two public random
domains, by $2^{-128.83}$, and the composed error by $2^{-128.19}$
(NonZk) and $2^{-128.23}$ (Zk), **with no hypothesis**. The list size
$L=2^{96}$ of both random RS codes (agreements of 20,000 and 942 points,
about $4.88\rho$ and $7.36\rho$, every interleaving of up to 32 rows) is
proved from kernel-checked Dual-LP band certificates. The occupancy method
and its checker come from
[recursion.fast](https://github.com/Layr-Labs/recursion.fast) @ `caad977`
(ePrint 2026/2930, by the BEEP authors), vendored under
[Recmo/](tarn/stage-b/soundness/Recmo) under Apache-2.0. Our own generator
in [scripts/beep_dual](scripts/beep_dual) produces the certificates
reproducibly. Domain words with no certificate witness or more than eight
repeated points add $2^{-171}$ and $2^{-189}$. The proof uses only
`propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no
`native_decide`, no custom `axiom`. The Tarn core stays on
`[propext, Quot.sound]`.

The B6 schedule sends one combined answer per DEEP point instead of 32
row values. Each of the four points comes with five row coins, and the
answer is the multilinear combination of the rows at that point. Every
sumcheck message carries one split value per point, so each point keeps
its own claim through all ten folds, which is what the Lean fold argument
needs; the verifier derives the other half by subtraction, with no
inversion. A single batched combination would need mutual correlated
agreement, a conjecture at these agreements. The row weights cost
$(K-1+k)/|F|$ per point, so the round-0 fold constant doubles to
$2^{49}$. The DEEP data shrinks from 6,144 to 1,152 bytes. The band
certificates now run at 1% slack, and the work drops to 21 and 21 bits.

| Metric | NonZk WHIR | NonZk BEEP B5 | NonZk BEEP B6 | Zk WHIR | Zk BEEP B5 | Zk BEEP B6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Commit | `22ef0fc` | `5af178a` | B6 | `22ef0fc` | `5af178a` | B6 |
| L1 proof B | 41,552 | 40,136 | 34,728 | 42,200 | 40,080 | 34,640 |
| Composed bits | 128.555081 | 129.109705 | 128.189655 | 128.603618 | 129.181570 | 128.227189 |
| Stage B prove s, 12 threads | 7.016 | 9.3 † | 6.388 ‡ | 5.982 | — | 6.696 ‡ |
| Stage B peak RSS B | 859,701,248 | 497,729,536 | 526,434,304 | 860,274,688 | 497,041,408 | 525,385,728 |
| Rust verification ms | 0.794 | 0.663 | 0.655 | 0.921 | 0.847 | 0.766 |
| Tarn core execution gas, revm | 3,452,830 | 3,165,722 | 3,066,832 | 3,687,745 | 3,395,079 | 3,271,375 |
| Tarn Foundry verify gas | 3,495,908 | 3,206,949 | 3,101,365 | 3,731,679 | 3,436,221 | 3,305,794 |
| Tarn Osaka receipt gas | 4,151,548 | 3,841,582 | 3,654,414 | 4,397,322 | 4,069,857 | 3,857,618 |
| Solidity Foundry verify gas | 11,790,174 | 14,467,357 | 14,191,074 | 12,978,735 | 15,639,477 | 15,369,335 |
| Solidity Osaka receipt gas | 12,473,294 | 15,130,973 | 14,768,745 | 13,671,857 | 16,302,039 | 15,945,707 |
| Transaction bytes | 41,732 | 40,324 | 34,916 | 42,372 | 40,260 | 34,820 |
| Glamsterdam floor at 64 gas/B | 2,691,848 | 2,601,736 | 2,255,624 | 2,732,808 | 2,597,640 | 2,249,480 |
| Tarn contracts | 3 | 3 | 4 | 3 | 3 | 4 |
| Tarn standalone deployment gas | 13,886,042 | 12,967,316 | 14,504,799 | 13,886,054 | 12,967,328 | 14,504,811 |

† The B5 table measured 34.118 s and 25.170 s on 2 threads; 9.3 s is a
later 12-thread NonZk run. ‡ Two runs each on 12 threads (6.39 and
6.68 s NonZk, 6.70 and 6.66 s Zk) while other jobs kept the load average
at 5–7. Both reproduce the checked-in vectors byte for byte. The
peak RSS of the B5 column is from its 2-thread runs.

Against B5 the proofs are 13.5% and 13.6% smaller (5,408 and 5,440
bytes). The Tarn core costs 3.1% and 3.6% less, the Tarn Osaka receipt
4.9% and 5.2% less, and the Solidity Zk receipt drops to 15.95M, 831k
under the EIP-7825 cap of $2^{24}$ gas. Against WHIR, B6 is 16.4% and
17.9% smaller, with 11.2% and 11.3% less Tarn core gas and 12.0% and
12.3% cheaper Tarn Osaka receipts. The composed bounds fall by 0.92 and
0.95 bits to just above 128.15, because the tight certificates spend the
B5 slack on proof of work. At 33.9 and 33.8 KiB the proofs are still
just above the 29–33 KiB target.

Of the three Tarn gas changes planned with B6, only one paid off.
Inlining the extension-field product at 50 hot call sites saves about
40k gas per packet, and needs a third satellite under EIP-170. A
one-reduction leaf fold for round one saves about 9k, and the round-1
row table skips its unused lane words. Fusing the eight
extension-point evaluations of the final polynomial into one pass, or
two coefficients per Horner step, cost 20–45% more under the optimizer:
Tarn's array accesses cost more than the register arithmetic they
replace. The core therefore lands at 3.07M and 3.27M instead of the
estimated 2.85–2.95M.

### Concrete field and packed arithmetic (Phase B7a)

[soundness/Refine](tarn/stage-b/soundness/Refine) ties the Stage B
soundness proof to the field and the arithmetic the verifier computes
with. It does not yet connect the verifier's control flow to the protocol
(B7b, B7c).

* `goldilocks_prime`: $p=2^{64}-2^{32}+1$ is prime, by Lucas' test with
  witness 7. The powers are computed by binary powering and checked by the
  kernel.
* `poly_irreducible` and `card_F`: $X^3-X-1$ has no root in $\mathbb F_p$,
  so it is irreducible. A root $r$ would satisfy $r=r^p=h(r)$, where $h$ is
  $X^p$ reduced modulo the cubic, computed by the kernel. An explicit
  Bézout identity checked by `linear_combination` then gives $1=0$. So
  $F=\mathbb F_p[u]/(u^3-u-1)$ is a field with $p^3$ elements.
* `beep_stage_b_sound_concrete`, `beep_composed_nonzk_concrete` and
  `beep_composed_zk_concrete` instantiate the Stage B theorems on this
  $F$. The 63-bit domain words embed by $w\mapsto w\in\mathbb F_p$, so the
  hypotheses on $|F|$ and on the domain words are discharged in Lean. The
  field is no longer checked only by soundcalc's `verify_field`.
* `Refine.Packed` proves that the packed register operations of
  [src/](tarn/stage-b/src) compute in $F$. These are the definitions
  themselves, compiled unchanged from `../src` by a `StageBSrc` library,
  with `toF a = l_0 + l_1u + l_2u^2`. Covered: `pack`, `times`/`mul`, `sum2`,
  `square`, `times1`, `squareN`, word addition, small multiples, `sub`,
  `wsub`, `less`, `less one`, `mulU`, `triple`, `join`, `wide`, `canon`,
  `thin` and its inverse, `ofBase`, `one`, `foldY`, `clean` of `carry`
  (canonicity) and of an or, base-field `mulmod`, and one Horner step of
  `Final.at3` on lane words. Each lemma states the limb bounds it needs,
  and exactness comes from the kernel-checked lemmas of
  [src/Bounds.lean](tarn/stage-b/src/Bounds.lean).

The new theorems use at most `propext`, `Classical.choice` and
`Quot.sound` (see `Refine.lean`), with no `sorry`, no `native_decide` and
no custom `axiom`. `src/` and `contracts/` are unchanged, and the Tarn
core stays on `[propext, Quot.sound]`.

Still outside these theorems:
* the verifier's loops and buffers, and the invariants that keep the limb
  bounds (B7b; since done);
* the concrete AIR model and the Fiat–Shamir and Merkle compilation
  (B7c; since done, except Fiat–Shamir: see "Bytecode to `Beep.accept`"
  below);
* the Keccak random-oracle model and the Stage A analysis, which remain
  modelling assumptions.

Build with `cd tarn/stage-b/soundness && LEAN_NUM_THREADS=2 lake build`.
Each `Refine` module checked in under 10 s, with a peak RSS of 3.3 GB
(`Refine.Packed`) and 3.6 GB (`Refine.lean`, mostly the Mathlib imports).
The existing `BeepSoundness.lean` alone peaks at 3.7 GB.

### BEEP verifier refinement, Layer A (Phase B7b, partial)

B7b proves the stages of the BEEP verifier in [src/](tarn/stage-b/src)
against the protocol, stage by stage and for any `Chain.hash`. The stages
are the definitions themselves, with their `tarn_do` loops and the `S`
buffer. The modules are in
[soundness/Refine](tarn/stage-b/soundness/Refine).

* `Refine.Exec` turns a `tarn_do` stage applied to a call into `Except`.
  `pure` and `bind` become `Core.ret` and `Core.seq`, and a `for` becomes
  `Tarn.loopExc`. It gives loop invariants for `loopExc` with and without
  `break`, and the array lemmas for `set!` and reads. `Refine.Lim` carries
  the limb bounds through each packed operation.
* `challenge_spec` and `challenge_coin`: an accepted challenge is a
  canonical draw (`canon h = 1`). Its coin `wide h` is a register with
  limbs below $p$ whose element is the wire value of `h`. `drawHash_ok`:
  a draw always succeeds.
* `point_spec` and `point_embed`: `Queries.point` returns the top 63 bits
  of one hash, and its element is `embed63` of that word. This is the
  embedding `beep_stage_b_sound_concrete` is stated for.
* `sumcheck_spec` covers the five-fold loop of `sumcheck s first
  (first+5)` for either round, with all limb bounds. The coins are
  canonical and the cursor advances by 720. The final claim is the forward
  fold `vSeq` of the polynomials with `c0` and `c2` read and `c1 = claim -
  2c0 - c2` derived. The four answers are `ySeq`, split by the row coins
  `beta`. No other slot changes, except `ok` (and-ed with the canonicity
  flag) and `h`.
* `sumcheck_refines` restates this for `Beep.runOk`. For any domain and
  claim weights, the reconstructed round polynomials pass every check of
  `Beep.runOk` from the initial claim. `Beep.runV` is the final claim
  (`runOk_sumMsgs`), and `Beep.runY` is the final answers (`runY_ySeq`).
  The round check holds by construction, because the verifier derives
  `c1` from the claim. What the round adds is that the claim, the coins
  and the answers it stores are exactly these.
* `combine_spec`: `γ` is a canonical challenge under `"beep/gamma"`, and
  the round-one claim is `claim + Σ_{t<4} γ^{1+t} y0_t + Σ_{k<14}
  γ^{5+k} val_{place k}` in $F$.
* `round1_spec`: the four points `z1` and twenty row coins `beta` are
  canonical challenges. The folded round-zero answers move to `y0`, and
  the round-one answers are read from the proof. The root and the cursor
  are also set.
* `at3_spec`: `Final.at3` (128 Horner steps on lane words) returns a
  canonical register holding $\sum_{j<128} c_j z^j$. `checks_z1`: when the
  flag of `Final.checks` is set, `at3` at each `z1_k` equals the stored
  `y1v_k` in $F$. This is the core of `evalC Pf (dpt z1) = yend1`.

All B7b theorems use at most `propext`, `Classical.choice` and `Quot.sound`
(printed in `Refine.lean`). There is no `sorry`, no `native_decide`, no
`ofReduceBool`, no custom `axiom` and no `extern`. `src/` and `contracts/`
are unchanged.

Part 2 (below) covers the remaining stages at word level. Still open:
* the field reading of the part-2 word-level results: the leaf folds as
  $F$ sums, the pack words and `evW` as $\sum c_j x^j$ (the lane analysis
  of `at3_spec` applied to `group`), and `slotOf` as $\delta^{1768}$;
* a `MerkleOk` statement against the stored roots (`ascend_spec` gives
  the path, the root comparison is in the caller);
* the single statement that composes the stages into `Beep.accept`. That
  needs the B7c model of proof bytes as prover messages. (All three are
  since done: see "Bytecode to `Beep.accept`" below.)

### BEEP verifier refinement, part 2: the raw layer (Phase B7b)

The remaining stages are proved without Mathlib. The modules import only
`Refine.Exec` and the sources, and take a stage apart one bind at a time
(`run_guard_ok`, `run_bind_ok`, `run_pure_ok`, `forIn_inv0`), so no
multi-loop function is unfolded whole. They are gathered with their axiom
prints in [RefineRaw.lean](tarn/stage-b/soundness/RefineRaw.lean). Every
statement holds for an arbitrary `Chain.hash`; hash values appear as
`keccakOf`, `dh` (a draw) or a challenge result.

* `sampleQueries_spec` (`Refine.Sample`, with `Refine.Lanes` and
  `Refine.Perm`): the proof-of-work flag, the draw chain `qh`, the draw
  keys, the 30-bit lane rank sort (`rank_eq`), the dedup into strictly
  increasing indices, the count and the place of every draw.
* `weights_spec`: the `eq` table by doubling and its lane words.
* `foldRow_spec`, `fold1_spec`: exact limb-product sums under word bounds.
  `leaves0_spec`, `leaves1_spec`: leaf hashes, domain points, folded
  leaves, cursor and canonicity flag of each queried row.
* `ascend_spec` (`Refine.Merkle`, with `logTwo_spec`, `climb_spec`,
  `inner_step`, `outer_step`): when the flag holds, every queried path
  ends, over some siblings, at the one node left. The height is
  `alone + ((height - alone) & 31)`, which is the tree height whenever
  two queries differ. With a single distinct query, `alone` is 24 and the
  ascent runs 54 levels; the statement keeps this case rather than assume
  it away.
* `Refine.Open`: `challenge_ok`, `deep0_spec` (the 24-challenge chain
  `dchain` and the absorbed answers), `opening_spec` (the seeded query
  state, with the slot power `slotOf`), `terminal_spec` and `load_spec`.
* `Refine.Eval`: `checks_spec` (flag and round-zero terms of `checks` as
  folds), `checks_good`, `fields_spec`, `group_congr`, `block_congr`,
  `evaluate_spec` (value word `evW` at each point), `final_spec`,
  `finalStage_spec` and `finalStage_leaves`: when `finalStage` sets
  `P.ok`, the packed polynomial's value word at each round-one point below
  the count is the folded round-one leaf.

Peak RSS under the guard: 1.8 to 2.2 GB per raw module, of which loading
the Tarn and source imports alone is about 1.7 GB, so the raw layer does
not get below 1.5 GB. `Refine.lean` (Mathlib) peaks at 3.8 to 3.97 GB,
which is why the raw modules are not imported there.

Build with `cd tarn/stage-b/soundness && LEAN_NUM_THREADS=1 lake build`.
Under the RSS guard, the part-1 modules peak between 2.9 and 3.9 GB, mostly
from Mathlib imports. Any `Beep.*` import pulls `Mathlib.Tactic`, so the
stage proofs avoid it (`Refine.Seq`). Only the bridges `Refine.Chain`,
`Refine.Round` and `Refine.Domain` import `Beep`.

### Bytecode to `Beep.accept`, end to end (Phase B7c)

The shipped EVM bytecode is now proved, in Lean, to accept only calls
whose transcript is accepted by the verifier of the BEEP Stage B game. The
game is instantiated with a concrete model whose formulas are the verifier's
own. No custom axiom is used, and neither a random oracle nor Fiat–Shamir is
modelled.

**The chain.** For a call `cd` with the three satellites at their pinned
addresses and an **arbitrary** `Chain.hash`:

1. **Bytecode to source.** `Verified.bytecode` (generated by Tarn):
   `Verified.code` runs `cd` to the outcome of the source entry `verify`.
   `Bridge.bytecode_verify` turns this into `Returns cd Verified.code res ⇒
   verify cd = .ok res ∧ res = [1]`.
2. **Source to stage run.** `Bridge.verify_run`: an accepting `verify` is a
   `Refine.Decode.Run`. That is every stage in order with its arrays, every
   `require!` of the entry, and the whole array handed to `finalStage`. The
   entry's copy loops are tracked slot by slot (`loop_copy`).
3. **Stage run to game.** `Refine.Acc.accept_of_run`: every `Run` satisfies

   ```
   Beep.accept (withDomains (concreteModel S) embed63 (x0 cd) (x1 cd)) Pr U ω
   ```

   for the statement `S = stmt cd A`, prover `Pr = prover cd A`, round-zero
   word `U = U0 cd A` and coins `ω = coins cd A` read off the transcript
   (`Refine/Decode.lean`). All eight conjuncts of `accept` are proved from
   the word-level stage specs:
   * PIOP: `piop_F`.
   * Both sumcheck runs and their claims: `round0_F`, `round1_F`, `v0_eq`,
     `v1v_eq`.
   * Both proofs of work.
   * The terminal weight check `ip(Wend1, Pf) = vend1`: `Wend.ip_wend`,
     `S0.s0_F`, `FunProj.project_spec`, `RestF.rest_F` and the entry's last
     `require!`.
   * The final polynomial at the round-one points and queries: `final_F`,
     `tail_F`.
4. **End to end.** `Bridge.bytecode_refines_beep`: `Returns cd
   Verified.code res ⇒ res = [1] ∧ verify cd = .ok [1] ∧ ∃ A, Run cd A ∧
   Beep.accept (…) (prover cd A) (U0 cd A) (coins cd A)`.
   `Bridge.run_det`: the decoded statement, prover, word and coins are the
   same for every `A`, so they are determined by the call.
5. **Soundness on the same event.** `Refine.Acc.run_sound` (`soundness/`)
   applies to every `Run`. If the decoded statement has no valid trace, the
   accepting event of the decoded `(S, Pr, U)` has density at most
   `epsTotal` over uniform domains and coins (`beep_stage_b_sound_concrete`).
   With the Stage A error added, both profiles are below
   `0.89 · 2^-128` (`beep_composed_{nonzk,zk}_concrete`).

**The model is the verifier.** `concreteModel S` (`Refine/Model.lean`) is
built from what `src/` evaluates:
* `Term`: the batched AIR of `Air.lean`.
* `Op`: the opening kernels of `Functional.kernels`.
* `ClaimW`, `claimVal`: the coefficients of `Functional.project` and of
  `Claims.claimValues`.
* `D0`, `D1`: the domains `embed63 ∘ x0`, `embed63 ∘ x1` of the
  transcript's query points.

`hBool` and `hDeg ≤ 8` are proved for it. Each conjunct of `accept` is
derived from the verifier's code, not from a re-specification.

**Fiat–Shamir is the one link not proved.** The soundness theorems bound
the probability over uniformly random domains and coins. `verify` derives
them from Keccak of the transcript, and Lean treats `Chain.hash` as an
arbitrary function. So the chain ends at "an accepted call is a point of
the event whose density is bounded". Going from that to "an accepted call
is unlikely for a false statement" is the random-oracle model, which is
assumed outside Lean.

**Packages.** [tarn/stage-b/bridge](tarn/stage-b/bridge) is a separate Lake
package. It requires the generated Tarn project `tarn/stage-b/.tarn`
(gitignored, built by `make tarn-check`) and shares the soundness package
directory, so neither Mathlib nor the artifact is rebuilt. It recompiles
the `Refine` and `Beep` modules it needs against the project's own
`Sources`, so every bridge theorem is about the very `verify` that
`Verified.bytecode` is proved for. It does not import the soundness bound:
the Dual-LP certificate modules `Beep.Certs.Round0/1` peak at 3.81 to
3.86 GB when compiled, above the 3.8 GB build budget. For the same reason
`BeepSoundness.shape` and `withDomains` live in `Beep/Shape.lean`,
`Word63` and `embed63` in `Refine/Word63.lean`, and the `concrete_*`
theorems in `Refine/ModelSound.lean`. `run_sound` is proved in
`soundness/`, which compiles the same `Refine`, `Beep` and `src/` files at
the same Tarn revision.

```bash
make tarn-check
# Build one module at a time, in import order (each under 3.65 GB with
# LEAN_NUM_THREADS=1): a plain parallel `lake build` of a cold tree
# can exceed 3.8 GB.
cd tarn/stage-b/soundness && LEAN_NUM_THREADS=1 lake build <Module>
cd tarn/stage-b/bridge && LEAN_NUM_THREADS=1 lake build <Module>
```

Earlier word-level bridge facts, still exported:

* `Verified.bytecode` (generated by Tarn): with the three satellites at
  their pinned addresses, the deployed core `Verified.code` runs every
  call to the outcome of the source entry `verify`.
* `Bridge.bytecode_verify`: a call on which `Verified.code` returns `res`
  is an accepting `verify` with `res = [1]`.
* `Bridge.verify_trace`: an accepting `verify` is the ABI checks, then
  every stage in order with its arrays, then every `require!` of the
  entry, then the array handed to `finalStage`.
* `Bridge.verify_merkle` (`MerkleFacts`), for both rounds:
  * Every query draw (`qdraw` of the proof-of-work hash `powHash`, 14 in
    round zero and 10 in round one) is one of the strictly increasing
    distinct indices.
  * The leaf hash of each distinct index climbs by `upS` to the stored
    root. The leaf hash is `leafHash0`/`leafHash1`: the
    domain-separated `keccak` of the index and of the 256 or 768
    calldata bytes at `lpos cursor step u`.
  * The roots are the word at `proofAt` (round zero) and the root slot
    left by `terminal` (round one).
  * The climb takes exactly `22 - round` levels as soon as two indices
    differ.
* `Bridge.verify_final` (`FinalFacts`): the final polynomial that `load`
  reads, packed as `finalStage` packs it, is evaluated by `evW` at the
  domain point of each distinct round-one index. The result is the folded
  round-one leaf that `leaves1` stored for that index.
* `Bridge.bytecode_refines`: a returning call of `Verified.code` returns
  `[1]`, is an accepting `verify`, and has `MerkleFacts` and
  `FinalFacts`, for an arbitrary `Chain.hash`.

Supporting lemmas in `soundness/`:

* `ascend_spec` no longer needs a cursor bound. `climb_any` reads
  siblings at wrapping positions `cpos`.
* `leaves0_shape` and `leaves1_shape` need no bound at all. They give
  leaf hashes at `lpos`, round-one points, the cursor, and the count and
  indices kept.
* [Refine/Glue.lean](tarn/stage-b/soundness/Refine/Glue.lean) reads two
  raw results in $F$:
  * `toF_slotOf`: the opening's slot power is $\delta^{1768}$.
  * `lim_eqE`, `eqF_prod`, `weights_eq`: with wide coins, the 32-entry
    table of `weights` is the multilinear $\mathrm{eq}$ table
    $\prod_t(\text{bit}_t(i)\,?\,\rho_t:1-\rho_t)$. Its limbs stay below
    $2^{64}+5(2^{72}-2^{40}+2^8)$, so every doubling `sub` is exact.

**Axioms.** `#print axioms` gives exactly `[propext, Quot.sound]` for
`Verified.bytecode`. `Bridge.bytecode_refines_beep`, `Bridge.verify_run`,
`Bridge.run_det`, `Refine.Acc.accept_of_run`, `Refine.Acc.run_sound`, the
`concrete_*` theorems and every other theorem of the bridge and of
`soundness/` use at most `[propext, Classical.choice, Quot.sound]`. The
prints are in `bridge/Bridge.lean`, `soundness/RefineAccept.lean`,
`soundness/RefineModel.lean` and the other `Refine*.lean` aggregators.
There is no `sorry`, `native_decide`, `ofReduceBool`, custom `axiom`,
`extern` or `implemented_by`. `tarn/stage-b/src` and `contracts` are
unchanged.

**Modeling boundaries.**

* The EVM is Tarn's semantics (`Tarn.Runs`). `Verified.bytecode` is
  trusted to that model and to the Lean kernel.
* Keccak is an arbitrary function `Chain.hash`, so every statement holds
  for every hash function. Hash values appear as `keccakOf`, `powHash`,
  `qdraw`, a challenge, or the decoded coins and domains.
* With a single distinct query, the Merkle climb height is not pinned:
  `alone` is 24 and the wrapped count gives 54 levels.
* Fiat–Shamir (above) is the one step from these theorems to a probability
  for the deployed verifier that Lean does not prove.
* The Stage A errors are soundcalc's exact rationals, imported as constants
  (`BeepSoundness.lean`). The Stage A analysis is not re-proved.

### Prover speed pass

Stage B multipoint evaluation and the Poseidon2 kernel changed on the
prover side only. Both Stage B vectors and the NonZk Stage A vector
reproduce byte for byte, and neither `tarn/stage-b` nor the contracts
changed.

- **BEEP evaluation:** remainders stay in the transform domain between
  levels. A child's next transform comes from two half-size transforms
  of the parent product, and the root folds its coefficient reversal into
  precomputed spectra. Levels with h ≤ 8 use direct middle products.
- **Poseidon2:** one lazily reduced width-16 kernel for the single,
  four-way and grinding paths, canonical once at the end.
- **RVM core:** the core shrink moves to rate 2^-10 with folds (5, 5),
  shrinks (2, 1), queries (23, 18) and work (22, 20). This hashes a
  quarter of the leaves, and the core program is unchanged.

| Metric, 12 threads | 494480b | This pass |
| --- | ---: | ---: |
| Stage B NonZk prove s | 6.87, 6.90 | 4.19, 4.35 |
| Stage B Zk prove s | 8.62, 10.01 | 5.37, 6.37 |
| Stage B peak RSS MB | 528–532 | 572–578 |
| Stage A NonZk prove s | 5.17, 5.24 | 4.26, 4.49 |
| Stage A Zk prove s | 18.02 | 16.21 |
| Stage A peak RSS MB, NonZk / Zk | 152–155 / 615–622 | 151–155 / 617–620 |
| RVM core n19 prove s | > 82, stopped | 21.85 |
| RVM core n19 peak RSS MB | > 2,500 | 766 |
| RVM shrink n20 prove s | 17.1 (8 threads) | 14.73 |
| RVM core proof B | 96,184 | 99,544 |
| Core layer / Stage B n18 rows | 132.03 bits / 3,958 | 132.20 bits / 3,905 |
| RVM end to end, CPU / GPU | 128.300 / 128.0565 | 128.312 / 128.0672 |

Each before/after pair ran back to back on the same Stage A input.
Other workspaces kept the load average high: 8.6–12.3 for the Stage B
NonZk pair, 18–24 for Zk, 16–19 for Stage A NonZk, 17–20 for Zk and
5.3 for the core. Times are relative to each other, not idle-machine
times.

The old core run was stopped by an RSS watchdog after 82 s; the earlier
8-thread measurement was 71.5 s. The n24 adapter was not re-run: its RSS
passed 2.2 GB within seconds while the machine was busy. Its earlier
45.6 s therefore stands in the chain, which drops from about 134 s to
about 82 s. The new n20 proof equals the checked-in fixture.

Single-thread kernels:
- Multipoint evaluation: 181 → 104 ns per point and polynomial at the
  round-0 shape, and 83 → 39 ns at the round-1 shape.
- Poseidon2: 838 → 760 ns per permutation four-way, 1,221 → 813 ns
  single.

Three approved items were measured and dropped:
- **Lazy NTT reduction in BEEP:** 110.0 vs 110.5 ns, no gain.
- **Stage A extension NTT as three base NTTs:** 3.94 ms against 3.12 ms
  for the existing transform at 2^17, slower even before the transposes.
- **ARMv8.2 SHA3 Keccak:** calling the intrinsics needs `unsafe` even
  with the feature statically enabled. A lane-paired safe version is not
  vectorised and runs at 0.86×.

With the auxiliary tree, a core at rate 2^-8 exceeds the 4,096 Stage B rows
(4,267 or more). Phase 4 below removes that tree.

### Verified Stage B EVM core

The [Tarn project](tarn/stage-b) implements the complete G3 verification
algorithm for both inner modes. Tarn splits it into a main contract of
23,368 bytes and three satellites of 15,893, 9,927 and 15,696 bytes at
fixed CREATE2 addresses. Deploy the bundle with the generated
[deployment library](contracts/src/generated/tarn/StageBCoreDeploy.sol),
then call [StageBTarnWrapperVerifier](contracts/src/StageBTarnWrapperVerifier.sol)
through `IWrapperVerifier`. The facade constructor checks the code hash
of the core and of every satellite. A call to an empty account succeeds,
so this check is required. Every call checks the core's code hash and
makes one static call. **A direct call to the raw core does not fix the
inner mode.**

Tarn proves that the bundle's bytecode runs the Lean entry for every
call, given the verified code at the three satellite addresses. The proof uses
only the axioms `[propext, Quot.sound]` and passed `leanchecker --fresh`.
The algorithm, the Solidity facade and the deployment remain subject to
review and testing. See the [proof scope](docs/phase0-spec.md#tarn-core-and-trust-boundary).

Use the checked-in Solidity export for Foundry and CI. The CI drift check
compares the Lean and manifest fingerprint and the code hashes of all
four contracts. To repeat the full proof and regenerate the export, put
Tarn v0.1.0-beta.1 and Lean 4.36.0 on PATH.

```sh
forge test --match-contract 'StageBTarn(E2E|Negative)Test' -vv
make tarn-osaka
make tarn-ship
```

### Production comparison

DirectEval, Apple M4 Pro, 12 cores and 24 GB RAM. Only the outer proof
goes to L1. Each time pair is Stage A followed by Stage B on that same
inner proof, and both include grinding. Peak RSS is the larger of the two
process peaks. Rust verification averages ten replays of the outer proof.
The G3 rows are single runs. NonZk reproduced both checked-in vectors
byte for byte. Zk Stage A draws fresh masks, so the Zk row wraps a new
50,056-byte inner proof into a 41,816-byte outer proof (the checked-in
Zk vector is 42,200 bytes).
See the [full tables](docs/phase0-spec.md#production-comparison).

Transaction bytes add 164 ABI bytes to the word-padded proof. The floors
include 21,000 gas. Pectra uses 40 gas per byte and Glamsterdam models a
uniform 64. A floor is a lower bound on transaction cost.

| Path | Mode | Tx B | Pectra at 40/B | Glamsterdam at 64/B |
| --- | --- | ---: | ---: | ---: |
| Proth191 S3 two stages | NonZk | 47,524 | 1,921,960 | 3,062,536 |
| Proth191 S3 two stages | Zk | 47,908 | 1,937,320 | 3,087,112 |
| Goldilocks³ G3 two stages | NonZk | 41,732 | 1,690,280 | 2,691,848 |
| Goldilocks³ G3 two stages | Zk | 42,372 | 1,715,880 | 2,732,808 |

The interactive JBR bounds assume the documented grinding model.
Generic classical collision security is capped at 128 bits by Keccak-256.

Produce a fresh pair in a scratch directory. Replace `zk` with `nonzk`
for the public policy.

```sh
cargo build --release -p starkryoshka-wrapper-core --features prover --example bench_stages
mkdir -p .context/tmp/bench
/usr/bin/time -l target/release/examples/bench_stages .context/tmp/bench a zk
/usr/bin/time -l target/release/examples/bench_stages .context/tmp/bench b zk
```

To reproduce just the outer measurement, use the production inner vectors
as inputs. The byte comparisons check the complete outer proofs,
including both nonces and Merkle openings.

```sh
mkdir -p .context/tmp/b-replay
for mode in nonzk zk
do
    cp "crates/wrapper-core/tests/stage_a_vectors/$mode.bin" ".context/tmp/b-replay/a-$mode.bin"
    /usr/bin/time -l target/release/examples/bench_stages .context/tmp/b-replay b "$mode"
    cmp ".context/tmp/b-replay/b-$mode.bin" "crates/wrapper-core/tests/stage_b_vectors/$mode.bin"
done
```

Replay the production proofs with operation counters, run the fast
provers, or generate fresh proofs with 26/24-bit work. `make wasm-e2e`
also replays all four production proofs with the verifier built without
prover features.

```sh
cargo test --release -p starkryoshka-wrapper-core --features metrics --test stage_a -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_a -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_b -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_b -- --ignored --nocapture
```

## Standalone WHIR

See the [protocol and wire format](docs/phase0-spec.md#whir-transcript-and-compact-proof)
and [security limits](docs/security-invariants.md). The PCS verifies public
multilinear evaluations and an optional sparse linear claim. The enclosing zkVM verifier is still separate.

Run `make ci` to replay the saved vectors in Rust and Foundry. To regenerate
a single vector or measure verification, run the following from the root.

```sh
cargo run --release -p starkryoshka-cli -- emit-whir n16
cargo run -p starkryoshka-cli --no-default-features -- verify-whir
forge test --match-contract WhirParityTest -vv
```

`n16` and `n16-private` use the generated schedule with 26/24/24-bit grinding.
`fast`, `private`, `single` and `full` are insecure test cases. Each command
to emit a profile replaces its corresponding JSON fixture. Private generation
uses fresh OS entropy. Only replay of saved private bytes is deterministic.
The benchmark times commitment and proof generation on synthetic tables,
excluding claim preparation, serialization to JSON and verifier replay.

## Unified GKR and WHIR

The [Phase 1D-1 fixtures](crates/cli/src/unified.rs) use 4096 rows and
16 columns of capacity. Zerocheck and LogUp-GKR share one n16 WHIR proof.
The private cases pack 283 independent mask coefficients before commitment.
Run the following to replay the four fixtures and inspect the projections.

```sh
cargo run -p starkryoshka-cli --no-default-features -- verify-unified
forge test --match-contract UnifiedTest -vv
make soundcalc
```

Regenerate a fixture with
`cargo run --release -p starkryoshka-cli -- emit-unified single-private`.
The other profiles are `single`, `dual` and `dual-private`. Omitting the
profile regenerates all four. These synthetic tests use production grinding
and public inputs. See the [privacy limits](docs/security-invariants.md#zero-knowledge)
before using private mode.

## Phase 2: leanVM Case A patch (history)

Phase 2 patched upstream `leanEthereum/leanVM@521e2b2`
([`patches/leanvm-521e2b2-case-a.patch`](patches/leanvm-521e2b2-case-a.patch),
`--features poseidon2-outer`) so that the outer WHIR Merkle tree and the
Fiat–Shamir sponge use Goldilocks Poseidon2 (`t = 16`, rate 12). Everything
else in upstream (leanXMSS, leanSPHINCS, leanDA, the Keccak-f GKR and the
VM-internal Keccak-256) is unchanged. We call this variant Case A.

Phase 2 also built a "Stage A" wrapper for Case A traces. That relation was
vacuous: its constraints only range-checked cells, so it proved nothing
about a leanVM verification (shown by a test in commit `12066b0`). Nothing
used it, and Checkpoint 1 deleted it along with its adapter crate, its
circuit-DSL chip and its soundcalc profiles. The patch is still the source
of the Case A fixtures (see the native verifier in Phase 4).

## Phase 3: RVM core to Stage B BEEP n18

Phase 3 makes the RVM prover faster and adds a Stage B for the core
machine. Neither `tarn/stage-b` nor the contracts changed.

### RVM prover

Only the WHIR prover changed, and every proof equals its fixture byte for
byte. It now commits over up to 16 smaller cosets, so the low-rate layers
use every thread, and it no longer copies the shifted table. Folding,
messages, shift answers and leaf openings run in parallel. The opening
functional stays a sum of tensor products (`whir::Tensor`) instead of a
dense 2^24 vector. The first two zerocheck rounds read the committed tables.

| M4 Pro, 12 threads | Before s | Before RSS | After s | After RSS | Proof B |
| --- | ---: | ---: | ---: | ---: | ---: |
| adapter n24 | 47.28 | 4.58 GB | 20.25 | 1.34 GB | 222,056 |
| shrink n20 | 18.66 | 1.01 GB | 13.38 | 0.87 GB | 119,784 |
| core n19 | 23.30 | 0.77 GB | 18.08 | 0.71 GB | 99,544 |

Poseidon2 now dominates the profile, with extension multiplication
second.

### Stage B for the core machine

[`crates/stage-b-rvm`](crates/stage-b-rvm) proves that a proof for
`Key::CORE_SHRINK` verifies. Its trace has 4,096 rows of 64 columns, with
the permutation rows and chains of the frozen Stage B. This section
describes it with the one-tree core of [Phase 4](#phase-4-one-tree-core):

- 321 permutations of the RVM transcript.
- 784 permutations of the authentication paths, one chain per query.
- One block of three rows per query and per work check: fold rows and a
  term row.

That is 3,471 rows and 260 constraints.

The public values are the challenges that the outer verifier computes with,
the openings of the table, the roots and the final value `v` (3,216 bytes).
The verifier evaluates the constraint polynomial of the machine at the
openings natively (`starkryoshka_rvm::proof::native`). The other prover
values stay in the table. The RVM verifier is linear in the WHIR sumcheck
messages, the out-of-domain answer and the query answers once the
challenges are fixed, so they fold into the terminal claim on the term
rows. The zerocheck chain is one claim against the constraint polynomial.
The lookup argument is verified by constraints.

The table proves that the public values are the Fiat–Shamir transcript of a
proof whose openings authenticate. Every rate lane of the transcript is
bound, padding included. The frozen Stage B leaves padding free.

BEEP commits the 2^18 table as 64 round-0 rows of the same 4,096
coefficients, with six round-0 folds. The second round is unchanged. Both
codes are the n17 codes, so the kernel-checked Dual-LP list bound
applies. The frozen Lean `Shape` has one fold count, so the (6, 5) instance
has its own kernel-checked theorem in `tarn/stage-b-rvm/soundness`
(`beep_stage_b_rvm_sound`), about the abstract game. The figures come from
[`soundcalc`](soundcalc/soundcalc_wrapper/stage_b_rvm.py). The n17 BEEP vectors still reproduce byte for
byte.

The table has its own schedule, `stage_b_rvm::PRODUCTION`: 13 round-0
queries with 29 bits of work instead of 14 with 21. The codes and
agreements are unchanged, so the list bound still holds. One query of
round 0 is worth 7.71 bits, and Keccak grinding runs at 42 MH/s, so the
trade saves about 1 KB. The search is 2^29 hashes on average, and its
length varies from proof to proof.

| Stage B BEEP n18, core fixture | Phase 3 | Phase 4, two trees | Phase 4, one tree |
| --- | ---: | ---: | ---: |
| Publics bytes | 8,872 | 4,456 | 3,216 |
| Round-0 queries, work bits | 14, 21 | 13, 29 | 13, 29 |
| Proof bytes | 46,208 | 40,896 | 39,360 |
| Prove, production BEEP | 5.8–6.3 s | 15.0–15.5 s | 51 s, see below |
| Peak RSS | 0.66 GB | 0.66 GB | 0.67 GB |
| Verify, Rust | 1.2 ms | 1.2 ms | 1.4 ms |
| Claim functional degree | 5,277 | 4,726 | 4,903 |
| Stage B bits | 128.828 | 129.086 | 129.086 |
| Wrapper n24 + n20 + n19 + Stage B bits | 128.583 | 128.797 | 128.813 |
| Wrapper plus an assumed 130-bit inner proof | 128.124 | 128.276 | 128.287 |

The wrapper bits are what this repository computes. An inner zkVM proof
adds its own error: `make soundcalc` reports the wrapper alone, and
`python -m soundcalc_wrapper --inner-bits N` adds an inner proof of `N`
bits. A 128-bit inner proof gives less than 128 bits in total. The Stage B
term is kernel-checked for the (6, 5) shape in `tarn/stage-b-rvm/soundness`.

The one-tree time is one run on a busy machine, and nearly all of it is the
29-bit nonce search. This proof's nonce is 1.20 × 10^9, 2.2 times the
average search. An average nonce takes about 13 s at 42 MH/s.

## Phase 4: one-tree core

The core machine no longer commits an auxiliary table. A quaternary
LogUp-GKR ([`crates/rvm/src/gkr.rs`](crates/rvm/src/gkr.rs)) proves the
same lookup sum. The adapter and the shrink layer still have two trees, so
the recursion program and its key are unchanged.

- Each node adds four fractions. A round message has four coefficients and
  fills one block of the transcript. The eight layers take 72 rounds and,
  with the nodes, 90 permutations.
- The argument ends with one claim on all lookup terms of a random row. The
  zerocheck starts from that claim at that row.
- Without the auxiliary tree the core fits Stage B at rate 2^-8 instead of
  2^-10: folds (5, 5), queries (29, 21) and work (20, 20).

| Core n19, M4 Pro, 12 threads | Two trees | One tree |
| --- | ---: | ---: |
| Prove s | 18.08 | 4.39 |
| Peak RSS | 0.71 GB | 0.38 GB |
| Proof B | 99,544 | 86,592 |
| Layer bits | 132.20 | 132.38 |
| Verifier permutations | 1,273 | 1,105 |
| Stage B rows | 3,948 | 3,471 |

Stage B checks the lookup argument with six constraints and no extra rows.
Third rows of transcript permutations have twelve cells that only the
authentication paths used. They now hold the running claim, a copy of the
coin and the coordinate of the round. The free middle rows of the round-0
query blocks check the four-way additions, one row per layer.

**Every production proof is below 40,000 bytes.** The length depends on
how far the authentication paths overlap: 39,680 bytes on average, and
about 3 % of first attempts would exceed the limit (simulated). The prover
therefore searches for another nonce of the second round, which has only 21
bits of work, until the proof is short enough
(`beep::Committed::open_within`, at most 64 nonces). If none is, it grinds
the next round-0 nonce and searches again, up to four times. If even that
fails, `stage_b_rvm::prove` returns `Error::ProofTooLarge` instead of a
long proof (`stage_b_rvm::MAX_BYTES`). The public `stage_b_rvm::verify`
uses the production schedule only. The verifier does not depend on the
length, and the n17 proofs do not use the search.

`pipeline_from_the_shrink_proof` runs the tail from scratch. The core
program verifies the n20 fixture, proves n19, identical to the fixture, and
Stage B wraps it. The adapter is still the sample program of `crates/rvm`.

```sh
cargo test --release -p starkryoshka-stage-b-rvm --features prover
cargo test --release -p starkryoshka-stage-b-rvm --features prover -- --ignored --nocapture
```

### One backbone for every zkVM

Every zkVM reaches L1 through the same shrink n20, core n19 and Stage B.
[`docs/l1-backbone-interface.md`](docs/l1-backbone-interface.md) freezes the
interface: the statement, the proof bound, the fixed keys, the security
floor, the program-chain registry, the canonical statement words and the
bridge (I-1 to I-7). `crates/rvm/src/registry.rs` is the registry's
reference model. It reproduces the production chain fixtures.

The proof system and the shrink program are generic over
`air::Air`, which a relation implements once over `Arith`. The generic
machine (`Layout`) is one implementation, and its keys, fixtures and proofs
are unchanged byte for byte. `example::Counter` is a minimal dedicated AIR.
Its n24 proof shrinks onto `Layout::SHRINK_N20`, whose verifier is still
`Key::CORE_SHRINK`, and `pipeline_from_a_dedicated_air` wraps that chain in
a Stage B proof of 39,776 bytes.

#### L1 verification gas

The [Stage B RVM verifier](tarn/stage-b-rvm) passes the 7M gas Gate G2
on both unchanged proofs. Structured Tarn loops replace the generated
40-bit interpreter and save **1,876,090 gas per transaction** (22.9%).

| Cold Osaka gas | `production.bin` | `counter.bin` |
|---|---:|---:|
| Registry execution | 5,653,641 | 5,646,732 |
| Calldata | 628,952 | 635,764 |
| Base | 21,000 | 21,000 |
| **Transaction** | **6,303,593** | **6,303,496** |
| Previous transaction | 8,179,683 | 8,179,586 |

The largest production savings come from the claim functional (649,814
gas), Stage B AIR (578,812) and RVM replay (486,466).
[I-8](docs/l1-backbone-interface.md#i-8-l1-verifier) gives the full stage
breakdown and the scope of the Lean proof.

The new `coreHash` is
`0xd308c3e6180952fae6bf52d8c8dfe837c027af70cf94eacc479d95f924931a8a`.
Tarn splits the 83,507 B monolith into Main (21,657 B) and three satellites
(23,460, 21,504 and 17,664 B), totaling 84,285 B of deployed runtime.
Tarn estimates 18,425,013 gas for four CREATE2 transactions, including
intrinsic gas. Foundry measures 17,399,133 execution gas for the Solidity
deployment library.

### The leanVM Case A verifier, native

[`crates/leanvm-verifier`](crates/leanvm-verifier) is a `no_std` port of
upstream's verifier at `521e2b2`, under upstream's MIT or Apache-2.0
license. It checks a whole aggregate: the statement hash of the claims, the
execution proof and the claim on the guest program that the guest defers.
`AggregateProof::reduce` returns the two remaining claims on the program.
The dedicated AIR checks them together with a binary WHIR opening.

The fixtures are a real proof from **our patched leanVM**, not vanilla
upstream: Case A replaces upstream's Keccak outer Merkle tree and sponge
with Goldilocks Poseidon2 (see [`patches/README.md`](patches/README.md)).
They hold the proof (161,136 bytes: four leanXMSS signatures, one
leanSPHINCS signature, one blob, rate 2^-4), its claims and the guest
program, 444,389 instructions in 758 KB. The port computes the
same Fiat–Shamir IV as upstream from the 64 MB program. It rejects every
tested change to the proof, the claims, the program and the deferred claim.
To export the fixtures again, apply the patch to a leanVM checkout, copy
[`export_case_a_golden.rs`](patches/export_case_a_golden.rs) to
`crates/lean_vm/examples` and run it with `--features poseidon2-outer`.

> **Fixed: the first Case A patch was unsound.** It hashed every Merkle pair
> with a noncanonical digest to `[0xff; 32]`, which is noncanonical too. A
> proof with that value as a root could open any row. Upstream's Keccak tree
> is not affected. The patch now refuses such a root, with a test, and the
> port rejects every noncanonical digest. Honest proofs do not change.

```sh
cargo test --release -p starkryoshka-leanvm-verifier --all-features
```

### The leanVM Case A proof on L1

The [Track 2 design and reproduction guide](docs/track2-leanvm-air-design.md)
describes the dedicated n26 AIR, the guest commitment and the four-table
opening. Case A occupies 970,045 of 1,048,576 rows. Its n24 bridge uses
30,731 rows and 18,048 memory cells. The fixed n20 shrink, n19 core and
n18 Stage B take the result to `ProgramChainRegistry.verifyFor` on a
three-program chain. The final proof is **39,680 bytes** and the cold
Osaka transaction costs **6,315,506 gas**.

Run `python3 scripts/track2_sizing.py` for the witness counts.
`make ci` checks the arithmetic, proof replay, soundness budget and
Osaka transaction gas. `make qualify` also regenerates the proofs from
the n26 fixture through Stage B and compares each with its checked-in bytes.

### Open questions

- **Binding the fixed program without hashing it.** Stage B rows do not
  need this. The 1,416 program-hash rows sit inside the core's 8,192 rows,
  and Stage B pays only for the core's verifier.
- **Stage B n17 for the RVM core.** No schedule fits. The transcript alone
  is 963 rows, and any one-tree schedule needs more than 2,048 in total.
- **L1 refinement.** The bytecode is proved to compute its Lean source
  given the three satellite pins. Both proofs and 104 mutations agree with
  the Rust verifier. A proof that the Lean source implements
  `BeepRvm.accept`, the verifier of the soundness theorem, remains open.
