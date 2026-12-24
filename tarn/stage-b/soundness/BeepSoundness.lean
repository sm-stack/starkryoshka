import Beep
import Params

/-!
# Conditional soundness of the BEEP Stage B polynomial commitment

This file instantiates the generic Stage B game of `Beep` (`Beep.stage_b_sound`)
with the parameters of `Params.lean` and composes the result with the Stage A
error. Every statement is kernel-checked; the only axioms are `propext`,
`Classical.choice` and `Quot.sound` (see the `#print axioms` lines at the end).
There is no custom `axiom`, no `sorry` and no `native_decide`.

## The one hypothesis

`ListDecodable M` (passed as `h_ld`) states that both random Reed–Solomon codes
are list decodable beyond the Johnson radius: for the round-0 code
(`|D_0| = 2^22`, `4096` coefficients, rate `2^-10`) and the round-1 code
(`|D_1| = 2^21`, `128` coefficients, rate `2^-14`), and for every interleaving
of `2^j` rows with `j ≤ 5`, every word over `E` has at most `L = 2^44`
interleaved codewords agreeing with it on at least `1.5 ρ |D|` points
(`6144` and `192` points). This is a property of the public random domains,
which the theorem does not prove; it is the hypothesis of the theorem, not an
axiom.

## What is proved, given `h_ld`

`beep_stage_b_sound`: for every committed word `U` none of whose list
codewords is a valid Stage B trace, and for every prover strategy, the fraction
of verifier coins that accept is at most `epsStageB`. The bound covers

* row-DEEP pretender elimination (`m = 3` out-of-domain points per round),
* the fold chain of each of the `k = 5 + 5` sumcheck folds,
* the PIOP: zerocheck over `ℓ = 11` variables (degree `8`), the `252`-term
  constraint batching and the `δ`-batched opening and linear claims,
* the round-1 commitment (batching of `1 + m + q0` constraints),
* both query phases with proof of work (`q = 11, 8`; `w = 28, 24` bits).

`stage_b_bits`: `epsStageB < 2^-130`.
`composed_nonzk`, `composed_zk`: Stage A union plus `epsStageB` is below
`2^-128 / 1.9`, that is above 128.92 bits, in both modes.

## Modelling boundary

* The field is any finite field `F` with `|F| = p^3`, `p` the Goldilocks prime.
  That `F_p[u]/(u^3 - u - 1)` is a field is checked outside Lean (soundcalc
  `verify_field`).
* The Stage B AIR is abstract (`Model.Cons`, `Model.Op`, `Model.Term`), tied to
  the committed table by `Model.hBool` (the terminal evaluated on the Boolean
  cube is the batched constraint row) and `Model.hDeg` (the per-variable degree
  of the terminal is at most `8`). The concrete AIR is not re-derived here.
* Proof of work is a uniform `w`-bit draw that must be zero, independent of the
  queries: the success probability of one grinding attempt.
* The Stage A errors are the exact rationals that soundcalc computes for the
  Poseidon2 WHIR Stage A (`stages.stage_a(...).union`), imported as constants.
  The Stage A analysis itself is not re-proved here.
-/

open Finset Beep StageB.Params

namespace BeepSoundness

/-- The Stage B shape, read from `Params`. Both rounds fold `fold0 = fold1`
row bits, so the row count is `2 ^ fold0` in both. -/
def shape : Shape where
  n0 := domain0
  n1 := domain1
  K0 := width0
  K1 := width1
  m := deep
  k := fold0
  q0 := queries0
  q1 := queries1
  w0 := work0
  w1 := work1
  a0 := agree0
  a1 := agree1
  ℓ := airRowLog
  C := airConstraints
  Dz := airDegree
  No := openings
  Nc := functionalDegree + 2 - openings

/-- The list size of the hypothesis. -/
def listSize : ℕ := 2 ^ listLog

/-- **The list-decoding hypothesis** for both codes and every row count up to
`2 ^ k`. -/
def ListDecodable {F : Type} [Field F] [Fintype F] [DecidableEq F] (M : Model F shape) :
    Prop :=
  (∀ j ≤ shape.k, ListBound M.D0 shape.K0 shape.a0 listSize (Rows j)) ∧
    ∀ j ≤ shape.k, ListBound M.D1 shape.K1 shape.a1 listSize (Rows j)

/-- The Stage B soundness error at the `Params` instance. -/
def epsStageB : ℚ :=
  epsB shape extSize listSize (listSize * (width0 - 1)) (listSize * (width1 - 1))

/-- Stage A union error (soundcalc), non-zero-knowledge profile. -/
def stageANonZkNum : ℕ := 7452002539260243470017310694777394408979271185204332085696986882794273103297421420720467028053775797204310301720972006707412453646025273532308111723533602721356143866179999178013858111032339454329705774764476725049334431523944167345724161834670370672548618998635531850861681389121707721437567599350634132999551569493832913228322454066633140316971381053641725270231636016848014718616613920808088837206688545657768136382861887601270483187203234026405245007751607354286493812118737026081078383784844461129896163258755700415414322743068851728838845589093837734417627884241422278434288394587702388096177559559834524406186357294003752942697926961058748052727458181871563220890716668260971280733514440627971602753448812686295294208668922948658322024094603473540244177476338361440046006390892050646163419373373319450527991041596435720214757
def stageANonZkDen : ℕ := 8087348879068542115579015452245453770075734305231883492893054831632626307150339512891535486711301410968325653494259517344077105250611377887095080640535781937372279755385522728234314051960779404852679831588806957773400104551254197642702029635512776702962558515440779029573117581649344420331348977874132126795298696376514615140700151829828322315297997756655797820129707951041225789317772972974423812292017767944941494424907004486704802761327787201027409277606069977148866899415305753364371727284876115123282422674763672005021590460481722163166069366432958285795176949859304380575455632250440661603297909329696133638725068237586334918517804161788561271941098503414314697394872239215543137476122866302534831207496336239791754188618815816852057713686069443935766742146322270129401074965335600401388349707947455827958075816469980492564392957753134814534602706679221177016123392
def epsStageANonZk : ℚ := (stageANonZkNum : ℚ) / stageANonZkDen

/-- Stage A union error (soundcalc), zero-knowledge profile. -/
def stageAZkNum : ℕ := 255517001902263511816125562007389908667023896902436922326188928449737520987860550485991403379042812317625529919683278603195783496008826648345070651539360109899619115200594099605863860632971719
def stageAZkDen : ℕ := 298757015218369305331858009306835483351714211855311664902045968386847013705457691137700763665734387994106229785462088989835447096554938951748851563916337783098346676861696942020155000376650600874805827961132529063261307666146787328
def epsStageAZk : ℚ := (stageAZkNum : ℚ) / stageAZkDen

lemma epsStageB_nonneg : 0 ≤ epsStageB := by
  unfold epsStageB epsB; positivity

/-- **Conditional Stage B soundness.** -/
theorem beep_stage_b_sound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = extSize) (M : Model F shape) (Pr : Prover F shape)
    (U : Fin shape.n0 → Rows shape.k → F)
    (h_ld : ListDecodable M)
    (hU : ∀ c ∈ lst M.D0 shape.K0 shape.a0 U, ¬ Valid M c) :
    ((univ.filter (accept M Pr U)).card : ℚ) / Fintype.card (Coins F shape) ≤ epsStageB := by
  have hm : shape.m = 3 := rfl
  have he : ∀ K : ℕ, Fintype.card F ^ 3 * (listSize ^ 3 * (K - 1) ^ shape.m) ≤
      (listSize * (K - 1)) ^ 3 * Fintype.card F ^ shape.m := fun K => by
    rw [hm]; exact le_of_eq (by ring)
  have h := stage_b_sound (M := M) (Pr := Pr) (U := U) listSize _ _
    (by simp [shape, domain0, domainLog0, rowLog0]) (by simp [shape, domain1, domainLog1, rowLog1])
    h_ld.1 h_ld.2 (he _) (he _) hU
  rw [hF] at h
  exact div_le_of_le_mul₀ (by positivity) epsStageB_nonneg h

/-- The Stage B error is below `2^-130`. -/
theorem stage_b_bits : epsStageB < 1 / 2 ^ 130 := by
  simp only [epsStageB, epsB, stepCount, shape, listSize, extSize, goldilocks, extDegree,
    width0, width1, rowLog0, rowLog1, logDegree, fold0, fold1, domain0, domain1, domainLog0,
    domainLog1, invRate0, invRate1, agree0, agree1, agreeNum, agreeDen, deep, queries0,
    queries1, work0, work1, listLog, airRowLog, airConstraints, airDegree, openings,
    functionalDegree]
  norm_num

/-- The sharper bound used for the composition: `2^-128 / 4.9`. -/
theorem stage_b_sharp : epsStageB < 10 / (49 * 2 ^ 128) := by
  simp only [epsStageB, epsB, stepCount, shape, listSize, extSize, goldilocks, extDegree,
    width0, width1, rowLog0, rowLog1, logDegree, fold0, fold1, domain0, domain1, domainLog0,
    domainLog1, invRate0, invRate1, agree0, agree1, agreeNum, agreeDen, deep, queries0,
    queries1, work0, work1, listLog, airRowLog, airConstraints, airDegree, openings,
    functionalDegree]
  norm_num

/-- Stage A (non-ZK) plus Stage B is below `2^-128 / 1.9`. -/
theorem composed_nonzk : epsStageANonZk + epsStageB < 10 / (19 * 2 ^ 128) := by
  have hA : epsStageANonZk < 10 / (19 * 2 ^ 128) - 10 / (49 * 2 ^ 128) := by
    simp only [epsStageANonZk, stageANonZkNum, stageANonZkDen]; norm_num
  linarith [stage_b_sharp]

/-- Stage A (ZK) plus Stage B is below `2^-128 / 1.9`. -/
theorem composed_zk : epsStageAZk + epsStageB < 10 / (19 * 2 ^ 128) := by
  have hA : epsStageAZk < 10 / (19 * 2 ^ 128) - 10 / (49 * 2 ^ 128) := by
    simp only [epsStageAZk, stageAZkNum, stageAZkDen]; norm_num
  linarith [stage_b_sharp]

/-- **End to end**, non-ZK profile: Stage A error plus the accepting fraction of
Stage B is below `2^-129`, hence at least 128-bit security. -/
theorem beep_composed_nonzk {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = extSize) (M : Model F shape) (Pr : Prover F shape)
    (U : Fin shape.n0 → Rows shape.k → F)
    (h_ld : ListDecodable M)
    (hU : ∀ c ∈ lst M.D0 shape.K0 shape.a0 U, ¬ Valid M c) :
    epsStageANonZk +
      ((univ.filter (accept M Pr U)).card : ℚ) / Fintype.card (Coins F shape) < 1 / 2 ^ 128 := by
  have := beep_stage_b_sound hF M Pr U h_ld hU
  have := composed_nonzk
  have : (10 : ℚ) / (19 * 2 ^ 128) < 1 / 2 ^ 128 := by norm_num
  linarith

/-- **End to end**, ZK profile. -/
theorem beep_composed_zk {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = extSize) (M : Model F shape) (Pr : Prover F shape)
    (U : Fin shape.n0 → Rows shape.k → F)
    (h_ld : ListDecodable M)
    (hU : ∀ c ∈ lst M.D0 shape.K0 shape.a0 U, ¬ Valid M c) :
    epsStageAZk +
      ((univ.filter (accept M Pr U)).card : ℚ) / Fintype.card (Coins F shape) < 1 / 2 ^ 128 := by
  have := beep_stage_b_sound hF M Pr U h_ld hU
  have := composed_zk
  have : (10 : ℚ) / (19 * 2 ^ 128) < 1 / 2 ^ 128 := by norm_num
  linarith

end BeepSoundness

#print axioms BeepSoundness.beep_stage_b_sound
#print axioms BeepSoundness.stage_b_bits
#print axioms BeepSoundness.stage_b_sharp
#print axioms BeepSoundness.composed_nonzk
#print axioms BeepSoundness.composed_zk
#print axioms BeepSoundness.beep_composed_nonzk
#print axioms BeepSoundness.beep_composed_zk
