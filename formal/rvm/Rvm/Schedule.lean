/-! The schedule of a WHIR opening, `WhirParams` of `core/whir/src/lib.rs`.

`Compiled/Verifier` has the schedule of `Policy::AGG_SHRINK_N20`, under which every child
of an aggregate is proved. This module is constructive. -/
namespace Rvm

/-- The fields of `WhirParams` that a direct opening of two tables without masks reads. The
lists have one entry for each round. -/
structure WhirSchedule where
  /-- Variables of the committed polynomials. -/
  logDegree : Nat
  logInvRate : Nat
  foldingFactors : List Nat
  /-- By how much the logarithm of the domain shrinks after each round. -/
  domainShrink : List Nat
  queries : List Nat
  /-- Bits of work before the queries of each round. -/
  workBits : List Nat
  /-- Points out of the domain after each round but the last. -/
  oodSamples : List Nat
  batchSize : Nat
deriving DecidableEq

namespace WhirSchedule

/-- `FOLD_LOG`: the variables that one query folds. The leaves have sixteen values. -/
def FOLD_LOG : Nat := 4

variable (s : WhirSchedule)

def rounds : Nat := s.foldingFactors.length
/-- `WhirParams::domain`, the logarithm of the domain of round `i`. -/
def domain (i : Nat) : Nat := s.logDegree + s.logInvRate - (s.domainShrink.take i).sum
/-- `WhirParams::height`, the bits of a query index of round `i`. -/
def height (i : Nat) : Nat := s.domain i - FOLD_LOG
/-- Levels of the quaternary tree of round `i`. -/
def levels (i : Nat) : Nat := s.height i / 2
def queryCount (i : Nat) : Nat := s.queries.getD i 0
def work (i : Nat) : Nat := s.workBits.getD i 0
/-- Variables of the polynomial that the last round sends. -/
def closing : Nat := s.logDegree - FOLD_LOG * s.rounds
/-- Claims that round `i` adds: one for each query, and one for the point out of the domain,
which the last round does not have. -/
def claims (i : Nat) : Nat := s.queryCount i + if i + 1 < s.rounds then 1 else 0

/-- What the recursive verifier needs of a schedule. `WhirParams::validate_suite` also bounds
the sizes of its buffers. Every round folds four variables, so `FOLD_LOG * i` variables are
folded before round `i`. A quaternary tree needs an even height, and a digit row reads
between 8 and 14 digits. -/
def WellFormed : Prop :=
  0 < s.rounds ∧
  s.foldingFactors = List.replicate s.rounds FOLD_LOG ∧
  (s.domainShrink.length = s.rounds ∧ s.queries.length = s.rounds ∧
    s.workBits.length = s.rounds) ∧
  s.oodSamples = List.replicate (s.rounds - 1) 1 ∧
  s.batchSize = 2 ∧
  FOLD_LOG * s.rounds ≤ s.logDegree ∧
  (∀ i < s.rounds, s.height i % 2 = 0 ∧ 8 ≤ s.levels i ∧ s.domain i ≤ 32) ∧
  ∀ i < s.rounds, 0 < s.queryCount i ∧ s.work i % 2 = 0 ∧ 16 ≤ s.work i ∧ s.work i ≤ 28

instance : Decidable s.WellFormed := by
  unfold WellFormed
  infer_instance

end WhirSchedule

end Rvm
