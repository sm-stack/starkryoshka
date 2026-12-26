/-!
# Stage B RVM parameters

Pure natural-number constants of the Stage B BEEP n18 outer proof of the RVM
core machine (`crates/stage-b-rvm`), shared by the soundness package
(`../soundness/`) and the Tarn verifier. No imports, no axioms.

The committed table has `2 ^ logDegree = 2^18` entries: 64 round-0 rows of
the same `2^12` coefficients as the frozen n17 table (`tarn/stage-b`), so
round 0 folds six row bits. The folded row is recommitted as 32 rows of
`2^7` coefficients, as in n17, and folded with five coins. Both
Reed–Solomon codes, their domains, agreements and the Dual-LP list bound
are those of `tarn/stage-b/src/Params.lean`; only the round-0 fold count,
the query schedule and the AIR differ.
-/

namespace StageBRvm.Params

/-- The Goldilocks prime `2^64 - 2^32 + 1`. -/
def goldilocks : Nat := 18446744069414584321

/-- Degree of the extension field `F_p[u] / (u^3 - u - 1)`. -/
def extDegree : Nat := 3

/-- Size of the extension field. -/
def extSize : Nat := goldilocks ^ extDegree

/-- Variables of the committed multilinear table (`2^12` rows by 64 columns). -/
def logDegree : Nat := 18

/-- Fold coins of round 0 and round 1 (`k = [6, 5]`, `beep::MAX_FOLD0` and
`beep::FOLD`). -/
def fold0 : Nat := 6
def fold1 : Nat := 5

/-- Rows of the round-0 and round-1 matrices. -/
def rows0 : Nat := 2 ^ fold0
def rows1 : Nat := 2 ^ fold1

/-- Log of the row length of each committed matrix. -/
def rowLog0 : Nat := logDegree - fold0
def rowLog1 : Nat := logDegree - fold0 - fold1

/-- Coefficients per row in round 0 and round 1. -/
def width0 : Nat := 2 ^ rowLog0
def width1 : Nat := 2 ^ rowLog1

/-- Log inverse rates of the two codes. -/
def invRate0 : Nat := 10
def invRate1 : Nat := 14

/-- Log sizes of the public random evaluation domains (`PRODUCTION.domain_log`). -/
def domainLog0 : Nat := rowLog0 + invRate0
def domainLog1 : Nat := rowLog1 + invRate1

/-- Sizes of the evaluation domains. -/
def domain0 : Nat := 2 ^ domainLog0
def domain1 : Nat := 2 ^ domainLog1

/-- Bits of a domain word (the top 63 bits of a Keccak word). -/
def domainBits : Nat := 63

/-- Agreement thresholds, as in n17: the Dual-LP band certificates prove
these list decodable. -/
def agree0 : Nat := 20000
def agree1 : Nat := 942

/-- Repeated domain positions tolerated by the domain count. -/
def collisions : Nat := 8

/-- Out-of-domain samples per round (row-DEEP, `beep::DEEP`). -/
def deep : Nat := 4

/-- Queries per round (`PRODUCTION.queries`). -/
def queries0 : Nat := 13
def queries1 : Nat := 10

/-- Proof-of-work bits before each round of queries (`PRODUCTION.work`). -/
def work0 : Nat := 29
def work1 : Nat := 21

/-- Log of the list size `L` proved for both codes. -/
def listLog : Nat := 96

/-- Stage B RVM AIR: row variables (`layout::ROW_LOG`), constraints and
constraint degree (`ZC_DEGREE`). -/
def airRowLog : Nat := 12
def airConstraints : Nat := 260
def airDegree : Nat := 8

/-- Openings: current, next-row and shifted columns (`layout::OPENINGS`). -/
def openings : Nat := 64 + 20 + 6

/-- Largest power of the opening and claim batching coin
(`FUNCTIONAL_DEGREE`). -/
def functionalDegree : Nat := 4903

end StageBRvm.Params
