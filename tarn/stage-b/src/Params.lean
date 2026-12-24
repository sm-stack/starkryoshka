/-!
# Stage B parameters

Pure natural-number constants shared by the Tarn verifier (`src/`) and the
soundness package (`soundness/`). The file has no imports and declares no
axioms, so both sides read the same numbers.

The polynomial commitment is row-matrix BEEP over random Reed–Solomon codes.
The committed table has `2 ^ logDegree` entries, laid out as `rows` rows of
`2 ^ (logDegree - fold0)` coefficients. Round 0 folds the rows with `fold0`
sumcheck coins. The folded row, `2 ^ (logDegree - fold0)` coefficients, is
recommitted as `rows` rows of `2 ^ (logDegree - fold0 - fold1)` coefficients
and folded again. The verifier then reads the final polynomial in the clear.
-/

namespace StageB.Params

/-- The Goldilocks prime `2^64 - 2^32 + 1`. -/
def goldilocks : Nat := 18446744069414584321

/-- Degree of the extension field `F_p[u] / (u^3 - u - 1)`. -/
def extDegree : Nat := 3

/-- Size of the extension field. -/
def extSize : Nat := goldilocks ^ extDegree

/-- Variables of the committed multilinear table (`2^11` rows by 64 columns). -/
def logDegree : Nat := 17

/-- Fold coins of round 0 and round 1 (`k = [5, 5]`). -/
def fold0 : Nat := 5
def fold1 : Nat := 5

/-- Rows of each committed matrix (`2 ^ fold0 = 2 ^ fold1`). -/
def rows : Nat := 32

/-- Log of the row length of each committed matrix. -/
def rowLog0 : Nat := logDegree - fold0
def rowLog1 : Nat := logDegree - fold0 - fold1

/-- Coefficients per row in round 0 and round 1. -/
def width0 : Nat := 2 ^ rowLog0
def width1 : Nat := 2 ^ rowLog1

/-- Log inverse rates of the two codes. -/
def invRate0 : Nat := 10
def invRate1 : Nat := 14

/-- Log sizes of the public random evaluation domains `D_0, D_1 ⊂ F_p`. -/
def domainLog0 : Nat := rowLog0 + invRate0
def domainLog1 : Nat := rowLog1 + invRate1

/-- Sizes of the evaluation domains. -/
def domain0 : Nat := 2 ^ domainLog0
def domain1 : Nat := 2 ^ domainLog1

/-- Bits of a domain word: a point of `D_0` or `D_1` is the top `domainBits`
bits of a Keccak word, so `|I| = 2 ^ domainBits < p` and `I ↪ F_p`. -/
def domainBits : Nat := 63

/-- Agreement thresholds in quarters of the row length: a word is close to a
codeword if they agree on at least this many domain points (`1 - δ = 5.25 ρ`
in round 0 and `8 ρ` in round 1). These are the agreements the Dual-LP band
certificates prove list decodable, with about 8% slack over the largest band
budget. -/
def agreeQuarters0 : Nat := 21
def agreeQuarters1 : Nat := 32
def agree0 : Nat := agreeQuarters0 * width0 / 4
def agree1 : Nat := agreeQuarters1 * width1 / 4

/-- Repeated domain positions tolerated by the domain count: the certificates
are for agreement `agree - collisions` on distinct points. -/
def collisions : Nat := 8

/-- Out-of-domain samples per round (row-DEEP, `m`). -/
def deep : Nat := 4

/-- Queries per round. -/
def queries0 : Nat := 14
def queries1 : Nat := 10

/-- Proof-of-work bits before each round of queries. -/
def work0 : Nat := 25
def work1 : Nat := 22

/-- Log of the list size `L` proved for both codes. -/
def listLog : Nat := 96

/-- Stage B AIR: row variables, constraints and constraint degree. -/
def airRowLog : Nat := 11
def airConstraints : Nat := 252
def airDegree : Nat := 8

/-- Openings: current, next-row and three-rows-ahead columns. -/
def openings : Nat := 64 + 20 + 5

/-- Largest power of the opening and claim batching coin. -/
def functionalDegree : Nat := 1767

end StageB.Params
