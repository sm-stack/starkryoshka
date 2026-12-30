/-! Parameters of the outer n17 code shared with soundcalc. The fixed core interleaves 128 rows over the same domains. -/
namespace BeepVmless.Params
def goldilocks : Nat := 18446744069414584321
def extDegree : Nat := 3
def extSize : Nat := goldilocks ^ extDegree
def logDegree : Nat := 17
def fold0 : Nat := 5
def fold1 : Nat := 5
def rows : Nat := 32
def rowLog0 : Nat := logDegree - fold0
def rowLog1 : Nat := logDegree - fold0 - fold1
def width0 : Nat := 2 ^ rowLog0
def width1 : Nat := 2 ^ rowLog1
def invRate0 : Nat := 10
def invRate1 : Nat := 14
def domainLog0 : Nat := rowLog0 + invRate0
def domainLog1 : Nat := rowLog1 + invRate1
def domain0 : Nat := 2 ^ domainLog0
def domain1 : Nat := 2 ^ domainLog1
def domainBits : Nat := 63
def agree0 : Nat := 20000
def agree1 : Nat := 942
def collisions : Nat := 8
def deep : Nat := 4
def queries0 : Nat := 14
def queries1 : Nat := 10
def work0 : Nat := 22
def work1 : Nat := 21
def listLog : Nat := 96
def airRowLog : Nat := 11
def airConstraints : Nat := 200
def airDegree : Nat := 8
def openings : Nat := 64 + 20 + 6
def functionalDegree : Nat := 320
end BeepVmless.Params
