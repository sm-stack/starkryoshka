import Front
import Rvm
import Air
import Value
import Verify
open Tarn hiding times
open StageBRvm

/-
Gate G1 harness: runs the Tarn sources of the verifier in Lean on a call
data file, with a Lean Keccak-256 as the chain's hash, and prints the
intermediate values that `crates/stage-b-rvm` exports from its verifier
(`intermediates_for_the_lean_port`), as JSON. `scripts/stage_b_rvm.py
replay` builds the sources and compares the two.

    lake env lean --run ../harness/Replay.lean <calldata>
-/

namespace K
def RC : Array UInt64 := #[0x0000000000000001,0x0000000000008082,0x800000000000808A,0x8000000080008000,0x000000000000808B,0x0000000080000001,0x8000000080008081,0x8000000000008009,0x000000000000008A,0x0000000000000088,0x0000000080008009,0x000000008000000A,0x000000008000808B,0x800000000000008B,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x000000000000800A,0x800000008000000A,0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]
def ROT : Array Nat := #[0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14]
-- index x + 5 y
def rol (x : UInt64) (n : Nat) : UInt64 := if n == 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)
def f (A0 : Array UInt64) : Array UInt64 := Id.run do
  let mut A := A0
  for r in [0:24] do
    let C := (List.range 5).toArray.map fun x => A[x]! ^^^ A[x+5]! ^^^ A[x+10]! ^^^ A[x+15]! ^^^ A[x+20]!
    let D := (List.range 5).toArray.map fun x => C[(x+4)%5]! ^^^ rol C[(x+1)%5]! 1
    for i in [0:25] do
      A := A.set! i (A[i]! ^^^ D[i%5]!)
    let mut B := Array.replicate 25 (0:UInt64)
    for x in [0:5] do
      for y in [0:5] do
        B := B.set! (y + 5*((2*x+3*y)%5)) (rol A[x+5*y]! ROT[x+5*y]!)
    for x in [0:5] do
      for y in [0:5] do
        A := A.set! (x+5*y) (B[x+5*y]! ^^^ ((~~~ B[(x+1)%5+5*y]!) &&& B[(x+2)%5+5*y]!))
    A := A.set! 0 (A[0]! ^^^ RC[r]!)
  return A
def keccak (bytes : List Nat) : Nat := Id.run do
  let mut data := (bytes.map (fun b => (b % 256).toUInt8)).toArray ++ #[1]
  while data.size % 136 != 0 do data := data.push 0
  data := data.set! (data.size-1) (data[data.size-1]! ||| 0x80)
  let mut A := Array.replicate 25 (0:UInt64)
  let mut i := 0
  while i < data.size do
    for j in [0:17] do
      let mut w : UInt64 := 0
      for k in [0:8] do
        w := w ||| ((data[i+8*j+k]!).toUInt64 <<< (8*k).toUInt64)
      A := A.set! j (A[j]! ^^^ w)
    A := f A
    i := i + 136
  let mut out : Nat := 0
  for j in [0:4] do
    for k in [0:8] do
      out := out * 256 + ((A[j]! >>> (8*k).toUInt64) &&& 0xff).toNat
  return out
end K

def chain : Chain := { hash := K.keccak }
def mkCall (b : ByteArray) : Call :=
  ⟨fun o => if o < b.size then (b.get! o).toNat else 0, b.size, 0, chain⟩

def hexN (width : Nat) (x : Nat) : String :=
  let digits := (Nat.toDigits 16 x)
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

-- An extension register as its 24-byte wire form.
def ef (x : Nat) : String := "\"" ++ hexN 48 (thin x) ++ "\""
def word (x : Nat) : String := "\"" ++ hexN 64 x ++ "\""

abbrev Log := List (String × List String)

-- Expand the coefficients that the optimized evaluator contracts with a
-- row or column sum. This only runs in the harness. It does not put the
-- 104 zerocheck powers or the query coefficients into the EVM buffer.
def powers (x : Nat) (n : Nat) : Array Nat := Id.run do
  let mut a := #[StageBRvm.one]
  for i in [:n] do
    a := a.push (times a[i]! x)
  return a

def nativeLog (c : Array Nat) (v terminal : Nat) : Log := Id.run do
  let words := Value.key.toList.map ofBase ++ (List.range 9).map (fun i => c[C.words i]!)
  let mut zc := #[]
  for j in [:13] do
    zc := zc ++ (powers c[C.pub (pPoint+j)]! 8).extract 1 9
  let mut sc := Array.replicate 38 0
  let mut suffix := Array.replicate 20 StageBRvm.one
  for j in [:19] do
    let i := 18-j
    let x := c[C.pub (pCoins+i)]!
    let q := times1 (times x (sub x StageBRvm.one)) half
    let w := suffix[i+1]!
    suffix := suffix.set! i (times w (sub x (2*q)))
    sc := (sc.set! (2*i) (times w (sub (StageBRvm.one+3*q) (2*x)))).set! (2*i+1) (times w q)
  let g := c[C.pub pGamma0]!
  let gs := (powers g 30).extract 2 31
  let hs := (powers c[C.pub pGamma1]! 21).extract 1 22
  let answers := gs.map (times suffix[5]!) ++ hs.map (times suffix[10]!) ++ Array.replicate 8 0
  let y := c[C.pub pV]!
  return [("replay.statement",words.map ef), ("replay.value",[ef v]),
    ("replay.leaf",[ef (powers c[C.pub pAlpha]! 68)[68]!]), ("replay.zc",zc.toList.map ef),
    ("replay.sc",sc.toList.map ef), ("replay.ood",[ef (times g suffix[5]!)]),
    ("replay.answers",answers.toList.map ef), ("replay.terms0",gs.toList.map (ef ∘ times y)),
    ("replay.terms1",hs.toList.map (ef ∘ times y)), ("replay.terminal",[ef terminal])]

-- Force the exceptional inputs that a valid proof almost never encounters.
-- Check each denominator separately, then each WHIR exclusion at a known root.
def checkExclusions (c : Array Nat) (cd : Call) : Except (List Nat) Unit := do
  let beta := c[C.pub pBus]!
  for i in [:9] do
    let den := StageBRvm.one + times1 beta (4+i) + times (square beta) c[C.words i]!
    let pole := c.set! (C.pub (pBus+1)) (times1 den 1)
    let (_,ok) ← Rvm.Bus.publicSum pole cd
    if ok != 0 then throw [i]
  let (_,a,_) ← Value.terminal (c.set! (C.pub pOod) StageBRvm.one) 0 cd
  let (_,_,b) ← Value.terminal (c.set! (C.pub pOod) (ofBase 7)) 0 cd
  if thin a != 0 || thin b != 0 then throw [9]

def flow (cd : Call) : Except (List Nat) Log := do
  let mut log : Log := []
  let mut c := C.zeros
  c ← publics c cd
  log := log ++ [("transcript.publics", [word c[C.h]!])]
  log := log ++ [("ok.publics", [toString c[C.ok]!])]
  c ← deep0 c cd
  log := log ++ [("transcript.deep", [word c[C.h]!])]
  let (h0,_) ← challenge c[C.h]! 0x5616c706861 0 cd
  let mut h := h0
  let mut rho := #[]
  for j in [:12] do
    let (h1,x) ← challenge h 0x372686f j cd
    rho := rho.push (ef x)
    h := h1
  log := log ++ [("rho",rho.toList)]
  c ← reduceRows c cd
  log := log ++ [("transcript.beep",[word c[C.h]!])]
  log := log ++ [("alpha", [ef c[C.alpha]!])]
  log := log ++ [("point", (List.range 12).map fun j => ef c[C.point j]!)]
  log := log ++ [("claim", [ef c[C.claim]!])]
  log := log ++ [("delta", [ef c[C.delta]!])]
  log := log ++ [("ok.front", [toString c[C.ok]!])]
  c ← Air.permStage c cd
  c ← Rvm.run c cd
  log := log ++ [("replay.sum", [ef c[C.rsum]!]), ("replay.air", [ef c[C.rair]!]),
    ("ok.rvm", [toString c[C.rok]!])]
  checkExclusions c cd
  let v ← mainValue c cd
  let (terminal,_,_) ← Value.terminal c v cd
  log := log ++ nativeLog c v terminal
  let air ← Air.evaluate Air.S.zeros c cd
  log := log ++ [("selectors",(List.range 16).map fun i => ef air[Air.S.sel i]!)]
  c ← Air.run c cd
  log := log ++ [("relation", [ef c[C.relation]!])]
  c ← Value.run c cd
  let openings ← Value.openingSum c c[C.delta]! 0 cd
  log := log ++ [("openings.value",[ef openings]), ("claims.value",[ef (sub c[C.value]! openings)])]
  log := log ++ [("value", [ef c[C.value]!]), ("ok.adm", [toString (thin c[C.adm 0]! != 0 && thin c[C.adm 1]! != 0)])]
  -- The BEEP opening as `run` drives it.
  let len := cd.size
  let mut b := Beep.B.zeros
  b := b.set! Beep.B.h c[C.h]!
  b := b.set! Beep.B.claim c[C.value]!
  b := b.set! Beep.B.root (cd.word proofAt)
  b := b.set! Beep.B.len (len - pcsAt)
  for j in [0:24] do
    b := b.set! (Beep.B.b0 j) c[C.b0 j]!
  for t in [0:4] do
    b := b.set! (Beep.B.y0 t) c[C.y0 t]!
    b := b.set! (Beep.B.z0 t) c[C.z0 t]!
  for k in [0:1024] do
    b := b.set! (Beep.B.data k) (cd.word (pcsAt+32*k))
  b ← Beep.openStage b cd
  log := log ++ [("ok.opening", [toString b[Beep.B.ok]!])]
  b ← Fin.finalStage b cd
  log := log ++ [("ok.final", [toString b[Beep.B.fok]!])]
  log := log ++ [("kernel.coins", (List.range 11).map fun j => ef b[Beep.B.coins j]!)]
  let fin := pcsAt + b[Beep.B.fin]!
  for j in [0:11] do
    c := c.set! (C.bcoins j) b[Beep.B.coins j]!
  for j in [0:128] do
    c := c.set! (C.poly j) (wide (cd.word (fin+24*j)))
  log := log ++ [("kernel.poly", (List.range 128).map fun j => ef c[C.poly j]!)]
  let s ← Functional.fields Functional.T.zeros c cd
  let s ← Functional.columnSums s 0 cd
  let s ← Functional.kernels s 0 cd
  log := log ++ [("kernel.rows",[ef (← Functional.openingRows s cd)])]
  c ← Functional.run c cd
  let total := c[C.ktotal]!
  log := log ++ [("kernel.total", [ef total])]
  log := log ++ [("claim.final", [ef (sub b[Beep.B.claim]! b[Beep.B.rest]!)])]
  let r ← run cd
  log := log ++ [("run", r.map toString)]
  return log

def render (l : Log) : String :=
  "{\n" ++ ",\n".intercalate (l.map fun (k, v) => s!"  \"{k}\": [{", ".intercalate v}]") ++ "\n}"

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "usage: Replay.lean <calldata>"; return 2
  let b ← IO.FS.readBinFile path
  if K.keccak [] != 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 then
    IO.eprintln "Keccak self-test failed"; return 1
  match flow (mkCall b) with
  | .ok l => IO.println (render l); return 0
  | .error e => IO.println s!"revert {e}"; return 1
