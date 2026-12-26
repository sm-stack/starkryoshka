import Front
import Rvm
import Air
import Value
import Verify
open Tarn StageBRvm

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

def flow (cd : Call) : Except (List Nat) Log := do
  let mut log : Log := []
  let mut c := C.zeros
  c ← publics c cd
  log := log ++ [("transcript.publics", [word c[C.h]!])]
  log := log ++ [("ok.publics", [toString c[C.ok]!])]
  c ← deep0 c cd
  log := log ++ [("transcript.deep", [word c[C.h]!])]
  c ← reduceRows c cd
  log := log ++ [("alpha", [ef c[C.alpha]!])]
  log := log ++ [("point", (List.range 12).map fun j => ef c[C.point j]!)]
  log := log ++ [("claim", [ef c[C.claim]!])]
  log := log ++ [("delta", [ef c[C.delta]!])]
  log := log ++ [("ok.front", [toString c[C.ok]!])]
  c ← Rvm.run c cd
  log := log ++ [("replay.sum", [ef c[C.rsum]!]), ("replay.air", [ef c[C.rair]!]),
    ("ok.rvm", [toString c[C.rok]!])]
  c ← Air.run c cd
  log := log ++ [("relation", [ef c[C.relation]!])]
  c ← Value.run c cd
  log := log ++ [("value", [ef c[C.value]!]), ("ok.adm", [toString (c[C.adm 0]! != 0 && c[C.adm 1]! != 0)])]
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
  c ← Kernel0.run c cd
  c ← Kernel1.run c cd
  let total := c[C.ktotal 0]! + c[C.ktotal 1]!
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
