import Verify
open Tarn hiding times
open StageBRvm

-- Read the records of verifier/arithmetic.rs. Inputs are independent of a
-- valid transcript, so every arithmetic register can reach its boundary.
def checkRecord (cd : Call) : Except (List Nat) Unit := do
  let read := fun i => wide (cd.word (24*i))
  let mut c := C.zeros
  for (start, count, offset) in [(C.words 0,9,0), (C.roots 0,8,9), (C.first,1,17),
      (C.pub 0,131,18), (C.alpha,1,149), (C.delta,1,150), (C.point 0,12,151),
      (C.opens 0,90,163), (C.bcoins 0,11,253), (C.poly 0,128,264)] do
    for i in [:count] do
      c := c.set! (start+i) (read (offset+i))
  c ← Air.permStage c cd
  let air ← Air.evaluate Air.S.zeros c cd
  -- Bus.run invokes Bus.evaluate and exports the selectors to the chip evaluator.
  c ← Rvm.Bus.run c cd
  let rvm ← Rvm.evaluate Rvm.R.zeros c cd
  c := c.set! C.rair rvm[Rvm.R.result]!
  c ← Value.run c cd
  let f ← Functional.project Functional.T.zeros c cd
  let mut b := Beep.B.zeros
  b := b.set! Beep.B.count 10
  b := b.set! Beep.B.gamma (read 392)
  for (start,count,offset) in [(Beep.B.coins 0,11,253), (Beep.B.z0 0,4,393),
      (Beep.B.z1 0,4,397), (Beep.B.y1 0,4,431), (Beep.B.val 0,10,435)] do
    for i in [:count] do
      b := b.set! (start+i) (read (offset+i))
  for i in [:13] do
    b := b.set! (Beep.B.xs i) (read (401+i) >>> 160)
  for i in [:10] do
    b := b.set! (Beep.B.pts i) (read (414+i) >>> 160)
  for i in [:96] do
    b := b.set! (Beep.B.data i) (cd.word (24*264+32*i))
  let e ← Fin.final Fin.E.zeros b cd
  if c[C.rok]! != 1 then throw [7]
  if e[Fin.E.ok]! != 1 then throw [8]
  let answers := #[air[Air.S.st 16]!, c[C.rsum]!, c[C.bus]!, c[C.rair]!,
    c[C.value]!, f[Functional.T.value]!, e[Fin.E.rest]!]
  for i in [:answers.size] do
    let got := thin answers[i]!
    let want := thin (read (424+i))
    if got != want then throw [i, got, want]

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let bytes ← IO.FS.readBinFile path
  let size := 445 * 24
  if bytes.size != 258 * size then return 2
  for i in [:258] do
    let cd : Call := ⟨fun j => if j < size then (bytes.get! (size*i+j)).toNat else 0,
      size, 0, { hash := fun _ => 0 }⟩
    match checkRecord cd with
    | .ok _ => pure ()
    | .error e => IO.eprintln s!"arithmetic record {i} failed {e}"; return 1
  IO.println "Rust and Lean agree on 258 arithmetic records across six stages"
  return 0
