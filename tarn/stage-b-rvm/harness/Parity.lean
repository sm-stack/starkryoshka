import Lean.Data.Json
import Verify
open Tarn StageBRvm

/-
Mutation parity harness (M2B.4): runs the Tarn sources of the verifier in
Lean, with a Lean Keccak-256 as the chain's hash, on both fixtures and on
every case of `contracts/test/fixtures/mutations.json`, which
`crates/stage-b-rvm` (`mutation_vectors_for_the_l1_parity`) checks Rust
rejects and the Foundry suite checks the EVM rejects. Prints one line per
case and exits 1 unless the fixtures return 1 and every case reverts.

    lake env lean --run ../harness/Parity.lean <repository root> [<shard> <shards>]

A shard runs the cases whose number is `shard` modulo `shards`.
-/

namespace K
def RC : Array UInt64 := #[0x0000000000000001,0x0000000000008082,0x800000000000808A,0x8000000080008000,0x000000000000808B,0x0000000080000001,0x8000000080008081,0x8000000000008009,0x000000000000008A,0x0000000000000088,0x0000000080008009,0x000000008000000A,0x000000008000808B,0x800000000000008B,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x000000000000800A,0x800000008000000A,0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]
def ROT : Array Nat := #[0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14]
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

def hexBytes (s : String) : ByteArray := Id.run do
  let cs := (String.toList s).toArray.extract 2
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (16 * digit cs[2*i]! + digit cs[2*i+1]!).toUInt8
  return out

def word (n : Nat) : ByteArray :=
  ⟨((List.range 32).map fun i => (n / 256 ^ (31 - i) % 256).toUInt8).toArray⟩

-- verify(bytes) on zkvm || V || hash || proof, as the registry encodes it.
def calldata (zkvm : ByteArray) (statement proof : ByteArray) : ByteArray :=
  let input := zkvm ++ statement.extract 1 65 ++ proof
  let pad := (32 - input.size % 32) % 32
  ⟨#[0x8e, 0x76, 0x0a, 0xfe]⟩ ++ word 32 ++ word input.size ++ input ++ ⟨Array.replicate pad 0⟩

def outcome (b : ByteArray) : String :=
  let cd : Call := ⟨fun o => if o < b.size then (b.get! o).toNat else 0, b.size, 0, chain⟩
  match run cd with
  | .ok r => s!"return {r}"
  | .error _ => "revert"

def main (args : List String) : IO UInt32 := do
  let some root := args.head? | IO.eprintln "usage: Parity.lean <repository root> [<shard> <shards>]"; return 2
  let shard := (args[1]?.bind String.toNat?).getD 0
  let shards := max 1 ((args[2]?.bind String.toNat?).getD 1)
  let fixtures := #["production", "counter"]
  let mut proofs := #[]
  let mut statements := #[]
  for n in fixtures do
    proofs := proofs.push (← IO.FS.readBinFile s!"{root}/crates/stage-b-rvm/fixtures/{n}.bin")
    statements := statements.push (← IO.FS.readBinFile s!"{root}/crates/stage-b-rvm/fixtures/{n}.statement")
  let mut bad := 0
  let mut count := 0
  for i in [0:2] do
    let got := outcome (calldata (word 3) statements[i]! proofs[i]!)
    IO.println s!"{fixtures[i]!}: {got}"
    if got != "return [1]" then bad := bad + 1
  let text ← IO.FS.readFile s!"{root}/tarn/stage-b-rvm/contracts/test/fixtures/mutations.json"
  let .ok j := Lean.Json.parse text | IO.eprintln "mutations.json"; return 2
  let get (k : String) : Array Lean.Json := match j.getObjValD k with
    | .arr a => a
    | _ => #[]
  let names := get "names"
  let nat (x : Lean.Json) : Nat := match x.getNat? with | .ok n => n | .error _ => 0
  let str (x : Lean.Json) : String := match x.getStr? with | .ok s => s | .error _ => ""
  for c in [0:names.size] do
    if c % shards != shard then continue
    count := count + 1
    let f := nat (get "fixtures")[c]!
    let at0 := nat (get "at")[c]!
    let put := hexBytes (str (get "put")[c]!)
    let len := nat (get "len")[c]!
    let base := proofs[f]!
    let mut proof := ByteArray.mk (Array.replicate len 0)
    for i in [0:min len base.size] do
      proof := proof.set! i (base.get! i)
    for i in [0:put.size] do
      proof := proof.set! (at0 + i) (put.get! i)
    let got := outcome (calldata (hexBytes (str (get "zkvm")[c]!)) statements[f]! proof)
    IO.println s!"{str names[c]!}: {got}"
    if got != "revert" then bad := bad + 1
  IO.println s!"{count} mutations, {bad} disagreements"
  return if bad == 0 then 0 else 1
