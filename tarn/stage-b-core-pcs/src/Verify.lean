import Inner
import Queries
import Rvm
import Air
import Value
import Functional
import Final
open Tarn.Surface B1
open scoped Tarn.Surface.WordOps
open Tarn (wiszero)
set_option maxRecDepth 32000

namespace B1

-- Tarn v0.1.0-beta.1 proves a loop that calls a frame inside a satellite
-- only when the program also hashes a slice of the call data (as in the
-- frozen core's `Remote.lean`).
def anchor : Tarn.Surface.Pure Nat := fun cd => pure (Tarn.Prelude.keccakSlice cd ⟨0, 32⟩)

@[internal] def finalStage (t : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let r ← Final.final E.zeros t cd
  let mut t := t
  t[P.ok] := r[E.ok]!
  t[P.rest] := r[E.rest]!
  return t

def run : Pure (List Nat) := Pure.withCall <| tarn_do
  require! (← Pure.callValue) == 0
  require! loadWord 0 >>> 224 == 0x8e760afe
  require! loadWord 4 == 32
  let length := loadWord 36
  require! 96 <= length
  require! length < 40096
  let len := length+68
  let padding := (32-(length &&& 31)) &&& 31
  require! len+padding == (← Pure.calldataLength)
  require! loadWord len == 0
  require! loadWord 68 < 256
  unchecked do
    let mut c := C.zeros
    for _ in [0:1] do
      c ← publics c
    c ← Inner.run c
    for _ in [0:1] do
      c ← deep0 c
    for _ in [0:1] do
      c ← reduceRows c
    c ← Air.permStage c
    c ← Rvm.run c
    c ← Air.run c
    require! c[C.ok] == 1
    require! c[C.rok] == 1
    require! thin c[C.relation] == thin c[C.claim]
    c ← Value.run c
    require! c[C.good] == 1
    let mut s := S.zeros
    for _ in [0:1] do
      s ← opening s c
    require! s[S.ok] == 1
    for _ in [0:1] do
      s ← sumcheck s 0 5
    for _ in [0:1] do
      s ← round1 s
    for _ in [0:1] do
      s ← weights s 0
    for _ in [0:1] do
      s ← sampleQueries s 0
    for _ in [0:1] do
      s ← leaves0 s s[S.cursor]
    let start := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s 0 start
    require! s[S.ok] == 1
    require! s[S.nodes 0] == loadWord proofAt
    for _ in [0:1] do
      s ← batchQueries s
    for _ in [0:1] do
      s ← sumcheck s 5 10
    let final := s[S.cursor]
    for _ in [0:1] do
      s ← terminal s final
    for _ in [0:1] do
      s ← sampleQueries s 1
    for _ in [0:1] do
      s ← weights s 5
    for _ in [0:1] do
      s ← leaves1 s s[S.cursor]
    let start1 := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s 1 start1
    require! s[S.ok] == 1
    require! s[S.nodes 0] == s[S.root1]
    require! s[S.cursor] == len
    -- The final polynomial and the challenges for Final and the functional.
    let mut t := P.zeros
    for _ in [0:1] do
      t ← load t final
    require! clean t[P.value] == 1
    for j in [0:14] do
      t[P.xs0 j] := s[S.xs j]
    for j in [0:10] do
      t[P.xs1 j] := s[S.pts j]
      t[P.val1 j] := s[S.val j]
    for k in [0:4] do
      t[P.z0 k] := c[C.z0 k]
      t[P.z1 k] := s[S.z1 k]
      t[P.y1v k] := s[S.y k]
    t[P.count] := s[S.count]
    t[P.gamma] := s[S.gamma]
    for i in [0:10] do
      t[P.coins i] := s[S.coins i]
      c[C.bcoins i] := s[S.coins i]
    t ← finalStage t
    require! t[P.ok] == 1
    for i in [0:128] do
      c[C.poly i] := t[P.poly i]
    c ← Functional.run c
    require! thin (sub s[S.claim] t[P.rest]) == thin c[C.ktotal]
    return [1 + ((← anchor) &&& 0)]

end B1
