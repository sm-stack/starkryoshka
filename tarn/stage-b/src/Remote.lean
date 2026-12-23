import Air
import Claims
import Final
import Functional
open Tarn Tarn.Prelude
set_option maxRecDepth 32000

-- The entries of the satellite contracts. Tarn moves a frame to another
-- contract when it is total, takes one array and returns that array changed
-- by direct stores only. So each one runs its stage on a private array
-- and stores the results in the caller's.
namespace StageB

@[internal] def airStage (c : Array Word) : Surface.Pure (Array Word) := fun cd => kernel_do
  let r ← Air.airCheck (zeros C.size) c cd
  return c.set! C.ok r[C.ok]!

@[internal] def claimStage (c : Array Word) : Surface.Pure (Array Word) := fun cd => kernel_do
  let r ← Claim.claimValues (zeros C.size) c cd
  return c.set! C.claim r[C.claim]!

@[internal] def finalStage (t : Array Word) : Surface.Pure (Array Word) := fun cd => kernel_do
  let r ← Final.final (zeros E.size) t cd
  let mut t := t
  t[P.vals 0] := r[E.vals 18]!
  t[P.vals 1] := r[E.vals 19]!
  t[P.vals 2] := r[E.vals 20]!
  t[P.vals 3] := r[E.vals 21]!
  t[P.vals 4] := r[E.vals 22]!
  t[P.vals 5] := r[E.vals 23]!
  t[P.vals 6] := r[E.vals 24]!
  t[P.vals 7] := r[E.vals 25]!
  t[P.vals 8] := r[E.vals 26]!
  t[P.vals 9] := r[E.vals 27]!
  t[P.vals 10] := r[E.vals 28]!
  t[P.vals 11] := r[E.vals 29]!
  t[P.vals 12] := r[E.vals 30]!
  t[P.vals 13] := r[E.vals 31]!
  t[P.rest] := r[E.pack 0]!
  return t

@[internal] def functionalStage (t : Array Word) : Surface.Pure (Array Word) := fun cd => kernel_do
  let r ← Functional.project (zeros T.size) t cd
  return t.set! P.value r[T.value]!

-- Tarn v0.1.0-beta.1 proves a loop that calls a frame inside a satellite
-- only when the program also hashes a slice of the call data.
def anchor : Surface.Pure Word := fun cd => pure (Prelude.keccakSlice cd ⟨0, 32⟩)

end StageB
