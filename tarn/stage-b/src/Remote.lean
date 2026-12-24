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
  t[P.ok] := r[E.ok]!
  t[P.rest] := r[E.rest]!
  return t

@[internal] def functionalStage (t : Array Word) : Surface.Pure (Array Word) := fun cd => kernel_do
  let r ← Functional.project (zeros T.size) t cd
  return t.set! P.value r[T.value]!

-- Tarn v0.1.0-beta.1 proves a loop that calls a frame inside a satellite
-- only when the program also hashes a slice of the call data.
def anchor : Surface.Pure Word := fun cd => pure (Prelude.keccakSlice cd ⟨0, 32⟩)

end StageB
