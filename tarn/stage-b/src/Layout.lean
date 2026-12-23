import Protocol
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB

-- Block positions of both production policies (mode 0 public, 1 private).
def nT (mode : Nat) := choose mode 137 103
def nP (mode : Nat) := choose mode 631 608
def qOf (mode r : Nat) := choose r (choose mode 14 15) (choose mode 18 20)
def root1Of (mode : Nat) := choose mode 41 39
def nonceOf (mode r : Nat) := choose r (choose mode 121 88) (choose mode 43 41)
def shiftOf (mode r : Nat) := choose r (choose mode 125 92) (choose mode 48 47)
def finalOf (mode : Nat) := choose mode 57 56
-- Block of the sumcheck message of Stage A WHIR variable i.
def foldOf (mode i : Nat) :=
  choose (wlt i 5) (34 + 2*mode + i) (choose (wlt i 9) (47 + mode + i) (choose mode 120 87 + i))

-- Cell of pinned value u in claim order as col <<< 9 ||| row mod 512, or 0
-- when the public policy has no such value. The values are the state words
-- from C.words 1: key and output words, capacity, both roots, the Stage A
-- draws, its terminal claims, the first chain row and the last row.
def pinCell (n : Nat) : Nat :=
  let mode := n / 87
  let u := n % 87
  let i := u - 19
  let blk := if i < 13 then 2 + i/4 else if i = 13 then 6 else if i < 26 then 7 + mode + 2*(i-14)
    else if i = 26 then 31 + 2*mode else if i < 29 then 32 + 2*mode else if i = 29 then 33 + 2*mode
    else if i < 47 then foldOf mode (i-30) else if i = 47 then root1Of mode
    else if i = 48 then shiftOf mode 0 + 4 else shiftOf mode 1 + 3
  let part := if i < 13 then i % 4 else if i = 28 ∨ i = 29 then 1 else 0
  if u < 7 then (u+1)*512
  else if u < 11 then (u+5)*512
  else if u < 19 then ((u-11) % 4)*512 + 3*(if u < 15 then 1 else root1Of mode)
  else if u < 69 then (if mode = 0 ∧ (i = 13 ∨ i = 26 ∨ i = 46) then 0 else (32+3*part)*512 + 3*blk + 2)
  else if u < 77 then (3*((u-69) % 4))*512 + 3*(30 + 2*mode + (u-69)/4)
  else if u < 81 then (12+u-77)*512 + 3*nT mode
  else if u < 85 then (49+u-81)*512 + 3*nT mode + 2
  else (if u = 85 then 53 else 58)*512 + (3*nP mode - 1) % 512

table! pins : Array Nat := (Array.range 174).map pinCell

end StageB
