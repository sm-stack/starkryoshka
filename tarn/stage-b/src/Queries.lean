import Opening
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB

-- One modexp call per distinct leaf. A failed call reverts. The caller
-- also verifies x * inverse = 1 before using the returned word.
def inverse (x : Nat) : Pure Nat := tarn_do
  let some w ← Tarn.Core.precompile .modexp (List.flatMap Tarn.wordBytes [32, 32, 32, x, p-2, p]) | revert! []
  return w

-- The query log height is 25 or 23. Exponentiate the corresponding
-- generator by the sampled index, then move to the coset with shift 2.
def basePoint (round index : Nat) : Pure Nat := tarn_do
  let mut base := choose round 0x45f4dfc5bbf874191c0d2f3c368a39d1bb6953658eb4f0fd
    0x257b70b8398fedca87eb844f8969434014ac8917abc8d20c
  let mut x := 2
  for j in [0:25] do
    if ((index >>> j) &&& 1) == 1 then x := mul x base
    base := mul base base
  return x

-- Keep draws in transcript order, then insertion-sort a separate list.
-- Before draw j its unique length is at most j < 18. During insertion
-- the displaced suffix is shifted at most one slot to the right.
def sampleQueries (input : Array Nat) (round : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let mut h ← Pure.keccakPacked [(0x060000000300000020,23,9),(s[S.h],0,32),
      (4,28,4),(round,28,4),(8,28,4),(loadWord pos,0,8)]
    s[S.ok] := s[S.ok] &&& wiszero (h >>> (230+2*round))
    let mut n := 0
    for j in [0:(choose round 15 18)] do
      h ← drawHash h 0x057175657279 round j 0
      let idx := h >>> (231+2*round)
      s[S.draw j] := idx
      let mut slot := n
      let mut fresh := 1
      for i in [0:(n &&& 31)] do
        let v := s[S.sorted i]
        if v >= idx && slot == n then
          slot := i
          fresh := wlt idx v
      if fresh == 1 then
        for k in [0:((n-slot) &&& 31)] do
          let dest := S.sorted 0 + n-k
          s[dest] := s[dest-1]
        s[S.sorted 0 + slot] := idx
        n := n+1
    s[S.h] := h
    s[S.count] := n
    s[S.cursor] := pos+8
    return s

-- buf contains 16 or 32 canonical evaluations. At depth j the two
-- half-width slices are disjoint and their union lies in the leaf.
def foldLeaf (input : Array Nat) (round index : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let x ← basePoint round index
    let mut inv ← inverse x
    let mut step := choose round 0x47bb87452abe5f83e13104d31c8efc37dd48078a2249283b
      0x4f31fd8a2201db9dacb4c08f36611cad901eca713f3eb918
    s[S.ok] := s[S.ok] &&& weq (mul x inv) 1
    let mut point := x
    for j in [0:(choose round 5 4)] do
      let r := s[S.coins 0 + 4*round+j]
      let a := mul half (p+1-r)
      let mut b := mul (mul r half) inv
      let width := (choose round 16 8) >>> j
      for i in [0:(width &&& 31)] do
        let u := s[S.leaf i]
        let v := s[S.leaf i + width]
        s[S.leaf i] := add (mul a (u+v)) (mul b (p+u-v))
        b := mul b step
      inv := mul inv inv
      step := mul step step
      point := mul point point
    -- First round answers contribute once for each draw, even on repeats.
    if round == 0 then
      for j in [0:18] do
        if s[S.draw j] == index then
          s[S.xs (1+j)] := point
          s[S.ys (1+j)] := s[S.leaf 0]
    else
      let v ← horner s[S.lastCoeff] point
      s[S.ok] := s[S.ok] &&& weq v s[S.leaf 0]
    return s

-- Read exactly one row for each distinct index. The two branches hash
-- 16 and 32 low 24-byte words respectively, before folding in place.
def leaves (input : Array Nat) (round : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let width := choose round 32 16
    let mut pos := s[S.cursor]
    let n := s[S.count] &&& 31
    for j in [0:n] do
      let index := s[S.sorted j]
      let mut ok := s[S.ok]
      for i in [0:width] do
        let v := field pos
        ok := ok &&& wlt v p
        s[S.leaf i] := v
        pos := pos+24
      s[S.ok] := ok
      let mut digest := 0
      if round == 0 then
        digest ← Pure.keccakPrefixRange [(0x0400000003000000010000000008,18,14),(index,24,8),(384,28,4)]
          s (S.leaf 0) 16 8 24
      else
        digest ← Pure.keccakPrefixRange [(0x0400000003000000010100000008,18,14),(index,24,8),(768,28,4)]
          s (S.leaf 0) 32 8 24
      s[S.nodes j] := digest
      s[S.idx j] := index
      s ← foldLeaf s round index
    s[S.cursor] := pos
    return s

-- At every level read one or two children per parent and compact in
-- place. written <= read <= n <= 18. The second read requires read < n.
def ascend (input : Array Nat) (round : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let mut n := s[S.count]
    let mut pos := s[S.cursor]
    let height := choose round 23 25
    for i in [0:height] do
      let mut read := 0
      let mut written := 0
      let header := (0x050000000400000001 <<< 104) ||| (round <<< 96) ||| (4 <<< 64) |||
        ((height-1-i) <<< 32) ||| 32
      for _ in [0:(n &&& 31)] do
        if read < n then
          let index := s[S.idx 0 + read]
          let node := s[S.nodes 0 + read]
          read := read+1
          let mut sibling := loadWord pos
          let mut paired := 0
          if read < n then
            if s[S.idx 0 + read] == (index ^^^ 1) then
              sibling := s[S.nodes 0 + read]
              paired := 1
          read := read+paired
          pos := pos+32*(1-paired)
          let swap := (node ^^^ sibling)*(index &&& 1)
          let digest ← Pure.keccakPacked [(header,10,22),(node ^^^ swap,0,32),(32,28,4),(sibling ^^^ swap,0,32)]
          s[S.idx 0 + written] := index >>> 1
          s[S.nodes 0 + written] := digest
          written := written+1
      n := written
    s[S.ok] := s[S.ok] &&& weq n 1
    s[S.cursor] := pos
    return s

def queries (input : Array Nat) (round : Nat) : Pure (Array Nat) := tarn_do
  let sorted ← sampleQueries input round
  let opened ← leaves sorted round
  return ← ascend opened round

end StageB
