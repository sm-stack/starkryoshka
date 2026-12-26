import Beep
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

/-
The end of the BEEP opening (`beep::verify_rows` after the round-one
queries): the final polynomial against the folded answers y1 and the
round-one leaves, and the round-zero terms of the last equation. Adapted from
the frozen core's `Final.lean` (14 round-zero draws, coins 5..9) for 13
draws and the round-one coins 6..10. It reads the polynomial from the proof
copy in `Beep.B.data` and runs in a satellite on a private array.
-/
namespace StageBRvm.Fin

-- pack holds the coefficients as lane words and, in words 256..263, the
-- powers x .. x^8 of the current base point; ats the base points (the
-- round-one points, then the 32nd powers of the round-zero points), vals
-- the polynomial there.
buffer! E [ pack : 264, ats : 23, vals : 23, ok : 1, rest : 1 ]

-- Every contract has its own copies of the small frames.
@[internal] def mul (a b : Nat) := times a b

-- The final polynomial is evaluated at base points, eight coefficients per
-- reduction. A coefficient (c0,c1,c2) takes two words, c0 | l << 134 and
-- c2 | h << 134 with c1 = l + 2^52 h, so one product by a power of x serves
-- up to two limbs: eight products of 128 bits stay below 2^134 and the
-- upper lanes below 2^122. Coefficient i is in words 2 i. The group of
-- eight coefficients that ends i words before the last, added to the
-- reduced value (a,b,c) times x^8. One product per statement keeps the
-- stack shallow.
def group (t : Array Nat) (i a b c : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut u := t[E.pack (254-i)]*t[E.pack 262]
    u := u + t[E.pack (254-i-2)]*t[E.pack 261]
    u := u + t[E.pack (254-i-4)]*t[E.pack 260]
    u := u + t[E.pack (254-i-6)]*t[E.pack 259]
    u := u + t[E.pack (254-i-8)]*t[E.pack 258]
    u := u + t[E.pack (254-i-10)]*t[E.pack 257]
    u := u + t[E.pack (254-i-12)]*t[E.pack 256]
    u := u + t[E.pack (254-i-14)]
    let mut v := t[E.pack (254-i+1)]*t[E.pack 262]
    v := v + t[E.pack (254-i-2+1)]*t[E.pack 261]
    v := v + t[E.pack (254-i-4+1)]*t[E.pack 260]
    v := v + t[E.pack (254-i-6+1)]*t[E.pack 259]
    v := v + t[E.pack (254-i-8+1)]*t[E.pack 258]
    v := v + t[E.pack (254-i-10+1)]*t[E.pack 257]
    v := v + t[E.pack (254-i-12+1)]*t[E.pack 256]
    v := v + t[E.pack (254-i-14+1)]
    let x8 := t[E.pack 263]
    return ((a*x8 + (u &&& low134)) % p, (b*x8 + (u >>> 134) + ((v >>> 134) <<< 52)) % p,
      (c*x8 + (v &&& low134)) % p)

-- Two groups to a frame: Tarn tests every index of a body of more than 256
-- nodes, which costs more than the calls.
def block (t : Array Nat) (i a b c : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  let (a0,b0,c0) ← group t i a b c
  return ← group t (i+16) a0 b0 c0
@[internal] def block0 (t : Array Nat) : Pure (Nat × Nat × Nat) := block t 0 0 0 0
@[internal] def block1 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 32 a b c
@[internal] def block2 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 64 a b c
@[internal] def block3 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 96 a b c
@[internal] def block4 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 128 a b c
@[internal] def block5 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 160 a b c
@[internal] def block6 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 192 a b c
@[internal] def block7 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 224 a b c

-- The coefficients in packed form, with their canonicity carries in ok,
-- and the base points. The round-one points are the leaves' own, the
-- round-zero points act on the final polynomial through their 32nd powers.
@[internal] def fields (input b : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let fin := b[Beep.B.fin]
    let mut acc := 0
    for i in [0:32] do
      let k := 4*i
      let at0 := 8*i
      let v0 := wide (Beep.rd b (fin+24*k))
      let l0 := (v0 >>> 80) &&& lane
      s[E.pack 0 + (at0 &&& 255)] := lane0 (v0 >>> 160) l0
      s[E.pack 1 + (at0 &&& 255)] := lane2 (v0 &&& lane) l0
      let v1 := wide (Beep.rd b (fin+24*k+24))
      let l1 := (v1 >>> 80) &&& lane
      s[E.pack 2 + (at0 &&& 255)] := lane0 (v1 >>> 160) l1
      s[E.pack 3 + (at0 &&& 255)] := lane2 (v1 &&& lane) l1
      let v2 := wide (Beep.rd b (fin+24*k+48))
      let l2 := (v2 >>> 80) &&& lane
      s[E.pack 4 + (at0 &&& 255)] := lane0 (v2 >>> 160) l2
      s[E.pack 5 + (at0 &&& 255)] := lane2 (v2 &&& lane) l2
      let v3 := wide (Beep.rd b (fin+24*k+72))
      let l3 := (v3 >>> 80) &&& lane
      s[E.pack 6 + (at0 &&& 255)] := lane0 (v3 >>> 160) l3
      s[E.pack 7 + (at0 &&& 255)] := lane2 (v3 &&& lane) l3
      acc := acc ||| carry v0 ||| carry v1 ||| carry v2 ||| carry v3
    for j in [0:10] do
      s[E.ats j] := b[Beep.B.pts j]
    for j in [0:13] do
      let x := b[Beep.B.xs j]
      let x2 := mulmod x x p
      let x4 := mulmod x2 x2 p
      let x8 := mulmod x4 x4 p
      let x16 := mulmod x8 x8 p
      s[E.ats (10+j)] := mulmod x16 x16 p
    s[E.ok] := clean acc
    return s

-- Values of the packed polynomial at the 23 points of ats. The body has no
-- branch or inner loop: either would copy the array.
@[internal] def evaluate (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut t := input
    for j in [0:23] do
      let x := t[E.ats j]
      let x2 := mulmod x x p
      let x3 := mulmod x2 x p
      let x4 := mulmod x2 x2 p
      t[E.pack 256] := x
      t[E.pack 257] := x2
      t[E.pack 258] := x3
      t[E.pack 259] := x4
      t[E.pack 260] := mulmod x4 x p
      t[E.pack 261] := mulmod x4 x2 p
      t[E.pack 262] := mulmod x4 x3 p
      t[E.pack 263] := mulmod x4 x4 p
      let (a0,b0,c0) ← block0 t
      let (a1,b1,c1) ← block1 t a0 b0 c0
      let (a2,b2,c2) ← block2 t a1 b1 c1
      let (a3,b3,c3) ← block3 t a2 b2 c2
      let (a4,b4,c4) ← block4 t a3 b3 c3
      let (a5,b5,c5) ← block5 t a4 b4 c4
      let (a6,b6,c6) ← block6 t a5 b5 c5
      let (a7,b7,c7) ← block7 t a6 b6 c6
      t[E.vals j] := (a7 <<< 160) ||| (b7 <<< 80) ||| c7
    return t

-- The polynomial at a register z, by Horner steps.
@[internal] def at3 (s : Array Nat) (z : Nat) : Pure Nat := tarn_do
  unchecked do
    let za := fixA z
    let zb := fixB z
    let zc := fixC z
    let zd := fixD z
    let ze := fixE z
    let zf := fixF z
    let mut a0 := 0
    let mut a1 := 0
    let mut a2 := 0
    for i in [0:128] do
      let at0 := E.pack 0 + ((254 - 2*i) &&& 255)
      let u := a0*za + a1*zc + a2*ze + s[at0]
      let v := a0*zb + a1*zd + a2*zf + s[at0+1]
      a0 := limb0 u % p
      a1 := limb1 u v % p
      a2 := limb2 v % p
    return join a0 a1 a2

-- prod_c (1 - r_c + r_c z^(2^c)) over the round-one coins, for a register z.
@[internal] def eqPowers (b : Array Nat) (z : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := one
    let mut y := z
    for c in [0:5] do
      acc := mul acc (one + mul b[Beep.B.coins (6+c)] (sub y one))
      y := mul y y
    return acc

-- The same for a base point x.
@[internal] def eqPowers1 (b : Array Nat) (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := one
    let mut y := x
    for c in [0:5] do
      acc := times acc (one + times1 b[Beep.B.coins (6+c)] (y+p-1))
      y := mulmod y y p
    return acc

-- The checks of the final polynomial against the folded y1 and the
-- round-one leaves, and the round-zero terms sum_s gamma^(1+s) eq(rho1, z_s)
-- f(z_s^32) over the points z0, then the round-zero draws.
@[internal] def checks (s b : Array Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let mut good := 1
    for k in [0:4] do
      let f ← at3 s b[Beep.B.z1 k]
      good := good &&& weq f (times1 b[Beep.B.y1 k] 1)
    let n := b[Beep.B.count]
    for j in [0:10] do
      good := good &&& (weq s[E.vals j] (times1 b[Beep.B.val j] 1) ||| (1 - wlt j n))
    let gamma := b[Beep.B.gamma]
    let mut power := gamma
    let mut rest := 0
    for k in [0:4] do
      let z := b[Beep.B.z0 k]
      let z2 := mul z z
      let z4 := mul z2 z2
      let z8 := mul z4 z4
      let z16 := mul z8 z8
      let f ← at3 s (mul z16 z16)
      let e ← eqPowers b z
      rest := rest + mul (mul power e) f
      power := mul power gamma
    for k in [0:13] do
      let e ← eqPowers1 b b[Beep.B.xs k]
      rest := rest + mul (mul power e) s[E.vals (10+k)]
      power := mul power gamma
    return (good,rest)

@[internal] def final (input b : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← fields s b
    for _ in [0:1] do
      s ← evaluate s 0
    let (good,rest) ← checks s b
    s[E.ok] := s[E.ok] &&& good
    s[E.rest] := rest
    return s

-- The satellite entry: the flag in fok and the terms in rest.
@[internal] def finalStage (b : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let r ← final E.zeros b cd
  let mut b := b
  b[Beep.B.fok] := r[E.ok]!
  b[Beep.B.rest] := r[E.rest]!
  return b

end StageBRvm.Fin
