import Protocol
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB.Final

-- Every contract has its own copies of the small frames.
@[internal] def mul (a b : Nat) := times a b

-- The final polynomial is evaluated at base points, eight coefficients per
-- reduction. A coefficient (c0,c1,c2) takes two words, c0 | l << 134 and
-- c2 | h << 134 with c1 = l + 2^52 h, so one product by a power of x serves
-- up to two limbs: eight products of 128 bits stay below 2^134 and the
-- upper lanes below 2^122. Coefficient i is in words 2 i. Words
-- 512..519 of the pack region hold x .. x^8.
-- The group of eight coefficients that ends i words before the last, added to the reduced value
-- (a,b,c) times x^8. One product per statement keeps the stack shallow.
def group (t : Array Nat) (i a b c : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut u := t[E.pack (510-i)]*t[E.pack 518]
    u := u + t[E.pack (510-i-2)]*t[E.pack 517]
    u := u + t[E.pack (510-i-4)]*t[E.pack 516]
    u := u + t[E.pack (510-i-6)]*t[E.pack 515]
    u := u + t[E.pack (510-i-8)]*t[E.pack 514]
    u := u + t[E.pack (510-i-10)]*t[E.pack 513]
    u := u + t[E.pack (510-i-12)]*t[E.pack 512]
    u := u + t[E.pack (510-i-14)]
    let mut v := t[E.pack (510-i+1)]*t[E.pack 518]
    v := v + t[E.pack (510-i-2+1)]*t[E.pack 517]
    v := v + t[E.pack (510-i-4+1)]*t[E.pack 516]
    v := v + t[E.pack (510-i-6+1)]*t[E.pack 515]
    v := v + t[E.pack (510-i-8+1)]*t[E.pack 514]
    v := v + t[E.pack (510-i-10+1)]*t[E.pack 513]
    v := v + t[E.pack (510-i-12+1)]*t[E.pack 512]
    v := v + t[E.pack (510-i-14+1)]
    let x8 := t[E.pack 519]
    return ((a*x8 + (u &&& low134)) % p, (b*x8 + (u >>> 134) + ((v >>> 134) <<< 52)) % p,
      (c*x8 + (v &&& low134)) % p)

def block (t : Array Nat) (i a b c : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  let (a0,b0,c0) ← group t i a b c
  let (a1,b1,c1) ← group t (i+16) a0 b0 c0
  let (a2,b2,c2) ← group t (i+32) a1 b1 c1
  return ← group t (i+48) a2 b2 c2
@[internal] def block0 (t : Array Nat) : Pure (Nat × Nat × Nat) := block t 0 0 0 0
@[internal] def block1 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 64 a b c
@[internal] def block2 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 128 a b c
@[internal] def block3 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 192 a b c
@[internal] def block4 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 256 a b c
@[internal] def block5 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 320 a b c
@[internal] def block6 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 384 a b c
@[internal] def block7 (t : Array Nat) (a b c : Nat) : Pure (Nat × Nat × Nat) := block t 448 a b c

-- The coefficients in packed form, and the points: the round-zero points act
-- on the final polynomial through their sixteenth powers.
@[internal] def fields (input t : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for i in [0:64] do
      let k := 4*i
      let at0 := 8*i
      let v0 := t[P.poly 0 + (k &&& 252)]
      let l0 := (v0 >>> 80) &&& lane
      s[E.pack 0 + (at0 &&& 504)] := lane0 (v0 >>> 160) l0
      s[E.pack 1 + (at0 &&& 504)] := lane2 (v0 &&& lane) l0
      let v1 := t[P.poly 1 + (k &&& 252)]
      let l1 := (v1 >>> 80) &&& lane
      s[E.pack 2 + (at0 &&& 504)] := lane0 (v1 >>> 160) l1
      s[E.pack 3 + (at0 &&& 504)] := lane2 (v1 &&& lane) l1
      let v2 := t[P.poly 2 + (k &&& 252)]
      let l2 := (v2 >>> 80) &&& lane
      s[E.pack 4 + (at0 &&& 504)] := lane0 (v2 >>> 160) l2
      s[E.pack 5 + (at0 &&& 504)] := lane2 (v2 &&& lane) l2
      let v3 := t[P.poly 3 + (k &&& 252)]
      let l3 := (v3 >>> 80) &&& lane
      s[E.pack 6 + (at0 &&& 504)] := lane0 (v3 >>> 160) l3
      s[E.pack 7 + (at0 &&& 504)] := lane2 (v3 &&& lane) l3
    for j in [0:18] do
      let x := t[P.xs j]
      let x2 := mulmod x x p
      let x4 := mulmod x2 x2 p
      let x8 := mulmod x4 x4 p
      s[E.ats j] := mulmod x8 x8 p
    for j in [18:32] do
      s[E.ats j] := t[P.xs j]
    return s

-- Values of the packed polynomial at the 32 points of ats. The body has no
-- branch or inner loop: either would copy the array.
@[internal] def evaluate (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut t := input
    for j in [0:32] do
      let x := t[E.ats j]
      let x2 := mulmod x x p
      let x3 := mulmod x2 x p
      let x4 := mulmod x2 x2 p
      t[E.pack 512] := x
      t[E.pack 513] := x2
      t[E.pack 514] := x3
      t[E.pack 515] := x4
      t[E.pack 516] := mulmod x4 x p
      t[E.pack 517] := mulmod x4 x2 p
      t[E.pack 518] := mulmod x4 x3 p
      t[E.pack 519] := mulmod x4 x4 p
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

-- The polynomial at x^16 for a register x, by Horner steps in x^16.
@[internal] def oodValue (s : Array Nat) (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let x2 := mul x x
    let x4 := mul x2 x2
    let x8 := mul x4 x4
    let z := mul x8 x8
    let za := fixA z
    let zb := fixB z
    let zc := fixC z
    let zd := fixD z
    let ze := fixE z
    let zf := fixF z
    let mut a0 := 0
    let mut a1 := 0
    let mut a2 := 0
    for i in [0:256] do
      let at0 := E.pack 0 + ((510 - 2*i) &&& 511)
      let u := a0*za + a1*zc + a2*ze + s[at0]
      let v := a0*zb + a1*zd + a2*zf + s[at0+1]
      a0 := limb0 u % p
      a1 := limb1 u v % p
      a2 := limb2 v % p
    return join a0 a1 a2

-- The unit claim uses all nine coins. Only coins 5..8 act on shifts.
@[internal] def residual (s t : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut total := t[P.poly 0]
    for j in [0:9] do
      total := mul total (sub one t[P.coins j])
    let gamma := t[P.gamma]
    let v ← oodValue s t[P.ood]
    -- The OOD point is a genuine extension element.
    let mut z := t[P.ood]
    let mut power := gamma
    for k in [5:9] do
      power := mul power (one + mul t[P.coins k] (sub z one))
      z := mul z z
    total := total + mul power v
    power := gamma
    for j in [0:18] do
      power := mul power gamma
      let mut y := t[P.xs j]
      let mut factor := power
      for k in [5:9] do
        factor := times factor (one + times1 t[P.coins k] (y+p-1))
        y := mulmod y y p
      total := total + mul factor s[E.vals j]
    return total

-- Runs on a private E, with the residual in pack 0 at the end.
@[internal] def final (input t : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← fields s t
    for _ in [0:1] do
      s ← evaluate s 0
    let rest ← residual s t
    s[E.pack 0] := rest
    return s

end StageB.Final
