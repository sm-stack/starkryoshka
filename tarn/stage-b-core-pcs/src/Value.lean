import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt)
set_option maxRecDepth 32000

namespace B1.Value

@[internal] def sqr (x : Nat) := square x
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def mul (a b : Nat) := times a b
@[internal] def lanes (x d d2 : Nat) := combine x d d2

@[internal] def dot2 (a b c d : Nat) := sum2 a b c d

-- Core projection of the 64 current columns and the first 20 next columns.
-- In the latter term the shift carries into the next row until a zero bit
-- absorbs it. A carry out of bit 12 is discarded.
@[internal] def projection (c : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut eq := one
    let mut carry := one
    let mut shift := 0
    for i in [0:13] do
      let y := c[C.pub (pPoint+i)]
      let x := c[C.pub (pCoins+i)]
      let xy := mul x y
      let same := sub (one+2*xy) (x+y)
      shift := dot2 shift same carry (less x xy)
      carry := mul carry (less y xy)
      eq := mul eq same
    -- For the next row the allowed column indices are 0..15 and 16..19.
    let mut e := c[C.pub pEta]
    let mut lo := one
    let mut mid := one
    let mut zeros := one
    for j in [0:4] do
      let x := c[C.pub (pCoins+13+j)]
      let f := less one x + mul x e
      if j < 2 then
        lo := mul lo f
      else
        mid := mul mid f
        zeros := mul zeros (less one x)
      e := sqr e
    let x := c[C.pub (pCoins+17)]
    let y := c[C.pub (pCoins+18)]
    let x1 := mul x e
    let e32 := sqr e
    let all := mul mid (mul (less one x + x1) (less one y + mul y e32))
    let next := mul (less one y) (dot2 (less one x) mid x1 zeros)
    return mul lo (dot2 eq all (mul shift (sqr e32)) next)

-- delta^n, n below 1024. Only used for gaps between nonzero claims.
@[internal] def power (d n : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut x := d
    let mut v := one
    for i in [0:10] do
      if (n >>> i) &&& 1 == 1 then
        v := mul v x
      x := sqr x
    return v

-- The CORE_SHRINK description and program digests, big-endian field words.
table! key : Array Nat := #[
  0x6c5d0b08e4ee3fd7, 0xa3f12e970d8848ce, 0xb111c053af7187ea, 0x8ac6ff70ddb80a74,
  0xe9c5b0b735764689, 0xdae23d8cb1e60a62, 0x05c88665577221fc, 0xee1406c8b8ce1361]

-- Contiguous published triples. Each contributes x₀ + d x₁ + d² x₂.
@[internal] def triples (c : Array Nat) (acc last count : Nat) : Pure Nat := tarn_do
  unchecked do
    let d := c[C.delta]
    let d2 := sqr d
    let d3 := mul d d2
    let mut v := acc
    for i in [0:(count &&& 127)] do
      v := mul v d3 + lanes c[C.pub ((last-i) &&& 127)] d d2
    return v

-- Construct the public value of the claims in descending order.
@[internal] def claims (c : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let d := c[C.delta]
    let d2 := sqr d
    let d3 := mul d d2
    let d4 := sqr d2
    let d6 := sqr d3
    let d9 := mul d6 d3
    -- Exponents 1251,1250: two weighted sums, then 56 zero padding lanes.
    let mut v := mul c[C.sums 1] d + c[C.sums 0]
    v := mul v (← power d 56)
    for j in [0:24] do
      v := mul v d + ofBase c[C.indices (23-j)]
    v := mul v d + c[C.rair]
    v := mul v (← power d 633) + lanes c[C.rsum] d d2
    v := mul v (← power d 37) + c[C.pub pV]
    for j in [0:4] do
      v := mul v d + c[C.closing (3-j)]
    v := mul v d2
    v := mul v d + 11*one
    v := mul v d + 10*one
    v := mul v d4 + ofBase 0x4c45414600000001
    v := mul v d4 + ofBase 0x52564d5f46530002
    v ← triples c v pEta 98
    for i in [0:4] do
      let j := (0x2378 >>> (4*i)) &&& 15
      v := mul v d3 + lanes c[C.pub j] d d2
    v ← triples c v 6 3
    v ← triples c v 1 2
    v := mul v d6 + ofBase 0x4231
    v := mul v d2
    for j in [0:4] do
      v := mul v d + c[C.seed (3-j)]
    v := mul v d9
    for i in [0:9] do
      v := mul v d3 + c[C.words (8-i)]
    for i in [0:8] do
      v := mul v d3 + ofBase key[7-i]!
    return v

-- The openings, highest first, appended to a Horner sum in d.
@[internal] def openingSum (c : Array Nat) (d start : Nat) : Pure Nat := tarn_do
  unchecked do
    let da := fixA d
    let db := fixB d
    let dc := fixC d
    let dd := fixD d
    let de := fixE d
    let df := fixF d
    let mut a0 := start >>> 160
    let mut a1 := (start >>> 80) &&& low
    let mut a2 := start &&& low
    for i in [0:90] do
      let r := c[C.opens 89 - i]
      let u := a0*da + a1*dc + a2*de
      let v := a0*db + a1*dd + a2*df
      a0 := (limb0 u + (r >>> 160)) % p
      a1 := (limb1 u v + ((r >>> 80) &&& low)) % p
      a2 := (limb2 v + (r &&& low)) % p
    return join a0 a1 a2

@[internal] def run (input : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut c := input
    for i in [0:4] do
      c[C.seed i] := ofBase (((c[C.rawSeed] >>> (192-64*i)) &&& lane) % p)
    let projectionValue ← projection c
    let expected := mul c[C.pub pV] (projectionValue+c[C.suffix])
    c[C.good] := c[C.good] &&& weq (thin expected) (thin c[C.lastClaim])
    let claimed ← claims c
    let total ← openingSum c c[C.delta] (scale claimed 1)
    c[C.value] := total
    return c

end B1.Value
