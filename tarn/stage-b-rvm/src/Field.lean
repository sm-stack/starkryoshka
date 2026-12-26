import Tarn.Prelude
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero wmod)
set_option maxRecDepth 32000

/-
Goldilocks and its cubic extension `Ef = Fp[u]/(u^3 - u - 1)` as EVM words,
and the Keccak transcript draws.

Copied from the frozen Stage B core (`tarn/stage-b/src/Protocol.lean`,
which this package does not import, so that the frozen sources stay
byte-identical), without its buffer layouts.

A register is `c0 <<< 160 ||| c1 <<< 80 ||| c2` for the element
`c0 + c1 u + c2 u^2`. Limbs stay below 2^80, so sums of up to 2^16 reduced
values need no reduction. The wire packs canonical limbs into 24 bytes,
`c0` first.
-/
namespace StageBRvm

abbrev p : Nat := 0xffffffff00000001
abbrev lane : Nat := 0xffffffffffffffff
abbrev half : Nat := 0x7fffffff80000001
abbrev one : Nat := 0x10000000000000000000000000000000000000000
abbrev low : Nat := 0xffffffffffffffffffff

-- WordOps denotes EVM lanes. Limbs of registers stay below 2^80, so each
-- limb product is below 2^160 and every sum below fits in a word.
def pack (x y z : Nat) := ((((x % p) <<< 80) ||| (y % p)) <<< 80) ||| (z % p)
-- Schoolbook product: fold u^3 = u + 1 and u^4 = u^2 + u before the three
-- reductions. The order of the sums keeps the stack shallow.
def times (a b : Nat) :=
  let a0 := a >>> 160
  let a1 := (a >>> 80) &&& low
  let a2 := a &&& low
  let b0 := b >>> 160
  let b1 := (b >>> 80) &&& low
  let b2 := b &&& low
  let t4 := a2*b2
  let t3 := a1*b2 + a2*b1
  pack (t3 + a0*b0) (t3 + t4 + a1*b0 + a0*b1) (t4 + a2*b0 + a1*b1 + a0*b2)
@[internal] def mul (a b : Nat) := times a b
-- a b + c d with one reduction.
def sum2 (a b c d : Nat) :=
  let a0 := a >>> 160
  let a1 := (a >>> 80) &&& low
  let a2 := a &&& low
  let b0 := b >>> 160
  let b1 := (b >>> 80) &&& low
  let b2 := b &&& low
  let t4 := a2*b2
  let t3 := a1*b2 + a2*b1
  let x := t3 + a0*b0
  let y := t3 + t4 + a1*b0 + a0*b1
  let z := t4 + a2*b0 + a1*b1 + a0*b2
  let c0 := c >>> 160
  let c1 := (c >>> 80) &&& low
  let c2 := c &&& low
  let d0 := d >>> 160
  let d1 := (d >>> 80) &&& low
  let d2 := d &&& low
  let u4 := c2*d2
  let u3 := c1*d2 + c2*d1
  pack (x + u3 + c0*d0) (y + u3 + u4 + c1*d0 + c0*d1) (z + u4 + c2*d0 + c1*d1 + c0*d2)
def square (a : Nat) :=
  let a0 := a >>> 160
  let a1 := (a >>> 80) &&& low
  let a2 := a &&& low
  let d := 2*a1
  let t4 := a2*a2
  let t3 := d*a2
  pack (t3 + a0*a0) (t3 + t4 + a0*d) (t4 + 2*a0*a2 + a1*a1)
-- a - b for limbs of b at most 2^8 p: adds 2^8 p to every limb.
def sub (a b : Nat) := a + 0xffffffff000000010000ffffffff000000010000ffffffff0000000100 - b
-- a - b for limbs of b at most 2^14 p, so b may be a result of sub.
def wsub (a b : Nat) := a + 0x3fffffffc000000040003fffffffc000000040003fffffffc00000004000 - b
-- a - b for canonical b: adds p to every limb.
def less (a b : Nat) := a + 0xffffffff000000010000ffffffff000000010000ffffffff00000001 - b
-- Multiply by a base element.
def times1 (a x : Nat) := pack ((a >>> 160)*x) (((a >>> 80) &&& low)*x) ((a &&& low)*x)
@[internal] def scale (a x : Nat) := times1 a x
-- u a, without a reduction.
def mulU (a : Nat) := (a >>> 80) + (a &&& low)*0x10000000000000000000100000000000000000000
-- a + b u + c u^2.
def triple (a b c : Nat) := a + mulU (b + mulU c)
-- x_0 + x_1 d + x_2 d2 for the limbs of x.
def combine (x d d2 : Nat) :=
  let x0 := x >>> 160
  let x1 := (x >>> 80) &&& low
  let x2 := x &&& low
  pack (x0 + x1*(d >>> 160) + x2*(d2 >>> 160)) (x1*((d >>> 80) &&& low) + x2*((d2 >>> 80) &&& low))
    (x1*(d &&& low) + x2*(d2 &&& low))
-- Canonical wire form in the low 24 bytes.
@[internal] def thin (a : Nat) := (((a >>> 160) % p) <<< 128) ||| ((((a >>> 80) &&& low) % p) <<< 64) ||| ((a &&& low) % p)
-- The register of the first 24 bytes of a word.
def wide (x : Nat) := ((x >>> 192) <<< 160) ||| (((x >>> 128) &&& lane) <<< 80) ||| ((x >>> 64) &&& lane)
-- One when the first 24 bytes of a word are three canonical limbs.
@[internal] def canon (x : Nat) := wlt (x >>> 192) p &&& wlt ((x >>> 128) &&& lane) p &&& wlt ((x >>> 64) &&& lane) p
-- Canonicity of many registers at once: adding 2^64 - p to a limb below
-- 2^64 sets bit 64 exactly when the limb is at least p. The carries of all
-- registers are or-ed and tested in the end.
def carry (x : Nat) := x + 0xffffffff000000000000ffffffff000000000000ffffffff
def clean (acc : Nat) := wiszero (acc &&& 0x100000000000000000001000000000000000000010000000000000000)
-- Products by one fixed register x. The words of x, u x and u^2 x hold their
-- limbs in lanes: limb 0 and the low 52 bits of limb 1 in the first, limb 2
-- and the rest of limb 1 in the second, from bit 134 up. So a product takes
-- six multiplications and three reductions, and limbs can be added to it.
-- The other factor may have limbs up to 10 p.
abbrev low134 : Nat := 0x3fffffffffffffffffffffffffffffffff
def lane0 (x0 x1 : Nat) := x0 ||| ((x1 &&& 0xfffffffffffff) <<< 134)
def lane2 (x2 x1 : Nat) := x2 ||| ((x1 >>> 52) <<< 134)
def fixA (x : Nat) := lane0 (x >>> 160) ((x >>> 80) &&& low)
def fixB (x : Nat) := lane2 (x &&& low) ((x >>> 80) &&& low)
def fixC (x : Nat) := lane0 (x &&& low) (((x >>> 160) + (x &&& low)) % p)
def fixD (x : Nat) := lane2 ((x >>> 80) &&& low) (((x >>> 160) + (x &&& low)) % p)
def fixE (x : Nat) := lane0 ((x >>> 80) &&& low) ((((x >>> 80) &&& low) + (x &&& low)) % p)
def fixF (x : Nat) := lane2 (((x >>> 160) + (x &&& low)) % p) ((((x >>> 80) &&& low) + (x &&& low)) % p)
-- The three limbs of a pair of lane words.
def limb0 (u : Nat) := u &&& low134
def limb1 (u v : Nat) := (u >>> 134) + ((v >>> 134) <<< 52)
def limb2 (v : Nat) := v &&& low134
def join (a b c : Nat) := (a <<< 160) ||| (b <<< 80) ||| c
def ofBase (x : Nat) := x <<< 160

-- Draw frame, with label encoded as its big-endian length and ASCII, so
-- its value fixes its byte count. The final three parts are u32 round, index
-- and retry.
@[internal] def drawHash (state label round index retry : Nat) : Pure Nat := tarn_do
  let tail := (4 <<< 160) ||| (round <<< 128) ||| (4 <<< 96) ||| (index <<< 64) ||| (4 <<< 32) ||| retry
  let mut digest := 0
  if label < 0x100000000 then
    digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,25,7),(tail,8,24)]
  else
    if label < 0x10000000000 then
      digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,24,8),(tail,8,24)]
    else
      if label < 0x1000000000000 then
        digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,23,9),(tail,8,24)]
      else
        if label < 0x10000000000000000 then
          digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,21,11),(tail,8,24)]
        else
          if label < 0x100000000000000000000 then
            digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,19,13),(tail,8,24)]
          else
            digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,18,14),(tail,8,24)]
  return digest

def squareN (x n : Nat) : Pure Nat := tarn_do
  let mut y := x
  for _ in [0:n] do
    y := mul y y
  return y

-- Retry against the original state, advancing only on acceptance. Returns
-- the state and the coin, its first 24 bytes.
@[internal] def challenge (state label round : Nat) : Pure (Nat × Nat) := tarn_do
  let mut h := 0
  let mut found := 0
  for retry in [0:4294967296] do
    h ← drawHash state label round 0 retry
    found := canon h
    if found == 1 then break
  require! found == 1
  return (h,wide h)


-- The inverse in Fp by Fermat: a^(p - 2) mod p, so zero maps to zero. An
-- addition chain without a loop (63 squarings, 9 products), so that the
-- interpreters can select it as a value: e_k = x^(2^k - 1) for k = 2, 3, 6,
-- 12, 24, 30, 31, 32, then e31^(2^33) e32 = x^(2^64 - 2^32 - 1). Tarn's
-- reader copies the argument of a pure helper to every use, which doubles
-- the term per squaring, so the steps are frames.
def sq (x : Nat) := mulmod x x p
@[internal] def sq3 (x : Nat) : Nat := sq (sq (sq x))
@[internal] def sq6 (x : Nat) : Nat := sq (sq (sq (sq (sq (sq x)))))
@[internal] def sqMul (x a : Nat) : Nat := mulmod (sq x) a p
@[internal] def join6 (a : Nat) : Nat := mulmod (sq3 a) a p
@[internal] def join12 (a : Nat) : Nat := mulmod (sq6 a) a p
@[internal] def join24 (a : Nat) : Nat := mulmod (sq6 (sq6 a)) a p
@[internal] def join30 (e6 : Nat) : Nat := mulmod (sq6 (join24 (join12 e6))) e6 p
@[internal] def join64 (e31 a : Nat) : Nat :=
  mulmod (sq6 (sq6 (sq6 (sq6 (sq6 (sq3 e31)))))) (sqMul e31 a) p
@[internal] def finv (a : Nat) : Nat :=
  join64 (sqMul (join30 (join6 (sqMul (sqMul a a) a))) a) a

-- The inverse in Ef through the norm: with x' = x^p and x'' = x^(p^2) from
-- the Frobenius map (u^p, u^(2p), u^(p^2) and u^(2p^2) below), the norm
-- x x' x'' lies in Fp and x^-1 = x' x'' / (x x' x''). Zero maps to zero;
-- the callers reject it. The input limbs may be up to 2^15 p.
@[internal] def inv (x : Nat) : Nat :=
  let c0 := (x >>> 160) % p
  let c1 := ((x >>> 80) &&& low) % p
  let c2 := (x &&& low) % p
  let a := ofBase c0 + times1 0x93528dfff4c6373d00008b79bf80a6bdfc480000a3042afe90d6ad26 c1 +
    times1 0x5cfbd5006f2952dc0000c9a946ff7a631b9f00007486407e594203b8 c2
  let b := ofBase c0 + times1 0x6cad71ff0b39c8c400007486407e594203b800005cfbd5006f2952db c1 +
    times1 0xa3042afe90d6ad2700003656b8ff859ce46200008b79bf80a6bdfc48 c2
  let ab := times a b
  let n := times x ab
  times1 ab (finv (n >>> 160))

end StageBRvm
