import Tarn.Prelude
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero wmod)
set_option maxRecDepth 32000

namespace StageB

-- The facade supplies mode, key, output and proof. All cursor movement is
-- forward. CALLDATALOAD zero extension cannot validate a truncated packet
-- because the final cursor must equal the payload length.
abbrev proofAt : Nat := 164
abbrev p : Nat := 0xffffffff00000001
abbrev lane : Nat := 0xffffffffffffffff
abbrev half : Nat := 0x7fffffff80000001
-- Ef = Fp[u]/(u^3 - u - 1).
-- Registers are wide: c0 <<< 160 ||| c1 <<< 80 ||| c2. A canonical limb is
-- below 2^64, so sums of thousands of reduced values need no reduction and
-- are plain word additions. The wire packs the same limbs into 24 bytes.
abbrev one : Nat := 0x10000000000000000000000000000000000000000
abbrev low : Nat := 0xffffffffffffffffffff

-- The context of the statement: the pinned claims read words 1..7, the
-- capacity, the roots and the first 68 publics in this order. The publics
-- keep a mode-independent layout: gate, row 12, rho, z 12, eta, wire 2,
-- beta, coins 17, ood, gamma 2, values 8, ten pinned chain constants, v.
-- Absent private fields are zero. z0 holds the BEEP round-zero points and
-- b0 their row coins, five per point. The
-- tab slots and those from pre to leaf are scratch, which is not cleared between
-- the frames. airCheck and claimValues run in their own contracts on a
-- private array of this layout. The tab slots come first because Tarn proves
-- the hash of more than 64 words only from slot zero.
buffer! C [
  tab : 98, ok : 1, h : 1, claim : 1, mode : 1, alpha : 1, delta : 1, point : 11,
  words : 8, cap : 4, roots : 8, pub : 69, opens : 89,
  pre : 24, sel : 12, st : 17, leaf : 32, z0 : 4, b0 : 20
]

-- The BEEP query state. msg holds the absorbed final polynomial, as tab
-- does in C. beta holds the row coins of the current round, y its combined
-- answers as folded so far, and y0 the folded round-zero answers. The distinct indices of a round are in idx, with their
-- domain points and folded leaves in pts and val; place maps each draw to
-- its distinct index. xs keeps the round-zero points in draw order. eq is
-- the row table of a round and wt its lane words for round zero.
buffer! S [
  msg : 98,
  ok : 1, h : 1, claim : 1, cursor : 1, gamma : 1, root1 : 1, slot : 1,
  coins : 10, z1 : 4, beta : 20, y : 4, y0 : 4, draw : 16, sorted : 16, place : 16, count : 1, nodes : 16,
  idx : 16, pts : 16, val : 16, xs : 14, eq : 32, wt : 64
]

-- The end of the check. Final reads the points, the folded y1 and round-one
-- leaves and the final polynomial, sets ok when the polynomial agrees with
-- them, and leaves the round-zero terms in rest. Functional
-- reads the challenges and the polynomial and leaves value. The first 96
-- words agree with T.
buffer! P [
  value : 1, mode : 1, delta : 1, point : 11, pub : 69, coins : 10, slot : 1, pad : 2,
  ok : 1, rest : 1, gamma : 1, count : 1, y1v : 4, z0 : 4, z1 : 4, xs0 : 14, xs1 : 10,
  val1 : 10, poly : 128
]
-- The private arrays of the two.
buffer! E [ pack : 264, ats : 24, vals : 24, ok : 1, rest : 1 ]
buffer! T [
  value : 1, mode : 1, delta : 1, point : 11, pub : 69, coins : 10, slot : 1, pad : 2,
  poly : 128, dp : 65, eq : 64, ker : 48, row : 48, rate : 4, pack : 64, sum : 165
]

-- Canonical positions inside C.pub and T.pub.
abbrev pGate : Nat := 0
abbrev pRow : Nat := 1
abbrev pRho : Nat := 13
abbrev pZ : Nat := 14
abbrev pEta : Nat := 26
abbrev pWire : Nat := 27
abbrev pBeta : Nat := 29
abbrev pCoins : Nat := 30
abbrev pOod : Nat := 47
abbrev pGamma : Nat := 48
abbrev pValues : Nat := 50
abbrev pChain : Nat := 58
abbrev pV : Nat := 68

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

end StageB
