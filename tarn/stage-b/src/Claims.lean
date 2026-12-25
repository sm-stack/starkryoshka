import Layout
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB.Claim

-- Every contract has its own copies of the small frames.
@[internal] def mul (a b : Nat) := times a b
@[internal] def scale (a x : Nat) := times1 a x

-- Width-12 Stage A round keys in permutation order, then the internal diagonal.
table! keys12 : Array Nat := #[
  0x13dcf33aba214f46, 0x30b3b654a1da6d83, 0x1fc634ada6159b56, 0x937459964dc03466, 0xedd2ef2ca7949924, 0xede9affde0e22f68,
  0x8515b9d6bac9282d, 0x6b5c07b4e9e900d8, 0x1ec66368838c8a08, 0x9042367d80d1fbab, 0x400283564a3c3799, 0x4a00be0466bca75e,
  0x7913beee58e3817f, 0xf545e88532237d90, 0x22f8cb8736042005, 0x6f04990e247a2623, 0xfe22e87ba37c38cd, 0xd20e32c85ffe2815,
  0x117227674048fe73, 0x4e9fb7ea98a6b145, 0xe0866c232b8af08b, 0x00bbc77916884964, 0x7031c0fb990d7116, 0x240a9e87cf35108f,
  0x2e6363a5a12244b3, 0x5e1c3787d1b5011c, 0x4132660e2a196e8b, 0x3a013b648d3d4327, 0xf79839f49888ea43, 0xfe85658ebafe1439,
  0xb6889825a14240bd, 0x578453605541382b, 0x4508cda8f6b63ce9, 0x9c3ef35848684c91, 0x0812bde23c87178c, 0xfe49638f7f722c14,
  0x8e3f688ce885cbf5, 0xb8e110acf746a87d, 0xb4b2e8973a6dabef, 0x9e714c5da3d462ec, 0x6438f9033d3d0c15, 0x24312f7cf1a27199,
  0x23f843bb47acbf71, 0x9183f11a34be9f01, 0x839062fbb9d45dbf, 0x24b56e7e6c2e43fa, 0xe1683da61c962a72, 0xa95c63971a19bfa7,
  0x4adf842aa75d4316, 0xf8fbb871aa4ab4eb, 0x68e85b6eb2dd6aeb, 0x07a0b06b2d270380, 0xd94e0228bd282de4, 0x8bdd91d3250c5278,
  0x209c68b88bba778f, 0xb5e18cdab77f3877, 0xb296a3e808da93fa, 0x8370ecbda11a327e, 0x3f9075283775dad8, 0xb78095bb23c6aa84,
  0x3f36b9fe72ad4e5f, 0x69bc96780b10b553, 0x3f1d341f2eb7b881, 0x4e939e9815838818, 0xda366b3ae2a31604, 0xbc89db1e7287d509,
  0x6102f411f9ef5659, 0x58725c5e7ac1f0ab, 0x0df5856c798883e7, 0xf7bb62a8da4c961b, 0xc68be7c94882a24d, 0xaf996d5d5cdaedd9,
  0x9717f025e7daf6a5, 0x6436679e6e7216f4, 0x8a223d99047af267, 0xbb512e35a133ba9a, 0xfbbf44097671aa03, 0xf04058ebf6811e61,
  0x5cca84703fac7ffb, 0x9b55c7945de6469f, 0x8e05bf09808e934f, 0x2ea900de876307d7, 0x7748fff2b38dfb89, 0x6b99a676dd3b5d81,
  0xac4bb7c627cf7c13, 0xadb6ebe5e9e2f5ba, 0x2d33378cafa24ae3, 0x1e5b73807543f8c2, 0x09208814bfebb10f, 0x782e64b6bb5b93dd,
  0xadd5a48eac90b50f, 0xadd4c54c736ea4b1, 0xd58dbb86ed817fd8, 0x6d5ed1a533f34ddd, 0x28686aa3e36b7cb9, 0x591abd3476689f36,
  0x047d766678f13875, 0xa2a11112625f5b49, 0x21fd10a3f8304958, 0xf9b40711443b0280, 0xd2697eb8b2bde88e, 0x3493790b51731b3f,
  0x11caf9dd73764023, 0x7acfb8f72878164e, 0x744ec4db23cefc26, 0x1e00e58f422c6340, 0x21dd28d906a62dda, 0xf32a46ab5f465b5f,
  0xbfce13201f3f7e6b, 0xf30d2e7adb5304e2, 0xecdf4ee4abad48e9, 0xf94e82182d395019, 0x4ee52e3744d887c5, 0xa1341c7cac0083b2,
  0x2302fb26c30c834a, 0xaea3c587273bf7d3, 0xf798e24961823ec7, 0x962deba3e9a2cd94, 0xfffffffeffffffff, 0x0000000000000001,
  0x0000000000000002, 0x7fffffff80000001, 0x0000000000000003, 0x0000000000000004, 0x7fffffff80000000, 0xfffffffefffffffe,
  0xfffffffefffffffd, 0xbfffffff40000001, 0x3fffffffc0000000, 0xdfffffff20000001]

@[internal] def key12 (i : Nat) : Pure Nat := fun _ => pure keys12[i % 130]!

@[internal] def pinAt (i : Nat) : Pure Nat := fun _ => pure pins[i % 174]!

@[internal] def sbox (x : Nat) : Nat :=
  times (square (times (square x) x)) x

-- Expected Stage A zerocheck terminal: eq(row, z) * sum_g gate^g (x^7 - y).
def zeroValue (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut e := 0
    for k in [0:4] do
      e := mul e s[C.pub pGate] + sub (sbox s[C.pub pValues + 6 - 2*k]) s[C.pub pValues + 7 - 2*k]
    for j in [0:12] do
      let x := s[C.pub pRow + j]
      let y := s[C.pub pZ + j]
      e := times e (sub (one + 2*times x y) (x+y))
    return e

-- prod_t (1 + c_t (x^(2^(t-5)) - 1)) over t in 5..n.
def oodTerm (s : Array Nat) (mode : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut x := s[C.pub pOod]
    let mut w := one
    for t in [0:((11 + mode) &&& 15)] do
      w := mul w (one + mul s[C.pub pCoins + 5 + t] (sub x one))
      x := mul x x
    return w

-- Scratch of the claims inside their private C: the factors, two eq tables
-- and the diffusion sums. It lies in the slots of the openings, which are
-- read from the caller's array, and runs on into those behind them. The
-- copy of the publics ends two slots into the openings.
abbrev cFac : Nat := C.opens 2
abbrev cLan : Nat := cFac+32
abbrev cRnd : Nat := cLan+16
abbrev cDif : Nat := cRnd+32

-- Factors of the Stage A slot bits j < 16: r_j, or r_j 7^(2^j) for the
-- private lift, at j and 1 - r_j at 16 + j.
@[internal] def factors (input : Array Nat) (mode lift : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut g := choose lift 7 1
    for j in [0:16] do
      let r := s[C.pub (pCoins + mode + j)]
      s[cFac+j] := times1 r g
      s[cFac+16+j] := sub one r
      g := mulmod g g p
    return s

-- eq table over slot bits lo..lo+bits, entry i at dst + i.
@[internal] def eqTable (input : Array Nat) (dst lo bits : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[dst] := one
    let mut size := 1
    for b in [0:(bits &&& 7)] do
      let hi := s[cFac+lo+b]
      let lw := s[cFac+16+lo+b]
      for i in [0:(size &&& 31)] do
        let v := s[dst+i]
        s[dst+i+size] := times v hi
        s[dst+i] := times v lw
      size := size <<< 1
    return s

-- sum_i beta^i eq(point_i, r) over the eight Stage A terminal claims.
def points (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut e := s[cFac+15]
    let mut beta := s[C.pub pBeta]
    for j in [0:15] do
      let left := s[cFac+16+j]
      let right := s[cFac+j]
      if (j < 9) || (j > 11) then
        let z := s[C.pub (pZ + (j - 3*wlt 11 j))]
        e := times e (left + times z (wsub right left))
      else
        e := times e (left + times right beta)
        beta := times beta beta
    return e

-- x prod_b (1 - r_b + r_b x^(2^b)) over slot bits 2..4.
@[internal] def maskLine (s : Array Nat) (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut xs := x
    let mut prod := x
    for b in [0:3] do
      prod := mul prod (s[cFac+18+b] + mul s[cFac+2+b] xs)
      xs := mul xs xs
    return prod

-- The private mask functional over slots 2^15 - 512 + 32 j + 4 t + k, left
-- in the first slot of the lane table, which it overwrites.
@[internal] def mask (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← eqTable s cLan 0 2
    for _ in [0:1] do
      s ← eqTable s cRnd 5 4
    let eta := s[C.pub pEta]
    let low := mul (mul s[cFac+18] s[cFac+19]) s[cFac+20]
    let mut sum := mul (mul s[cRnd+12] low) (4096*one + eta)
    let mut free := 2048*one
    for b in [0:3] do
      free := mul free (s[cFac+2+b] + s[cFac+18+b])
    for j in [0:12] do
      let prod ← maskLine s s[C.pub (pZ + j)]
      sum := sum + times s[cRnd+j] (free + times eta prod)
    let mut high := mul (triple s[cLan] s[cLan+1] s[cLan+2]) s[cFac+31]
    for j in [9:15] do
      high := mul high s[cFac+j]
    s[cLan] := mul sum high
    return s

-- b^i at i, then the column sums of the Stage A diffusions against b^i:
-- external at 32 + j and internal at 48 + j.
@[internal] def diffusions (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let b := s[C.pub (pWire+1)]
    let mut x := one
    let mut all := 0
    for l in [24:28] do
      s[cDif+l] := 0
    for l in [0:12] do
      s[cDif+l] := x
      all := all + x
      s[cDif+24+(l &&& 3)] := s[cDif+24+(l &&& 3)] + x
      x := mul x b
    for j in [0:12] do
      let jb := cDif + (j &&& 12)
      let k ← key12 (118+j)
      s[cDif+48+j] := all + scale s[cDif+j] k
      -- Column j of the block circulant: 2 on the diagonal, 3 above it.
      let e := all + s[jb] + s[jb+1] + s[jb+2] + s[jb+3]
      s[cDif+32+j] := e + s[cDif+j] + s[cDif+24+(j &&& 3)] + 2*(s[jb + ((j+3) &&& 3)] + s[cDif+24+((j+3) &&& 3)])
    return s

-- The diffusion sums from off against the lane table, over count lanes.
@[internal] def laneSum (s : Array Nat) (off lo count : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut sum := 0
    for i in [0:(count &&& 15)] do
      sum := sum + mul s[cDif+off+lo+i] s[cLan+lo+i]
    return sum

-- beta^8 sum_s w_s eq(s, r) over the wiring block at 2^15 (and the private
-- mask), plus the terminal points. With E(t) = a^(t+1) eq(t, round bits),
-- each row carries the external or internal column sums, so only sum E over
-- all rounds and over the partial rounds 4..25 is needed.
@[internal] def weights (input : Array Nat) (mode lift : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← factors s mode lift
    for _ in [0:1] do
      s ← eqTable s cLan 0 4
    for _ in [0:1] do
      s ← eqTable s cRnd 4 5
    let lb4 ← laneSum s 0 0 4
    let lb8 ← laneSum s 0 4 8
    let lb := lb4 + lb8
    let lce ← laneSum s 32 0 12
    let lci ← laneSum s 48 1 11
    let lci0 := mul s[cDif+48] s[cLan]
    let a := s[C.pub pWire]
    let mut power := a
    let mut all := 0
    let mut mid := 0
    for t in [0:30] do
      let e := times power s[cRnd+t]
      all := all + e
      mid := mid + e*(wlt 3 t &&& wlt t 26)
      power := times power a
    let last := mul power s[cRnd+30]
    let in0 := sub (mul (all+last) lb + mul (mul last a) lb4) (mul (mul a mid) lci)
    let in1 := mul a (mul mid lci0 + mul (sub all mid) lce)
    let mut high := s[cFac+15]
    for j in [10:15] do
      high := times high s[cFac+16+j]
    let wired := mul (sub (mul s[cFac+25] in0) (mul s[cFac+9] in1)) high
    -- Runs in mode 1 only. A word captured here would be reduced by the
    -- modulus of the field words, which the checker refuses.
    for _ in [0:(mode &&& 1)] do
      s ← mask s 1
    let total := wired + mode*s[cLan]
    let b2 := mul s[C.pub pBeta] s[C.pub pBeta]
    let b4 := mul b2 b2
    let pt ← points s
    s[cLan] := mul total (mul b4 b4) + pt
    return s

-- The weights of the initial claim: those of the slot point, and for the
-- private lift with coin r also those of the shifted point.
@[internal] def weightsAll (input : Array Nat) (mode : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← weights s mode 0
    let first := s[cLan]
    for _ in [0:(mode &&& 1)] do
      s ← weights s mode 1
    let r := s[C.pub pCoins]
    let mut inner := first
    if mode == 1 then
      inner := sub (mul (sub one r) first) (mul r s[cLan])
    s[cLan] := inner
    return s

-- Public wiring value of Stage A: round constants, key and output.
def wiring (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let a := s[C.pub pWire]
    let mut total := 0
    let mut power := a
    for t in [0:30] do
      let part := wlt 3 t &&& wlt t 26
      let ix := choose part (44+t) (12*t - 242*wlt 25 t)
      let mut row := 0
      for l in [0:((12 - 11*part) &&& 15)] do
        let k ← key12 (ix+l)
        row := row + scale s[cDif+l] k
      total := total + times row power
      power := times power a
    let mut pub := 0
    let mut out := 0
    for j in [0:4] do
      pub := pub + mul s[cDif+32+j] s[C.words j]
      out := out + mul s[cDif+j] s[C.words (4+j)]
    return total + mul pub a + mul out (mul power a)

-- The statement words and the publics of c.
@[internal] def claimFields (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    -- Everything up to the openings, four words a turn.
    for i in [0:27] do
      let k := 4*i
      s[C.ok + 0 + (k &&& 127)] := c[C.ok + 0 + (k &&& 127)]
      s[C.ok + 1 + (k &&& 127)] := c[C.ok + 1 + (k &&& 127)]
      s[C.ok + 2 + (k &&& 127)] := c[C.ok + 2 + (k &&& 127)]
      s[C.ok + 3 + (k &&& 127)] := c[C.ok + 3 + (k &&& 127)]
    return s

-- mu = prod c (2 - c) over the WHIR coins of Stage A.
def noise (s : Array Nat) (mode : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut mu := one
    for i in [0:((16 + mode) &&& 31)] do
      let r := s[C.pub pCoins + i]
      mu := mul mu (mul r (sub (2*one) r))
    return mu

-- The eight Stage A terminal values appended to a Horner sum in beta.
def known8 (s : Array Nat) (start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut known := start
    for k in [0:8] do
      known := mul known s[C.pub pBeta] + s[C.pub pValues + 7 - k]
    return known

-- The pins, highest first, appended to a Horner sum in d.
@[internal] def pinSum (c : Array Nat) (mode d start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := start
    for i in [0:87] do
      let u := 86 - i
      let cell ← pinAt (87*mode + u)
      if cell != 0 then
        acc := times acc d + c[C.words 1 + u]
    return acc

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
    for i in [0:89] do
      let r := c[C.opens 88 - i]
      let u := a0*da + a1*dc + a2*de
      let v := a0*db + a1*dd + a2*df
      a0 := (limb0 u + (r >>> 160)) % p
      a1 := (limb1 u v + ((r >>> 80) &&& low)) % p
      a2 := (limb2 v + (r &&& low)) % p
    return join a0 a1 a2

-- sum_c delta^c x_c over the 89 openings and then the claimed values: the
-- pins, the Stage A zerocheck, the WHIR chain and the final polynomial.
-- The copy claims of the queries have value zero. Runs on a private array
-- of the layout C and leaves the value in claim.
@[internal] def claimValues (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mode := c[C.mode]
    let d := c[C.delta]
    for _ in [0:1] do
      s ← claimFields s c
    let v := s[C.pub pV]
    -- WHIR chain: v inner + ood - mu known.
    let mu ← noise s mode
    let ot ← oodTerm s mode
    for _ in [0:1] do
      s ← diffusions s mode
    for _ in [0:1] do
      s ← weightsAll s mode
    let inner := s[cLan]
    let wired ← wiring s
    let known ← known8 s wired
    let zv ← zeroValue s
    let mut acc := mul v d + sub (mul v (inner + mul s[C.pub pGamma] ot)) (mul mu known)
    acc := mul acc d + zv
    let known1 ← pinSum c mode d (scale acc 1)
    let sum ← openingSum c d known1
    s[C.claim] := sum
    return s

end StageB.Claim
