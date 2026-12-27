import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace B1.Air

-- The two AIRs use the same permutation, with different column offsets.
-- Work in a private array so only the batched results cross a call boundary.
buffer! S [
  st : 17, opens : 90, alpha : 1, roots : 8, point : 11,
  sel : 11, tab : 36, pre : 32, groups : 6, reverseOrder : 1, weight : 1, stride : 1
]


namespace Perm
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def mul (a b : Nat) := times a b

-- Width-16 Poseidon2, four 64-bit keys per word, low lane first.
-- Full rounds 0..3, 22 partial keys, full rounds 4..7.
table! keys16 : Array Nat := #[
  0x4e128f68b53d8fea8c096bfce77f6c26d73cd9fbfe8e275c15ebea3fc73397c3,
  0x1c2392b214624d2a8d2520e725ad0955fe2adc6fb65acd0829b779a36b2763f6,
  0x2bbad982deccdbbf2fe298cb6f8159b02f829bed19be019a37482118206dcc6e,
  0x6bf89b59a07c2a94bec2005513b3acb3b86a814265baad10bad568b8cc60a81e,
  0xa70c87f095c74d0f7230f73c3cb7a4f23c5bad8512b8b12aa25deeb835e230f5,
  0x8cf7cf6163b7dbd3feed794df42a9b0a6cd467cfc4f242746b7606b830bb2e80,
  0x55bfb699b6181648017b811cc3589d8daa52295a684faf7b9a6e9dda597175a0,
  0x8b9d7d5b27778a21dd2fcdcd42a8229f1707950327596402c2ccaf71501c2421,
  0xa3e64b640d5bb384c74e91250a8147a52ba125c58627b5e8ac9a05525f9cf512,
  0x18af1a3742bfa3b0f2d0914a808b3db1baaeddacae3a6374f53047d18d1f9292,
  0xd2b1a15ba517e46db7fbac19a35cf793c615f4d1cc5466f39a621ef50c55bdb8,
  0x33978d2789fddd42548345386cd377f54f0cf1bb1770c4c44a290c4d7fd26f6f,
  0xab4cefe8f893d247bde3792c00c03c53c485b2a933d2be7fab78c59deb77e211,
  0x099539077f311e87a91f6003e3d984dedbf5a76f893bafeac5c0e752eab7f85f,
  0xa7b13d3661b5d1172afe9711d5ed9d7c53641bdf8991e48c097ec52232f9559e,
  0xed3fd595a3c0344a9b53a83d434934e31076fae8932d5f005a0e243fe7af6556,
  0xac1332b60e13eff01c8636beb3389b8460400ca3e2685a4528eff4b01103d100,
  0xcdb230bc4e8a06c43f98e4c0908f0a0579ffc2b14054ea0b2adafcc364e20f87,
  0xa62b43ba5cb7885891e24af19bf82551d9bca249a82a74701bcaf7705b152a74,
  0xf3411581f6617d68844461051bca39c9b3228bca606cdaa0b4898117472e797f,
  0x29da00dd799b575e2d2fcdec0886a08f6ca664253c18fb48f7fd50646782b533,
  0x5d2e3c121eb387f2dacf46dc1c31a045de884e9a17ced59e47d966cc3b6e1e93,
  0xe8521c24ac7a70b38275015a25c55b881e7dbd1daa72167d51f8b0658b124499,
  0x685174a7a8d26f0bafa28ead79f6ed6aac12de797de135b06521d121c40b3f67,
  0x559294d4324c7728fa55dcfba429f79c3058734b76dd123aeff92a08d35d9874,
  0x160ef9de243a8c0a39b533cf8d795fa5edd8f7c408f3883b7a770f53012dc178,
  0x263c46fcee2102899b13892b46ff9d1654c51a2a2ef6d528431d52da6215fe3f,
  0xc669e0a52785903a2626496e7c98d8dd5c33a5203996d38fb738c96d25aabdc4,
  0x7e41e834662b66e12615ceaf044a54f9039343ef3a81e999aecde726c8ae1f47,
  0x034b75bcb20a627487268837389a698164b334d02916f2b04ca5fd4895335783,
  0x0b72b6e0172eaf4781a652e435093e20e2d0f759acc31df458e658296cc2cd6e,
  0x942b2451fa40d1da444e19569adc0ee4de78365b028a84e64aec43cec577d66d,
  0x248c38d02a7b5cb269dbbc566f59d62e082854bf2ef7c743e24506623ea5bd6c,
  0xb6cefed606546cd96f9a25d56818b54cd96682f188d310cf4f4e8f8c09d15edb,
  0x9e673ff22a4653f8aaa2cc5d4db34bb07df5a3c35b8111cf5bc07523da38a67b,
  0xfed623e2f71b6f1af6c87b91dd4da2bfe10d20f6925b8815bd8b278d60739c62,
  0x15a26e89fad946c9d3b94fba9d005c7fbb5794711b39fa16a0f02fa52a94d0d3,
  0x400d2bf56aa2a577f3cb87db8a67cf49]

@[internal] def key16 (i : Nat) : Pure Nat := fun _ =>
  pure ((keys16[(i / 4) % 38]! >>> ((i % 4)*64)) &&& lane)

@[internal] def sbox (x : Nat) : Nat :=
  times (square (times (square x) x)) x

-- External layer on the 16 lanes of the state: circ(2,3,1,1) on every group
-- of four, then the sum of the groups. Limbs grow by at most 35 times, so
-- nothing is reduced. Written out so that every lane has a literal address.
@[internal] def ext (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let a0 := s[S.st 0]
    let b0 := s[S.st 1]
    let c0 := s[S.st 2]
    let d0 := s[S.st 3]
    let t0 := a0+b0+c0+d0
    s[S.st 0] := t0+a0+2*b0
    s[S.st 1] := t0+b0+2*c0
    s[S.st 2] := t0+c0+2*d0
    s[S.st 3] := t0+d0+2*a0
    let a1 := s[S.st 4]
    let b1 := s[S.st 5]
    let c1 := s[S.st 6]
    let d1 := s[S.st 7]
    let t1 := a1+b1+c1+d1
    s[S.st 4] := t1+a1+2*b1
    s[S.st 5] := t1+b1+2*c1
    s[S.st 6] := t1+c1+2*d1
    s[S.st 7] := t1+d1+2*a1
    let a2 := s[S.st 8]
    let b2 := s[S.st 9]
    let c2 := s[S.st 10]
    let d2 := s[S.st 11]
    let t2 := a2+b2+c2+d2
    s[S.st 8] := t2+a2+2*b2
    s[S.st 9] := t2+b2+2*c2
    s[S.st 10] := t2+c2+2*d2
    s[S.st 11] := t2+d2+2*a2
    let a3 := s[S.st 12]
    let b3 := s[S.st 13]
    let c3 := s[S.st 14]
    let d3 := s[S.st 15]
    let t3 := a3+b3+c3+d3
    s[S.st 12] := t3+a3+2*b3
    s[S.st 13] := t3+b3+2*c3
    s[S.st 14] := t3+c3+2*d3
    s[S.st 15] := t3+d3+2*a3
    let e0 := s[S.st 0]
    let f0 := s[S.st 4]
    let g0 := s[S.st 8]
    let h0 := s[S.st 12]
    let u0 := e0+f0+g0+h0
    s[S.st 0] := e0+u0
    s[S.st 4] := f0+u0
    s[S.st 8] := g0+u0
    s[S.st 12] := h0+u0
    let e1 := s[S.st 1]
    let f1 := s[S.st 5]
    let g1 := s[S.st 9]
    let h1 := s[S.st 13]
    let u1 := e1+f1+g1+h1
    s[S.st 1] := e1+u1
    s[S.st 5] := f1+u1
    s[S.st 9] := g1+u1
    s[S.st 13] := h1+u1
    let e2 := s[S.st 2]
    let f2 := s[S.st 6]
    let g2 := s[S.st 10]
    let h2 := s[S.st 14]
    let u2 := e2+f2+g2+h2
    s[S.st 2] := e2+u2
    s[S.st 6] := f2+u2
    s[S.st 10] := g2+u2
    s[S.st 14] := h2+u2
    let e3 := s[S.st 3]
    let f3 := s[S.st 7]
    let g3 := s[S.st 11]
    let h3 := s[S.st 15]
    let u3 := e3+f3+g3+h3
    s[S.st 3] := e3+u3
    s[S.st 7] := f3+u3
    s[S.st 11] := g3+u3
    s[S.st 15] := h3+u3
    return s

-- The permutation constraints run on a state of 16 lanes with the Horner
-- sum of the pushed constraints in slot 16.
-- One full round against the 16 committed values at column c, with keys
-- from r. The state continues from those values.
@[internal] def round (input : Array Nat) (r c : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    -- The loops index down from the ends of the two runs of 16 slots.
    let n := 16
    let top := S.st 16
    let ends := S.opens 16 + (c &&& 127)
    for l in [0:n] do
      let k ← key16 (r+l)
      s[top - (n-l)] := sbox (s[top - (n-l)] + ofBase k)
    s ← ext s r
    let alpha := s[S.alpha]
    -- The outer AIR uses descending powers. The core uses ascending
    -- powers, restarting at zero for each row. Reverse the lane order
    -- and advance the weight by alpha^16 after each full core round.
    let rev := s[S.reverseOrder]
    let mut g := choose rev 0 s[S.st 16]
    for i in [0:n] do
      let l := choose rev (n-1-i) i
      let target := s[ends - (n-l)]
      g := mul g alpha + sub target s[top - (n-l)]
      s[top - (n-l)] := target
    let weight := s[S.weight]
    s[S.st 16] := choose rev (s[S.st 16] + mul weight g) g
    s[S.weight] := mul weight s[S.stride]
    return s

-- The 22 partial rounds against columns 16..37 or 20..41. The internal
-- layer adds the sum of the lanes to each lane times its diagonal entry. Lane
-- 1 has entry 1 and is never reduced, so its limbs stay below 23 p.
@[internal] def partials (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let n := 22
    let rev := s[S.reverseOrder]
    let ends := S.opens 38 + 4*rev
    let alpha := s[S.alpha]
    let mut g := 0
    let mut weight := one
    for j in [0:n] do
      let pv := s[ends - (n-j)]
      let k ← key16 (64+j)
      let err := sub pv (sbox (s[S.st 0] + ofBase k))
      g := choose rev g err + mul (choose rev err g) (choose rev weight alpha)
      weight := mul weight alpha
      let sum := pv + s[S.st 1] + s[S.st 2] + s[S.st 3] + s[S.st 4] + s[S.st 5] + s[S.st 6] + s[S.st 7] + s[S.st 8] + s[S.st 9] + s[S.st 10] + s[S.st 11] + s[S.st 12] + s[S.st 13] + s[S.st 14] + s[S.st 15]
      let all := times1 sum 1
      s[S.st 0] := all + scale pv 0xfffffffeffffffff
      s[S.st 1] := all + s[S.st 1]
      s[S.st 2] := all + scale s[S.st 2] 2
      s[S.st 3] := all + scale s[S.st 3] 0x7fffffff80000001
      s[S.st 4] := all + scale s[S.st 4] 3
      s[S.st 5] := all + scale s[S.st 5] 4
      s[S.st 6] := all + scale s[S.st 6] 0x7fffffff80000000
      s[S.st 7] := all + scale s[S.st 7] 0xfffffffefffffffe
      s[S.st 8] := all + scale s[S.st 8] 0xfffffffefffffffd
      s[S.st 9] := all + scale s[S.st 9] 0xdfffffff20000001
      s[S.st 10] := all + scale s[S.st 10] 0xefffffff10000001
      s[S.st 11] := all + scale s[S.st 11] 0xf7ffffff08000001
      s[S.st 12] := all + scale s[S.st 12] 0x1fffffffe0000000
      s[S.st 13] := all + scale s[S.st 13] 0xffffffff0000000
      s[S.st 14] := all + scale s[S.st 14] 0x7fffffff8000000
      s[S.st 15] := all + scale s[S.st 15] 0xfffffffe00000002
    s[S.st 16] := g
    s[S.weight] := weight
    return s

-- Push a[l] - b[l] for four columns from a and b.
@[internal] def match4 (s : Array Nat) (g0 a b : Nat) : Pure Nat := tarn_do
  unchecked do
    let rev := s[S.reverseOrder]
    let mut g := choose rev 0 g0
    for i in [0:4] do
      let l := choose rev (3-i) i
      g := mul g s[S.alpha] + sub s[S.opens (a+l)] s[S.opens (b+l)]
    if rev == 1 then
      g := g0 + mul s[S.weight] g
    return g

-- The committed state in columns 0..15, with an empty sum.
@[internal] def openState (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for l in [0:16] do
      s[S.st l] := s[S.opens l]
    s[S.st 16] := 0
    s[S.weight] := one
    return s

-- Permutation rows: initial layer and rounds 1..4, the partial rounds and
-- rounds 5..6, rounds 7..8. k = 0 for Stage B and k = 1 for CORE_SHRINK.
@[internal] def airPerm (input : Array Nat) (k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[S.reverseOrder] := k
    s ← openState s k
    s ← ext s k
    s ← round s 0 16
    s ← round s 16 32
    s ← round s 32 48
    s ← round s 48 64
    let g0 ← match4 s s[S.st 16] 80 0
    s[S.groups (3*k)] := g0
    s ← openState s k
    s ← partials s k
    s ← round s 86 (38+4*k)
    s ← round s 102 64
    let g1 ← match4 s s[S.st 16] 80 (choose k 16 54)
    s[S.groups (3*k+1)] := g1
    s ← openState s k
    s ← round s 118 (16+4*k)
    s ← round s 134 (32+4*k)
    s[S.groups (3*k+2)] := s[S.st 16]
    return s

@[internal] def both (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[S.alpha] := c[C.alpha]
    for i in [0:84] do
      s[S.opens i] := c[C.opens i]
    s ← airPerm s 0
    let a := c[C.pub pAlpha]
    s[S.alpha] := a
    let mut stride := a
    for _ in [0:4] do
      stride := square stride
    s[S.stride] := stride
    for i in [0:84] do
      s[S.opens i] := c[C.pub (pMain+i)]
    s ← airPerm s 1
    return s

end Perm
@[internal] def sqr (x : Nat) := square x

@[internal] def permStage (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← Perm.both S.zeros c cd
  let mut c := c
  c[C.outer 0] := s[S.groups 0]!
  c[C.outer 1] := s[S.groups 1]!
  c[C.outer 2] := s[S.groups 2]!
  c[C.core 0] := s[S.groups 3]!
  c[C.core 1] := s[S.groups 4]!
  c[C.core 2] := s[S.groups 5]!
  return c

@[internal] def mul (a b : Nat) := times a b
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d

@[internal] def powN (x n : Nat) : Pure Nat := tarn_do
  let mut y := one
  let mut b := x
  for i in [0:8] do
    if ((n >>> i) &&& 1) == 1 then
      y := mul y b
    b := sqr b
  return y

-- Close a Horner group of n constraints under a selector.
@[internal] def close (total group sel alpha n : Nat) : Pure Nat := tarn_do
  let a ← powN alpha n
  return dot2 total a sel group

-- Chain flags, routing, both root boundaries and the transitions to the
-- next chain row, with round-one corrections.
@[internal] def airChain (s : Array Nat) (input : Nat) : Pure Nat := tarn_do
  unchecked do
    let alpha := s[S.alpha]
    let fa := s[S.opens 53]
    let fb := s[S.opens 58]
    let b0 := s[S.opens 59]
    let b1 := s[S.opens 60]
    let fe := sub one (fa+fb)
    let mut g := 0
    for i in [0:4] do
      let x := s[choose (weq i 0) (S.opens 53) (S.opens 57 + i)]
      g := mul g alpha + sub (mul x x) x
    g := mul g alpha + mul fa fb
    g := mul g alpha + mul (sub one fa) s[S.opens 49]
    g := mul g alpha + mul fe s[S.opens 50]
    g := mul g alpha + mul fe s[S.opens 48]
    for l in [12:16] do
      g := mul g alpha + mul fa (sub s[S.opens 64 + l] s[S.opens 32 + l])
    let p3 := mul b0 b1
    for l in [0:4] do
      let dg := s[S.opens 32 + l] + s[S.opens 54 + l]
      -- Selection by the two index bits, as a bilinear interpolation.
      let c0 := s[S.opens 64 + l]
      let c1 := s[S.opens 68 + l]
      let c2 := s[S.opens 72 + l]
      let c3 := s[S.opens 76 + l] + (l/3)*0xb1b0bbba000000000000000000000000000000000000000000000000
      let child := c0 + mul b0 (sub c1 c0) + mul b1 (sub c2 c0) + mul p3 (sub (c0+c3) (c1+c2))
      g := mul g alpha + mul fb (sub dg child)
    let mut total ← close input g (s[S.sel 5]+s[S.sel 6]) alpha 16
    for r in [0:2] do
      g := 0
      for l in [0:4] do
        g := mul g alpha + mul fe (sub (s[S.opens 32 + l] + s[S.opens 54 + l]) s[S.roots (4*r+l)])
      total ← close total g s[S.sel (5+r)] alpha 4
    let sc := s[S.sel 4]
    let sfe := mul s[S.sel 7] fe
    let rem1 := s[S.opens 84]
    let rem := s[S.opens 48]
    g := mul sc (wsub (s[S.opens 85]+fa) (s[S.opens 49]+10*fe)) + 3*sfe
    g := mul g alpha + mul sc (wsub (s[S.opens 86]+fb) (s[S.opens 50]+11*fe))
    g := mul g alpha + mul (mul sc fb) (sub rem (4*rem1+b0+2*b1))
    g := mul g alpha + mul (mul sc fa) (sub rem1 rem)
    let scfe := mul sc fe
    g := mul g alpha + mul scfe (sub s[S.opens 76] (ofBase 0x4c45414600000001))
    for l in [13:16] do
      g := mul g alpha + mul scfe s[S.opens 64 + l]
    return mul total (← powN alpha 8) + g

-- Residue sums of eq over the low j bits. All progressions in
-- layout::selectors have step three, and 2^j alternates between 1 and 2.
@[internal] def residues (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[S.tab 0] := one
    for j in [0:11] do
      let r := s[S.point j]
      for x in [0:3] do
        let v := s[S.tab (3*j+x)]
        s[S.tab (3*j+3+x)] := v + mul r (sub s[S.tab (3*j + (x+2-(j &&& 1)) % 3)] v)
    return s

-- Prefix at the last row x = 3n-1. The first two residues include n
-- rows, the third n-1. Return eq(x) separately for inclusive endpoints.
@[internal] def prefixSums (s : Array Nat) (x : Nat) : Pure (Nat × Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut a := 0
    let mut b := 0
    let mut c := 0
    let mut fixed := one
    for jj in [0:11] do
      let j := 10-jj
      let hit := mul fixed s[S.point j]
      let miss := less fixed hit
      fixed := miss
      if (x >>> j) &&& 1 == 1 then
        fixed := hit
        let high := 2*((x >>> (j+1)) <<< (j+1))
        a := a + mul miss s[S.tab (3*j + high % 3)]
        b := b + mul miss s[S.tab (3*j + (high+1) % 3)]
        c := c + mul miss s[S.tab (3*j + (high+2) % 3)]
    return (a,b,c,fixed)

-- Endpoints for all eleven selectors in layout.rs.
table! boundaries : Array Nat := #[175,483,673,8,95,96,122,682]

@[internal] def selectors (input : Array Nat) (k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s ← residues s k
    for i in [0:8] do
      let (a,b,c,e) ← prefixSums s (3*boundaries[i % 8]!-1)
      s[S.pre (4*i)] := a
      s[S.pre (4*i+1)] := b
      s[S.pre (4*i+2)] := c
      s[S.pre (4*i+3)] := e
    let last := s[S.pre 10]+s[S.pre 11]
    s[S.sel 0] := s[S.pre 8]
    s[S.sel 1] := s[S.pre 9]
    s[S.sel 2] := last
    s[S.sel 3] := s[S.pre 2]
    s[S.sel 4] := sub s[S.pre 10] (s[S.pre 2]+s[S.pre 3])
    s[S.sel 5] := sub (s[S.pre 6]+s[S.pre 7]) (s[S.pre 2]+s[S.pre 3])
    s[S.sel 6] := sub last (s[S.pre 6]+s[S.pre 7])
    s[S.sel 7] := sub s[S.pre 10] s[S.pre 6]
    s[S.sel 8] := sub s[S.pre 18] s[S.pre 14]
    s[S.sel 9] := sub s[S.pre 26] s[S.pre 22]
    s[S.sel 10] := sub s[S.pre 29] s[S.pre 9]
    return s

@[internal] def elem (s : Array Nat) (i : Nat) : Pure Nat := tarn_do
  unchecked do
    return triple s[S.opens i] s[S.opens (i+1)] s[S.opens (i+2)]

@[internal] def interpolate4 (a b c d x y : Nat) : Nat :=
  let lo := a + mul x (sub b a)
  let hi := c + mul x (sub d c)
  lo + mul y (sub hi lo)

-- The last six constraints, in air::evaluate order. The round and the
-- zerocheck product use the same message and coordinate.
@[internal] def lookup (s : Array Nat) (total : Nat) : Pure Nat := tarn_do
  unchecked do
    let alpha := s[S.alpha]
    let a ← elem s 64
    let b ← elem s 67
    let c ← elem s 70
    let d ← elem s 73
    let prod := mul (← elem s 58) (a+b+c+d)
    let r ← elem s 87
    let next := mul r (a + mul r (b + mul r (c + mul r d)))
    let coin := sub (← elem s 51) (← elem s 32)
    let step := sub ((← elem s 84) + prod) ((← elem s 48) + next)
    let u := dot2 total (sqr alpha) s[S.sel 8] (mul coin alpha + step)
    let v := dot2 u alpha s[S.sel 9] (sub (← elem s 61) prod)
    let n0 ← elem s 0
    let n1 ← elem s 3
    let n2 ← elem s 6
    let n3 ← elem s 9
    let d0 ← elem s 12
    let d1 ← elem s 15
    let d2 ← elem s 18
    let d3 ← elem s 21
    let lo := mul d0 d1
    let hi := mul d2 d3
    let den := mul lo hi
    let num := dot2 (dot2 n0 d1 n1 d0) hi (dot2 n2 d3 n3 d2) lo
    let g := sub (num + mul (← elem s 36) den) (← elem s 33)
    let h := mul g alpha + sub (mul den (← elem s 42)) one
    let x ← elem s 24
    let y ← elem s 27
    let child := interpolate4 n0 n1 n2 n3 x y + mul (← elem s 30) (interpolate4 d0 d1 d2 d3 x y)
    return dot2 v (mul alpha (sqr alpha)) s[S.sel 10] (mul h alpha + sub (← elem s 39) child)

@[internal] def fields (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[S.alpha] := c[C.alpha]
    for i in [0:11] do
      s[S.point i] := c[C.point i]
    for i in [0:8] do
      s[S.roots i] := c[C.roots i]
    for i in [0:90] do
      s[S.opens i] := c[C.opens i]
    return s

@[internal] def evaluate (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s ← fields s c
    s ← selectors s 0
    let alpha := s[S.alpha]
    let t0 := mul c[C.outer 0] s[S.sel 0]
    let t1 ← close t0 c[C.outer 1] s[S.sel 1] alpha 58
    let t2 ← close t1 c[C.outer 2] s[S.sel 2] alpha 32
    let mut g := 0
    for i in [0:4] do
      g := mul g alpha + sub s[S.opens (76+i)] s[S.opens (44+i)]
    let t3 ← close t2 g s[S.sel 3] alpha 4
    let b ← airChain s t3
    let t ← lookup s b
    s[S.st 16] := t
    return s

@[internal] def run (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← evaluate S.zeros c cd
  return c.set! C.relation s[S.st 16]!

end B1.Air
