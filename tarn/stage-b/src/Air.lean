import Protocol
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB.Air

-- Every contract has its own copies of the small frames.
@[internal] def mul (a b : Nat) := times a b
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d

-- Width-16 Poseidon2 round keys in permutation order (8 full rounds of 16
-- lanes around 22 partial keys at 64..85), then the internal diagonal. Six
-- shape constants per mode follow at 166: the initial capacity, the first
-- domain generator and the round-one generator minus the first.
table! keys16 : Array Nat := #[
  0x15ebea3fc73397c3, 0xd73cd9fbfe8e275c, 0x8c096bfce77f6c26, 0x4e128f68b53d8fea, 0x29b779a36b2763f6, 0xfe2adc6fb65acd08,
  0x8d2520e725ad0955, 0x1c2392b214624d2a, 0x37482118206dcc6e, 0x2f829bed19be019a, 0x2fe298cb6f8159b0, 0x2bbad982deccdbbf,
  0xbad568b8cc60a81e, 0xb86a814265baad10, 0xbec2005513b3acb3, 0x6bf89b59a07c2a94, 0xa25deeb835e230f5, 0x3c5bad8512b8b12a,
  0x7230f73c3cb7a4f2, 0xa70c87f095c74d0f, 0x6b7606b830bb2e80, 0x6cd467cfc4f24274, 0xfeed794df42a9b0a, 0x8cf7cf6163b7dbd3,
  0x9a6e9dda597175a0, 0xaa52295a684faf7b, 0x017b811cc3589d8d, 0x55bfb699b6181648, 0xc2ccaf71501c2421, 0x1707950327596402,
  0xdd2fcdcd42a8229f, 0x8b9d7d5b27778a21, 0xac9a05525f9cf512, 0x2ba125c58627b5e8, 0xc74e91250a8147a5, 0xa3e64b640d5bb384,
  0xf53047d18d1f9292, 0xbaaeddacae3a6374, 0xf2d0914a808b3db1, 0x18af1a3742bfa3b0, 0x9a621ef50c55bdb8, 0xc615f4d1cc5466f3,
  0xb7fbac19a35cf793, 0xd2b1a15ba517e46d, 0x4a290c4d7fd26f6f, 0x4f0cf1bb1770c4c4, 0x548345386cd377f5, 0x33978d2789fddd42,
  0xab78c59deb77e211, 0xc485b2a933d2be7f, 0xbde3792c00c03c53, 0xab4cefe8f893d247, 0xc5c0e752eab7f85f, 0xdbf5a76f893bafea,
  0xa91f6003e3d984de, 0x099539077f311e87, 0x097ec52232f9559e, 0x53641bdf8991e48c, 0x2afe9711d5ed9d7c, 0xa7b13d3661b5d117,
  0x5a0e243fe7af6556, 0x1076fae8932d5f00, 0x9b53a83d434934e3, 0xed3fd595a3c0344a, 0x28eff4b01103d100, 0x60400ca3e2685a45,
  0x1c8636beb3389b84, 0xac1332b60e13eff0, 0x2adafcc364e20f87, 0x79ffc2b14054ea0b, 0x3f98e4c0908f0a05, 0xcdb230bc4e8a06c4,
  0x1bcaf7705b152a74, 0xd9bca249a82a7470, 0x91e24af19bf82551, 0xa62b43ba5cb78858, 0xb4898117472e797f, 0xb3228bca606cdaa0,
  0x844461051bca39c9, 0xf3411581f6617d68, 0xf7fd50646782b533, 0x6ca664253c18fb48, 0x2d2fcdec0886a08f, 0x29da00dd799b575e,
  0x47d966cc3b6e1e93, 0xde884e9a17ced59e, 0xdacf46dc1c31a045, 0x5d2e3c121eb387f2, 0x51f8b0658b124499, 0x1e7dbd1daa72167d,
  0x8275015a25c55b88, 0xe8521c24ac7a70b3, 0x6521d121c40b3f67, 0xac12de797de135b0, 0xafa28ead79f6ed6a, 0x685174a7a8d26f0b,
  0xeff92a08d35d9874, 0x3058734b76dd123a, 0xfa55dcfba429f79c, 0x559294d4324c7728, 0x7a770f53012dc178, 0xedd8f7c408f3883b,
  0x39b533cf8d795fa5, 0x160ef9de243a8c0a, 0x431d52da6215fe3f, 0x54c51a2a2ef6d528, 0x9b13892b46ff9d16, 0x263c46fcee210289,
  0xb738c96d25aabdc4, 0x5c33a5203996d38f, 0x2626496e7c98d8dd, 0xc669e0a52785903a, 0xaecde726c8ae1f47, 0x039343ef3a81e999,
  0x2615ceaf044a54f9, 0x7e41e834662b66e1, 0x4ca5fd4895335783, 0x64b334d02916f2b0, 0x87268837389a6981, 0x034b75bcb20a6274,
  0x58e658296cc2cd6e, 0xe2d0f759acc31df4, 0x81a652e435093e20, 0x0b72b6e0172eaf47, 0x4aec43cec577d66d, 0xde78365b028a84e6,
  0x444e19569adc0ee4, 0x942b2451fa40d1da, 0xe24506623ea5bd6c, 0x082854bf2ef7c743, 0x69dbbc566f59d62e, 0x248c38d02a7b5cb2,
  0x4f4e8f8c09d15edb, 0xd96682f188d310cf, 0x6f9a25d56818b54c, 0xb6cefed606546cd9, 0x5bc07523da38a67b, 0x7df5a3c35b8111cf,
  0xaaa2cc5d4db34bb0, 0x9e673ff22a4653f8, 0xbd8b278d60739c62, 0xe10d20f6925b8815, 0xf6c87b91dd4da2bf, 0xfed623e2f71b6f1a,
  0xa0f02fa52a94d0d3, 0xbb5794711b39fa16, 0xd3b94fba9d005c7f, 0x15a26e89fad946c9, 0xf3cb87db8a67cf49, 0x400d2bf56aa2a577,
  0xfffffffeffffffff, 0x0000000000000001, 0x0000000000000002, 0x7fffffff80000001, 0x0000000000000003, 0x0000000000000004,
  0x7fffffff80000000, 0xfffffffefffffffe, 0xfffffffefffffffd, 0xdfffffff20000001, 0xefffffff10000001, 0xf7ffffff08000001,
  0x1fffffffe0000000, 0x0ffffffff0000000, 0x07fffffff8000000, 0xfffffffe00000002,
  0x58ed696667d2eba6, 0x8347d92ef3c6ab46, 0x6d2837e939e22dd4, 0x789b5f572fe90857, 0x10d78dd8915a171d, 0xdc6a4282e77ccb69,
  0x9f1ea7f530f20849, 0xe7a28c0482c04bc5, 0x4e7c1b267af5d0c3, 0x68556a50c9cd1e80, 0xdfa8c93ba46d2666, 0x795bcbc35bdd1e20]

@[internal] def key16 (i : Nat) : Pure Nat := fun _ => pure keys16[i % 178]!

@[internal] def sbox (x : Nat) : Nat :=
  times (square (times (square x) x)) x

@[internal] def powN (x n : Nat) : Pure Nat := tarn_do
  let mut y := one
  let mut b := x
  for i in [0:8] do
    if ((n >>> i) &&& 1) == 1 then
      y := times y b
    b := times b b
  return y

-- Close a Horner group of n constraints under a selector.
@[internal] def close (total group sel alpha n : Nat) : Pure Nat := tarn_do
  let a ← powN alpha n
  return dot2 total a sel group

-- External layer on the 16 lanes of the state: circ(2,3,1,1) on every group
-- of four, then the sum of the groups. Limbs grow by at most 35 times, so
-- nothing is reduced. Written out so that every lane has a literal address.
@[internal] def ext (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let a0 := s[C.st 0]
    let b0 := s[C.st 1]
    let c0 := s[C.st 2]
    let d0 := s[C.st 3]
    let t0 := a0+b0+c0+d0
    s[C.st 0] := t0+a0+2*b0
    s[C.st 1] := t0+b0+2*c0
    s[C.st 2] := t0+c0+2*d0
    s[C.st 3] := t0+d0+2*a0
    let a1 := s[C.st 4]
    let b1 := s[C.st 5]
    let c1 := s[C.st 6]
    let d1 := s[C.st 7]
    let t1 := a1+b1+c1+d1
    s[C.st 4] := t1+a1+2*b1
    s[C.st 5] := t1+b1+2*c1
    s[C.st 6] := t1+c1+2*d1
    s[C.st 7] := t1+d1+2*a1
    let a2 := s[C.st 8]
    let b2 := s[C.st 9]
    let c2 := s[C.st 10]
    let d2 := s[C.st 11]
    let t2 := a2+b2+c2+d2
    s[C.st 8] := t2+a2+2*b2
    s[C.st 9] := t2+b2+2*c2
    s[C.st 10] := t2+c2+2*d2
    s[C.st 11] := t2+d2+2*a2
    let a3 := s[C.st 12]
    let b3 := s[C.st 13]
    let c3 := s[C.st 14]
    let d3 := s[C.st 15]
    let t3 := a3+b3+c3+d3
    s[C.st 12] := t3+a3+2*b3
    s[C.st 13] := t3+b3+2*c3
    s[C.st 14] := t3+c3+2*d3
    s[C.st 15] := t3+d3+2*a3
    let e0 := s[C.st 0]
    let f0 := s[C.st 4]
    let g0 := s[C.st 8]
    let h0 := s[C.st 12]
    let u0 := e0+f0+g0+h0
    s[C.st 0] := e0+u0
    s[C.st 4] := f0+u0
    s[C.st 8] := g0+u0
    s[C.st 12] := h0+u0
    let e1 := s[C.st 1]
    let f1 := s[C.st 5]
    let g1 := s[C.st 9]
    let h1 := s[C.st 13]
    let u1 := e1+f1+g1+h1
    s[C.st 1] := e1+u1
    s[C.st 5] := f1+u1
    s[C.st 9] := g1+u1
    s[C.st 13] := h1+u1
    let e2 := s[C.st 2]
    let f2 := s[C.st 6]
    let g2 := s[C.st 10]
    let h2 := s[C.st 14]
    let u2 := e2+f2+g2+h2
    s[C.st 2] := e2+u2
    s[C.st 6] := f2+u2
    s[C.st 10] := g2+u2
    s[C.st 14] := h2+u2
    let e3 := s[C.st 3]
    let f3 := s[C.st 7]
    let g3 := s[C.st 11]
    let h3 := s[C.st 15]
    let u3 := e3+f3+g3+h3
    s[C.st 3] := e3+u3
    s[C.st 7] := f3+u3
    s[C.st 11] := g3+u3
    s[C.st 15] := h3+u3
    return s

-- The permutation constraints run on a state of 16 lanes with the Horner
-- sum of the pushed constraints in slot 16.
-- One full round against the 16 committed values at column c, with keys
-- from r. The state continues from those values.
@[internal] def round (input : Array Nat) (r c : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    -- The loops index down from the ends of the two runs of 16 slots.
    let n := (s.size - (C.size-16)) &&& 31
    let top := s.size - (C.size - C.st 16)
    let ends := C.opens 16 + (c &&& 127)
    for l in [0:n] do
      let k ← key16 (r+l)
      s[top - (n-l)] := sbox (s[top - (n-l)] + ofBase k)
    for _ in [0:1] do
      s ← ext s r
    let alpha := s[C.alpha]
    let mut g := s[C.st 16]
    for l in [0:n] do
      let target := s[ends - (n-l)]
      g := times g alpha + sub target s[top - (n-l)]
      s[top - (n-l)] := target
    s[C.st 16] := g
    return s

-- The 22 partial rounds against committed columns 16..37. The internal
-- layer adds the sum of the lanes to each lane times its diagonal entry. Lane
-- 1 has entry 1 and is never reduced, so its limbs stay below 23 p.
@[internal] def partials (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let n := (s.size - (C.size-22)) &&& 31
    let ends := s.size - (C.size - C.opens 38)
    for j in [0:n] do
      let pv := s[ends - (n-j)]
      let k ← key16 (64+j)
      s[C.st 16] := times s[C.st 16] s[C.alpha] + sub pv (sbox (s[C.st 0] + ofBase k))
      let sum := pv + s[C.st 1] + s[C.st 2] + s[C.st 3] + s[C.st 4] + s[C.st 5] + s[C.st 6] + s[C.st 7] + s[C.st 8] + s[C.st 9] + s[C.st 10] + s[C.st 11] + s[C.st 12] + s[C.st 13] + s[C.st 14] + s[C.st 15]
      let all := times1 sum 1
      s[C.st 0] := all + times1 pv 0xfffffffeffffffff
      s[C.st 1] := all + s[C.st 1]
      s[C.st 2] := all + times1 s[C.st 2] 2
      s[C.st 3] := all + times1 s[C.st 3] 0x7fffffff80000001
      s[C.st 4] := all + times1 s[C.st 4] 3
      s[C.st 5] := all + times1 s[C.st 5] 4
      s[C.st 6] := all + times1 s[C.st 6] 0x7fffffff80000000
      s[C.st 7] := all + times1 s[C.st 7] 0xfffffffefffffffe
      s[C.st 8] := all + times1 s[C.st 8] 0xfffffffefffffffd
      s[C.st 9] := all + times1 s[C.st 9] 0xdfffffff20000001
      s[C.st 10] := all + times1 s[C.st 10] 0xefffffff10000001
      s[C.st 11] := all + times1 s[C.st 11] 0xf7ffffff08000001
      s[C.st 12] := all + times1 s[C.st 12] 0x1fffffffe0000000
      s[C.st 13] := all + times1 s[C.st 13] 0xffffffff0000000
      s[C.st 14] := all + times1 s[C.st 14] 0x7fffffff8000000
      s[C.st 15] := all + times1 s[C.st 15] 0xfffffffe00000002
    return s

-- Push a[l] - b[l] for four columns from a and b.
@[internal] def match4 (s : Array Nat) (g0 a b : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut g := g0
    for l in [0:4] do
      g := mul g s[C.alpha] + sub s[C.opens (a+l)] s[C.opens (b+l)]
    return g

-- The committed state in columns 0..15, with an empty sum.
@[internal] def openState (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for l in [0:16] do
      s[C.st l] := s[C.opens l]
    s[C.st 16] := 0
    return s

-- Permutation rows: initial layer and rounds 1..4, the partial rounds and
-- rounds 5..6, rounds 7..8, then transcript capacity continuity. Leaves the
-- batched sum in st 16.
@[internal] def airPerm (input : Array Nat) (k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let alpha := s[C.alpha]
    for _ in [0:1] do
      s ← openState s k
    for _ in [0:1] do
      s ← ext s k
    for _ in [0:1] do
      s ← round s 0 16
    for _ in [0:1] do
      s ← round s 16 32
    for _ in [0:1] do
      s ← round s 32 48
    for _ in [0:1] do
      s ← round s 48 64
    let g0 ← match4 s s[C.st 16] 80 0
    let t0 ← close 0 g0 s[C.sel 0] alpha 68
    for _ in [0:1] do
      s ← openState s k
    for _ in [0:1] do
      s ← partials s k
    for _ in [0:1] do
      s ← round s 86 38
    for _ in [0:1] do
      s ← round s 102 64
    let g1 ← match4 s s[C.st 16] 80 54
    let t1 ← close t0 g1 s[C.sel 1] alpha 58
    for _ in [0:1] do
      s ← openState s k
    for _ in [0:1] do
      s ← round s 118 16
    for _ in [0:1] do
      s ← round s 134 32
    let t2 ← close t1 s[C.st 16] s[C.sel 2] alpha 32
    let g3 ← match4 s 0 76 44
    let t3 ← close t2 g3 s[C.sel 3] alpha 4
    s[C.st 16] := t3
    return s

-- Chain flags, routing, both root boundaries and the transitions to the
-- next chain row, with round-one corrections.
@[internal] def airChain (s : Array Nat) (input mode : Nat) : Pure Nat := tarn_do
  unchecked do
    let alpha := s[C.alpha]
    let fa := s[C.opens 53]
    let fb := s[C.opens 58]
    let b0 := s[C.opens 59]
    let b1 := s[C.opens 60]
    let fe := sub one (fa+fb)
    let mut g := 0
    for i in [0:4] do
      let x := s[choose (weq i 0) (C.opens 53) (C.opens 57 + i)]
      g := mul g alpha + sub (mul x x) x
    g := mul g alpha + mul fa fb
    g := mul g alpha + mul (sub one fa) s[C.opens 49]
    g := mul g alpha + mul fe s[C.opens 50]
    g := mul g alpha + mul fe s[C.opens 48]
    for l in [12:16] do
      g := times g alpha + times fa (sub s[C.opens 64 + l] s[C.opens 32 + l])
    let p3 := mul b0 b1
    for l in [0:4] do
      let dg := s[C.opens 32 + l] + s[C.opens 54 + l]
      -- Selection by the two index bits, as a bilinear interpolation.
      let c0 := s[C.opens 64 + l]
      let c1 := s[C.opens 68 + l]
      let c2 := s[C.opens 72 + l]
      let c3 := s[C.opens 76 + l] + (l/3)*0xb1b0bbba000000000000000000000000000000000000000000000000
      let child := c0 + mul b0 (sub c1 c0) + mul b1 (sub c2 c0) + mul p3 (sub (c0+c3) (c1+c2))
      g := mul g alpha + mul fb (sub dg child)
    let mut total ← close input g (s[C.sel 5]+s[C.sel 6]) alpha 16
    for r in [0:2] do
      g := 0
      for l in [0:4] do
        g := mul g alpha + mul fe (sub (s[C.opens 32 + l] + s[C.opens 54 + l]) s[C.roots (4*r+l)])
      total ← close total g s[C.sel (5+r)] alpha 4
    let sc := s[C.sel 4]
    let sfe := mul s[C.sel 7] fe
    let rem1 := s[C.opens 84]
    let rem := s[C.opens 48]
    let x := s[C.opens 51]
    let pw := s[C.opens 52]
    g := sub (mul sc (wsub (s[C.opens 85]+fa) (s[C.opens 49]+2*fe))) sfe
    g := mul g alpha + mul sc (wsub (s[C.opens 86]+fb) (s[C.opens 50]+(11+mode)*fe))
    g := mul g alpha + mul (mul sc fb) (sub rem (4*rem1+b0+2*b1))
    g := mul g alpha + mul (mul sc fa) (sub rem1 rem)
    let pw2 := mul pw pw
    let step := mul (mul x (one + mul b0 (sub pw one))) (one + mul b1 (sub pw2 one))
    g := mul g alpha + mul sc (wsub s[C.opens 87] (mul fa x + mul fb step + 7*fe))
    let w0 ← key16 (170+6*mode)
    let w1 ← key16 (171+6*mode)
    g := mul g alpha + sub (mul sc (wsub s[C.opens 88] (mul fa pw + mul fb (mul pw2 pw2) + scale fe w0))) (scale sfe w1)
    let scfe := mul sc fe
    g := mul g alpha + mul scfe (sub s[C.opens 76] (ofBase 0x4c45414600000001))
    for l in [13:16] do
      g := times g alpha + times scfe s[C.opens 64 + l]
    return mul total (← powN alpha 10) + g

-- The Stage A fold of a leaf of 2^k values with inverse coset powers at
-- opening 48 and coins c0..c0+k: (1-r)(a+b) + r x tw^j (a-b), then /2^k.
-- Works in place on the slots from at0 and leaves the value in the first.
@[internal] def foldStage (input : Array Nat) (at0 c0 size step0 norm : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut half := size
    let mut step := step0
    for i in [0:5] do
      let r := s[C.pub (pCoins + c0 + i)]
      let left := sub one r
      let mut t := mul r s[C.opens (48+i)]
      for j in [0:(half &&& 31)] do
        let a := s[at0+j]
        let b := s[at0+j+half]
        s[at0+j] := dot2 left (a+b) t (sub a b)
        t := scale t step
      half := half >>> 1
      step := mulmod step step p
    s[at0] := scale s[at0] norm
    return s

-- prod_m (1 + c_m (x_m - 1)) over lo <= m < hi, with c_m from Stage A coin
-- c0 + m and x_m the opened column o0 + m.
@[internal] def eqPowers (s : Array Nat) (c0 o0 lo hi : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut a := one
    for i in [0:((hi-lo) &&& 7)] do
      a := mul a (one + mul s[C.pub pCoins + c0 + lo + i] (sub s[C.opens o0 + lo + i] one))
    return a

-- Fold and term rows of both query rounds.
@[internal] def airQuery (input : Array Nat) (total0 mode : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let alpha := s[C.alpha]
    let mut g := 0
    for i in [0:4] do
      let x := s[C.opens 48 + i]
      g := mul g alpha + sub s[C.opens 49 + i] (mul x x)
    g := mul g alpha + sub (mul s[C.opens 48] s[C.opens 64]) one
    let mut total ← close total0 g (s[C.sel 8]+s[C.sel 9]) alpha 5
    let value := triple s[C.opens 53] s[C.opens 54] s[C.opens 55]
    for i in [0:32] do
      s[C.leaf i] := s[C.opens i]
    for _ in [0:1] do
      s ← foldStage s (C.leaf 0) 0 16 0xfffffffefffc0001 0xf7ffffff08000001
    let f0 := s[C.leaf 0]
    for i in [0:16] do
      s[C.leaf i] := triple s[C.opens (3*i)] s[C.opens (3*i+1)] s[C.opens (3*i+2)]
    for _ in [0:1] do
      s ← foldStage s (C.leaf 0) 5 8 0x1000000000 0xefffffff10000001
    let f1 := s[C.leaf 0]
    total := mul total alpha + mul s[C.sel 8] (sub value f0) + mul s[C.sel 9] (sub value f1)
    g := 0
    for m in [0:14] do
      let x := s[C.opens m]
      let x2 := times x x
      g := times g alpha + sub s[C.opens 1 + m] (choose (wlt m 2) (times x2 x2) x2)
    -- d (d-1) (d-2) (d-3) = e (e+2) with e = d^2 - 3 d.
    let mut top := 0
    for i in [0:32] do
      let d := s[C.opens 15 + i]
      let e := sub (times d d) (3*d)
      g := times g alpha + times e (e+2*one)
      if i > 15 then
        top := top + scale d (1 <<< (2*i-32))
    g := mul g alpha + sub (mul s[C.opens 47] (sub top (ofBase 0xffffffff))) one
    let ta := triple s[C.opens 48] s[C.opens 49] s[C.opens 50]
    let tb := triple s[C.opens 51] s[C.opens 52] s[C.opens 53]
    g := mul g alpha + sub (triple s[C.opens 54] s[C.opens 55] s[C.opens 56]) (mul ta tb)
    total ← close total g (s[C.sel 10]+s[C.sel 11]) alpha 48
    let a0 ← eqPowers s 5 3 0 6
    let b0 ← eqPowers s 5 3 6 (11+mode)
    let a1 ← eqPowers s 9 2 0 6
    let b1 ← eqPowers s 9 2 6 (7+mode)
    g := mul s[C.sel 10] (sub ta a0) + mul s[C.sel 11] (sub ta a1)
    total := mul total alpha + g
    g := mul s[C.sel 10] (sub tb b0) + mul s[C.sel 11] (sub tb b1)
    s[C.st 16] := mul total alpha + g
    return s

-- Sums of eq(point, y) over the low j row bits by residue x: mod 3 at
-- 3 j + x, mod 2 at 36 + 3 j + x.
def residues (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let r0 := s[C.point 0]
    s[C.tab 0] := one
    s[C.tab 1] := 0
    s[C.tab 2] := 0
    s[C.tab 36] := one
    s[C.tab 37] := 0
    s[C.tab 38] := 0
    for j in [0:11] do
      let r := s[C.point j]
      for x in [0:3] do
        let stay := s[C.tab (3*j + x)]
        s[C.tab (3*j + 3 + x)] := stay + mul r (sub s[C.tab (3*j + (x+2-(j &&& 1)) % 3)] stay)
      s[C.tab (39 + 3*j)] := sub one r0
      s[C.tab (40 + 3*j)] := r0
      s[C.tab (41 + 3*j)] := 0
    return s

-- Sums of eq(point, y) over rows y < x by residue of y mod m, then
-- eq(point, x) itself.
@[internal] def prefixSums (s : Array Nat) (x m : Nat) : Pure (Nat × Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut a := 0
    let mut b := 0
    let mut c := 0
    let mut fixed := one
    for jj in [0:11] do
      let j := 10 - jj
      let hit := times fixed s[C.point j]
      let miss := sub fixed hit
      fixed := miss
      if (x >>> j) &&& 1 == 1 then
        fixed := hit
        -- The low part of y is congruent to its residue minus the high part.
        let high := (m-1)*((x >>> (j+1)) <<< (j+1))
        let at0 := 36*(3-m) + 3*j
        a := a + times miss s[C.tab (at0 + high % m)]
        b := b + times miss s[C.tab (at0 + (high+1) % m)]
        c := c + times miss s[C.tab (at0 + (high+2) % m)]
    return (a,b,c,scale fixed 1)

-- The twelve selectors: P0, P1, P2, T, C, C0, C1, N1, FQ0, FQ1, TQ0, TQ1.
-- The first eight are differences of prefix sums at the last row of the
-- transcript, of the round-zero chains and of all permutations. The last
-- four split the rows of the two query rounds by parity.
def selectors (input : Array Nat) (mode : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← residues s mode
    let rows := choose mode 0x7d87ba7927914f119a 0x7cb7a977d77c4ac13a
    for i in [0:6] do
      let (a,b,c,e) ← prefixSums s ((rows >>> (12*i)) &&& 2047) (3 - i/3)
      s[C.pre (4*i)] := a
      s[C.pre (4*i+1)] := b
      s[C.pre (4*i+2)] := c
      s[C.pre (4*i+3)] := e
    let last := s[C.pre 10]+s[C.pre 11]
    s[C.sel 0] := s[C.pre 8]
    s[C.sel 1] := s[C.pre 9]
    s[C.sel 2] := last
    s[C.sel 3] := s[C.pre 2]
    s[C.sel 4] := sub s[C.pre 10] (s[C.pre 2]+s[C.pre 3])
    s[C.sel 5] := sub (s[C.pre 6]+s[C.pre 7]) (s[C.pre 2]+s[C.pre 3])
    s[C.sel 6] := sub last (s[C.pre 6]+s[C.pre 7])
    s[C.sel 7] := sub s[C.pre 10] s[C.pre 6]
    for i in [0:2] do
      s[C.sel (8+i)] := sub s[C.pre (17+4*i-mode)] s[C.pre (13+4*i-mode)]
      s[C.sel (10+i)] := sub s[C.pre (16+4*i+mode)] s[C.pre (12+4*i+mode)]
    return s

-- The fields of c which the constraints read.
@[internal] def airFields (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    -- Everything up to the openings, four words a turn.
    for i in [0:49] do
      let k := 4*i
      s[C.ok + 0 + (k &&& 255)] := c[C.ok + 0 + (k &&& 255)]
      s[C.ok + 1 + (k &&& 255)] := c[C.ok + 1 + (k &&& 255)]
      s[C.ok + 2 + (k &&& 255)] := c[C.ok + 2 + (k &&& 255)]
      s[C.ok + 3 + (k &&& 255)] := c[C.ok + 3 + (k &&& 255)]
    return s

-- Evaluate the batched constraints at the zerocheck point and compare them
-- with the claim of the sumcheck. Runs on a private array of the layout C,
-- with the fields it needs copied from c, and leaves the verdict in ok.
@[internal] def airCheck (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← airFields s c
    let mode := s[C.mode]
    for _ in [0:1] do
      s ← selectors s mode
    s ← airPerm s mode
    let b ← airChain s s[C.st 16] mode
    for _ in [0:1] do
      s ← airQuery s b mode
    s[C.ok] := s[C.ok] &&& weq (scale s[C.st 16] 1) (scale s[C.claim] 1)
    return s

end StageB.Air
