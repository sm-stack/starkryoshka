import Queries
import Remote
open Tarn.Surface StageB
open scoped Tarn.Surface.WordOps
open Tarn (wlt weq)
set_option maxRecDepth 32000

-- Arrays returned by a frame are rebound inside a loop of one turn, which
-- keeps their literal length known to the later frames.
def verify : Pure (List Nat) := Pure.withCall <| tarn_do
  require! (← Pure.callValue) == 0
  -- verify(bytes) with one canonical dynamic tail: mode, key, output, proof.
  require! loadWord 0 >>> 224 == 0x8e760afe
  require! loadWord 4 == 32
  let length := loadWord 36
  require! length <= 65536
  let len := length+68
  let padding := (32-(length &&& 31)) &&& 31
  require! len+padding == (← Pure.calldataLength)
  require! loadWord len == 0
  require! loadWord 68 < 2
  unchecked do
    let mut c := C.zeros
    for _ in [0:1] do
      c ← publics c (loadWord 68)
    let fine ← admissible c
    require! fine == 1
    for _ in [0:1] do
      c ← deep0 c
    for _ in [0:1] do
      c ← reduceRows c c[C.h]
    c ← airStage c
    c ← claimStage c
    let mut s := S.zeros
    for _ in [0:1] do
      s ← opening s c
    require! s[S.ok] == 1
    for _ in [0:1] do
      s ← sumcheck s 0 5
    for _ in [0:1] do
      s ← round1 s
    for _ in [0:1] do
      s ← weights s 0
    for _ in [0:1] do
      s ← sampleQueries s 0
    for _ in [0:1] do
      s ← leaves0 s s[S.cursor]
    let start := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s 0 start
    require! s[S.ok] == 1
    require! s[S.nodes 0] == loadWord proofAt
    for _ in [0:1] do
      s ← combine s
    for _ in [0:1] do
      s ← sumcheck s 5 10
    let final := s[S.cursor]
    for _ in [0:1] do
      s ← terminal s final
    for _ in [0:1] do
      s ← sampleQueries s 1
    for _ in [0:1] do
      s ← weights s 5
    for _ in [0:1] do
      s ← leaves1 s s[S.cursor]
    let start1 := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s 1 start1
    require! s[S.ok] == 1
    require! s[S.nodes 0] == s[S.root1]
    require! s[S.cursor] == len
    -- The final polynomial and the challenges for Final and the functional.
    let mut t := P.zeros
    for _ in [0:1] do
      t ← load t final
    require! clean t[P.value] == 1
    for j in [0:14] do
      t[P.xs0 j] := s[S.xs j]
    for j in [0:10] do
      t[P.xs1 j] := s[S.pts j]
      t[P.val1 j] := s[S.val j]
    for k in [0:4] do
      t[P.z0 k] := c[C.z0 k]
      t[P.z1 k] := s[S.z1 k]
      t[P.y1v k] := s[S.y1v k]
    t[P.count] := s[S.count]
    t[P.gamma] := s[S.gamma]
    t[P.slot] := s[S.slot]
    t[P.mode] := c[C.mode]
    t[P.delta] := c[C.delta]
    for i in [0:11] do
      t[P.point i] := c[C.point i]
    -- The last turn runs three words into the coins, which follow.
    for i in [0:18] do
      let k := 4*i
      t[P.pub 0 + (k &&& 127)] := c[C.pub 0 + (k &&& 127)]
      t[P.pub 1 + (k &&& 127)] := c[C.pub 1 + (k &&& 127)]
      t[P.pub 2 + (k &&& 127)] := c[C.pub 2 + (k &&& 127)]
      t[P.pub 3 + (k &&& 127)] := c[C.pub 3 + (k &&& 127)]
    for i in [0:10] do
      t[P.coins i] := s[S.coins i]
    t ← finalStage t
    require! t[P.ok] == 1
    t ← functionalStage t
    require! scale (sub s[S.claim] t[P.rest]) 1 == scale t[P.value] 1
    return [1 + ((← anchor) &&& 0)]
