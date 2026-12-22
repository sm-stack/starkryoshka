import Tarn.Prelude
import Tarn.Precompiles
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero wmod)
set_option maxRecDepth 32000

namespace StageB

-- The facade supplies mode, key, output, proof and the authenticated map.
-- All cursor movement is forward. Even with no deduplication, the two
-- openings consume at most 18*(384+25*32) + 15*(768+23*32) bytes.
-- CALLDATALOAD zero extension cannot validate a truncated packet because
-- the final cursor must equal the start of the fixed-length map.
abbrev proofAt : Nat := 164
abbrev p : Nat := 0x600000000000000000000000000000000000000000000001
abbrev half : Nat := 0x300000000000000000000000000000000000000000000001
abbrev mask : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffff

-- Register layout through lanes matches the affine map compiler.
-- Only the first 296 words are handed to the projection.
buffer! S [
  zero : 1, unit : 1, point : 17, coins : 9, poly : 256, mix : 4, lanes : 8,
  ok : 1, h : 1, claim : 1, cursor : 1, beta : 1, gamma : 1, nextRoot : 1, lastCoeff : 1,
  rows : 17, draw : 18, sorted : 18, count : 1, nodes : 18, idx : 18,
  xs : 19, ys : 19, leaf : 32
]

-- WordOps denotes EVM lanes. Field products always use MULMOD. A sum
-- or difference of canonical residues with one extra p fits in 193 bits.
def mul (a b : Nat) := mulmod a b p
def add (a b : Nat) := Tarn.waddmod a b p
def sub (a b : Nat) := wmod (p+a-b) p
def lerp (a b r : Nat) := add a (mul r (p+b-a))
def field [CallCtx] (pos : Nat) := loadWord pos >>> 64
def sample (digest : Nat) := (digest >>> 64) &&& mask

-- Draw frame, with label encoded as its big-endian length and ASCII.
-- The final three parts are u32 round, index and retry.
def drawHash (state label round index retry : Nat) : Pure Nat := tarn_do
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
        digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,21,11),(tail,8,24)]
  return digest

def squareN (x n : Nat) : Pure Nat := tarn_do
  let mut y := x
  for _ in [0:n] do
    y := mul y y
  return y

-- Retry against the original state, advancing only on acceptance.
def challenge (state label round : Nat) : Pure Nat := tarn_do
  let mut h := 0
  let mut found := 0
  for retry in [0:4294967296] do
    h ← drawHash state label round 0 retry
    let x := sample h
    if x < p then
      found := 1
      if label == 0x036f6f64 then
        -- OOD excludes the degree subgroup and the shifted next domain.
        let y ← squareN x 13
        let z ← squareN y 15
        found := wiszero (weq y 1 ||| weq z 0x3dc564bd93a605733433eaaabefbb56c7054ccc3b348b85d)
      if found == 1 then break
  require! found == 1
  return h

end StageB
