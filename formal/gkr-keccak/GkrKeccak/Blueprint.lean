import Std

namespace GkrKeccak

abbrev W := BitVec 64
abbrev Table := Nat → W

structure Slice where
  cell : Nat
  src : Nat
  dst : Nat
  len : Nat
  deriving DecidableEq

inductive Constraint where
  | copy (a b : Nat)
  | xor (out a b c : Nat)
  | constPin (i : Nat) (value : W)
  | publicPin (i j : Nat)
  | broadcast (i : Nat)
  | pack (out : Nat) (parts : List Slice) (literal : W)
  | extract (out cell bit : Nat)
  | mux (base : Nat)
  | delta (cell a b : Nat)
  | select (delta a out : Nat)
  | add64 (base : Nat)
  deriving DecidableEq

def broadcast (b : Bool) : W := if b then -1 else 0

def pack (t : Table) (parts : List Slice) (literal : W) : W :=
  parts.foldl (fun acc p =>
    acc ^^^ (((t p.cell >>> p.src) &&& ((-1 : W) >>> (64 - p.len))) <<< p.dst)) literal

def Adder (a b out cin cout : W) : Prop :=
  out = a ^^^ b ^^^ cin ∧
  cout = (a &&& b) ^^^ (cin &&& a) ^^^ (cin &&& b) ∧
  cin = cout <<< 1 ∧ cout.getLsbD 63 = false

/-- Row products are inlined here. Delta lanes 1 and 2 share lane 0 of their block. -/
def Holds (t pub : Table) : Constraint → Prop
  | .copy a b => t a = t b
  | .xor o a b c => t o = t a ^^^ t b ^^^ t c
  | .constPin i v => t i = v
  | .publicPin i j => t i = pub j
  | .broadcast i => t i = broadcast ((t i).getLsbD 0)
  | .pack o ps v => t o = pack t ps v
  | .extract o j bit => t o = broadcast ((t j).getLsbD bit)
  | .mux i => t (i+3) = t (i+1) ^^^ (t i &&& t (i+1)) ^^^ (t i &&& t (i+2))
  | .delta i a b => t i = t a ^^^ t b
  | .select i a o => t o = t a ^^^ (t (i / 4 * 4) &&& t i)
  | .add64 i => Adder (t i) (t (i+1)) (t (i+2)) (t (i+3)) (t (i+4))

def Satisfies (t pub : Table) (cs : List Constraint) : Prop := ∀ c ∈ cs, Holds t pub c

end GkrKeccak
