import Refine.AirW

/-!
# `airChain` over words (Phase B7c, Leg C, Mathlib-free)

`chainW`: the value `airChain` returns, as Horner folds `hW` of explicit
entry lists. Every loop becomes a fold over `List.range` (`forIn_hW`).
-/

namespace Refine.AirW

open Tarn Tarn.Surface Refine.Exec

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

/-- Horner fold of entries in push order. -/
def hW (g a : Nat) (L : List Nat) : Nat := L.foldl (fun g e => wadd (StageB.times g a) e) g

theorem hW_append (g a : Nat) (L M : List Nat) : hW g a (L ++ M) = hW (hW g a L) a M := by
  unfold hW; rw [List.foldl_append]

theorem hW_cons (g a e : Nat) (L : List Nat) : hW g a (e :: L) = hW (wadd (StageB.times g a) e) a L := by
  unfold hW; rw [List.foldl_cons]

theorem hW_nil (g a : Nat) : hW g a [] = g := by unfold hW; rw [List.foldl_nil]

theorem hW_range_succ (g a : Nat) (E : Nat → Nat) (n : Nat) :
    hW g a ((List.range (n + 1)).map E) = wadd (StageB.times (hW g a ((List.range n).map E)) a) (E n) := by
  rw [List.range_succ, List.map_append, hW_append, List.map_cons, List.map_nil, hW_cons, hW_nil]

/-- A loop over `[a:b]` whose turns push `E i`. -/
theorem forIn_hW {a b g0 A t : Nat} {f : Nat → Nat → StdDo.Action (ForInStep Nat)} {cd : Call}
    (E : Nat → Nat)
    (hf : ∀ i g, i < b - a → StdDo.run (f (a + i) g) cd = .ok (.yield (wadd (StageB.times g A) (E i))))
    (e : StdDo.run (forIn [a:b] g0 f) cd = .ok t) : t = hW g0 A ((List.range (b - a)).map E) := by
  refine forIn_inv (fun i g => g = hW g0 A ((List.range i).map E)) rfl ?_ e
  intro i g q hi h1 hq
  rw [hf i g hi] at hq
  injection hq with hq
  exact ⟨_, hq.symm, by rw [h1, hW_range_succ]⟩

theorem forIn_hW0 {n g0 A t : Nat} {f : Nat → Nat → StdDo.Action (ForInStep Nat)} {cd : Call}
    (E : Nat → Nat)
    (hf : ∀ i g, i < n → StdDo.run (f i g) cd = .ok (.yield (wadd (StageB.times g A) (E i))))
    (e : StdDo.run (forIn [:n] g0 f) cd = .ok t) : t = hW g0 A ((List.range n).map E) := by
  refine forIn_inv0 (fun i g => g = hW g0 A ((List.range i).map E)) rfl ?_ e
  intro i g q hi h1 hq
  rw [hf i g hi] at hq
  injection hq with hq
  exact ⟨_, hq.symm, by rw [h1, hW_range_succ]⟩

/-! ### The entries of `airChain` -/

section
variable (s : Array Nat)

/-- Opening `j`. -/
abbrev o (j : Nat) : Nat := s[204 + j]!

def feW : Nat := StageB.sub StageB.one (wadd (o s 53) (o s 58))

/-- The node offset of the fourth child lane. -/
def nodeW : Nat := 18712979490811954324490457964410290456696297310983020258571002576896

def childW (l : Nat) : Nat :=
  let c0 := o s (64 + l)
  let c1 := o s (68 + l)
  let c2 := o s (72 + l)
  let c3 := wadd (o s (76 + l)) (wmul (wdiv l 3) nodeW)
  wadd (wadd (wadd c0 (StageB.times (o s 59) (StageB.sub c1 c0))) (StageB.times (o s 60) (StageB.sub c2 c0)))
    (StageB.times (StageB.times (o s 59) (o s 60)) (StageB.sub (wadd c0 c3) (wadd c1 c2)))

/-- Chain flags and routing. -/
def L4W : List Nat :=
  (List.range 4).map (fun i => let x := o s (if i = 0 then 53 else 57 + i); StageB.sub (StageB.times x x) x) ++
  [StageB.times (o s 53) (o s 58), StageB.times (StageB.sub StageB.one (o s 53)) (o s 49),
    StageB.times (feW s) (o s 50), StageB.times (feW s) (o s 48)] ++
  (List.range 4).map (fun i => StageB.times (o s 53) (StageB.sub (o s (64 + (12 + i))) (o s (32 + (12 + i))))) ++
  (List.range 4).map (fun l => StageB.times (o s 58)
    (StageB.sub (wadd (o s (32 + l)) (o s (54 + l))) (childW s l)))

/-- A root boundary. -/
def L5W (r : Nat) : List Nat :=
  (List.range 4).map (fun l => StageB.times (feW s)
    (StageB.sub (wadd (o s (32 + l)) (o s (54 + l))) s[127 + (4 * r + l)]!))

/-- The selector sums after the root boundaries. -/
def totW (input : Nat) : Nat → Nat
  | 0 => StageB.Air.dot2 input (powA s 16) (wadd s[322]! s[323]!) (hW 0 s[102]! (L4W s))
  | r + 1 => StageB.Air.dot2 (totW input r) (powA s 4) s[322 + r]! (hW 0 s[102]! (L5W s r))

/-- The first transition entry. -/
def E0W : Nat :=
  StageB.sub (StageB.times s[321]! (StageB.wsub (wadd (o s 85) (o s 53)) (wadd (o s 49) (wmul 2 (feW s)))))
    (StageB.times s[324]! (feW s))

/-- The other transitions. -/
def L7W (mode : Nat) : List Nat :=
  let sc := s[321]!
  let fe := feW s
  let pw2 := StageB.times (o s 52) (o s 52)
  let step := StageB.times (StageB.times (o s 51) (wadd StageB.one (StageB.times (o s 59) (StageB.sub (o s 52) StageB.one))))
    (wadd StageB.one (StageB.times (o s 60) (StageB.sub pw2 StageB.one)))
  [StageB.times sc (StageB.wsub (wadd (o s 86) (o s 58)) (wadd (o s 50) (wmul (wadd 11 mode) fe))),
    StageB.times (StageB.times sc (o s 58)) (StageB.sub (o s 48) (wadd (wadd (wmul 4 (o s 84)) (o s 59)) (wmul 2 (o s 60)))),
    StageB.times (StageB.times sc (o s 53)) (StageB.sub (o s 84) (o s 48)),
    StageB.times sc (StageB.wsub (o s 87) (wadd (wadd (StageB.times (o s 53) (o s 51)) (StageB.times (o s 58) step)) (wmul 7 fe))),
    StageB.sub (StageB.times sc (StageB.wsub (o s 88) (wadd (wadd (StageB.times (o s 53) (o s 52))
        (StageB.times (o s 58) (StageB.times pw2 pw2))) (StageB.times1 fe (keyW (wadd 170 (wmul 6 mode)))))))
      (StageB.times1 (StageB.times s[324]! fe) (keyW (wadd 171 (wmul 6 mode)))),
    StageB.times (StageB.times sc fe) (StageB.sub (o s 76) (StageB.ofBase 5495870689179074561))] ++
  (List.range 3).map (fun i => StageB.times (StageB.times sc fe) (o s (64 + (13 + i))))

/-- **The value of `airChain`.** -/
def chainW (input mode : Nat) : Nat :=
  wadd (StageB.times (totW s input 2) (powA s 10)) (hW (E0W s) s[102]! (L7W s mode))

end

theorem choose_weq0 (i a b : Nat) : choose (weq i 0) a b = if i = 0 then a else b := by
  unfold choose weq; by_cases h : i = 0 <;> simp [h]

theorem roots_lit (i : Nat) (h : i < 1000) : StageB.C.roots i = 127 + i := wadd_small (by omega)
theorem sel_lit (i : Nat) (h : i < 1000) : StageB.C.sel i = 317 + i := wadd_small (by omega)

theorem opens_add (k i : Nat) (h : k + i < 1000) : wadd (StageB.C.opens k) i = 204 + k + i := by
  rw [opens_lit k (by omega)]; exact wadd_small (by omega)

theorem airChain_word {s : Array Nat} {input mode b : Nat} {cd : Call}
    (e : StageB.Air.airChain s input mode cd = .ok b) : b = chainW s input mode := by
  unfold StageB.Air.airChain at e
  obtain ⟨g1, h1, e⟩ := run_bind_ok e
  obtain ⟨g2, h2, e⟩ := run_bind_ok e
  obtain ⟨g3, h3, e⟩ := run_bind_ok e
  obtain ⟨t0, ht0, e⟩ := run_bind_ok e
  obtain ⟨p, hp, e⟩ := run_bind_ok e
  obtain ⟨w0, hw0, e⟩ := run_bind_ok e
  obtain ⟨w1, hw1, e⟩ := run_bind_ok e
  obtain ⟨g4, h4, e⟩ := run_bind_ok e
  obtain ⟨pw, hpw, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  have al : StdDo.uncheckedRead s StageB.C.alpha = s[102]! := rfl
  have q1 := forIn_hW0 (A := s[102]!)
    (fun i => let x := o s (if i = 0 then 53 else 57 + i); StageB.sub (StageB.times x x) x) (fun i g hi => by
      dsimp only
      rw [run_pure]
      simp only [read_eq, show StageB.C.alpha = 102 from rfl, choose_weq0, StageB.Air.mul]
      by_cases h : i = 0
      · subst h; simp only [if_pos, opens_lit 53 (by decide)]
      · simp (disch := omega) only [if_neg h, opens_add]
        simp +arith only [o]) h1
  have q2 := forIn_hW (a := 12) (b := 16) (A := s[102]!)
    (fun i => StageB.times (o s 53) (StageB.sub (o s (64 + (12 + i))) (o s (32 + (12 + i))))) (fun i g hi => by
      dsimp only
      rw [run_pure]
      simp (disch := omega) only [read_eq, show StageB.C.alpha = 102 from rfl, opens_add, opens_lit 53 (by decide)]
      simp +arith only [o]) h2
  have q3 := forIn_hW0 (A := s[102]!)
    (fun l => StageB.times (o s 58) (StageB.sub (wadd (o s (32 + l)) (o s (54 + l))) (childW s l))) (fun l g hl => by
      dsimp only
      rw [run_pure]
      simp (disch := omega) only [read_eq, show StageB.C.alpha = 102 from rfl, opens_add, opens_lit 53 (by decide),
        opens_lit 58 (by decide), opens_lit 59 (by decide), opens_lit 60 (by decide), StageB.Air.mul]
      simp +arith only [o, childW, nodeW]) h3
  have q0 := close_word ht0
  have qp := forIn_inv0 (fun r (st : Nat × Nat) => st.2 = totW s input r) (by
      show t0 = _
      rw [q0, q3, q2, q1]
      simp only [totW, L4W, hW_append, hW_cons, hW_nil, read_eq, sel_lit 5 (by decide), sel_lit 6 (by decide),
        show StageB.C.alpha = 102 from rfl, powA, StageB.Air.mul, o, feW, opens_lit 48 (by decide),
        opens_lit 49 (by decide), opens_lit 50 (by decide), opens_lit 53 (by decide), opens_lit 58 (by decide),
        Nat.reduceAdd, Nat.reduceSub]) ?_ hp
  rotate_left
  · intro r st q hr h1 hq
    obtain ⟨gi, hgi, hq⟩ := run_bind_ok hq
    obtain ⟨tt, htt, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    have qi := forIn_hW0 (A := s[102]!) (fun l => StageB.times (feW s)
        (StageB.sub (wadd (o s (32 + l)) (o s (54 + l))) s[127 + (4 * r + l)]!)) (fun l g hl => by
      dsimp only
      rw [run_pure]
      have w4 : wmul 4 r = 4 * r := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
      simp (disch := omega) only [read_eq, show StageB.C.alpha = 102 from rfl, opens_add, opens_lit 53 (by decide),
        opens_lit 58 (by decide), StageB.Air.mul, w4, wadd_small (a := 4 * r) (b := l) (by omega), roots_lit]
      simp +arith only [o, feW]) hgi
    have qt := close_word htt
    refine ⟨_, hq.symm, ?_⟩
    show tt = totW s input (r + 1)
    have hs5 : StageB.C.sel (wadd 5 r) = 322 + r := by
      rw [wadd_small (by omega), sel_lit _ (by omega)]; omega
    rw [qt, qi, h1]
    simp only [totW, L5W, read_eq, hs5, show StageB.C.alpha = 102 from rfl, powA]
  have k0 := key16_ok hw0
  have k1 := key16_ok hw1
  have q4 := forIn_hW (a := 13) (b := 16) (A := s[102]!)
    (fun i => StageB.times (StageB.times s[321]! (feW s)) (o s (64 + (13 + i)))) (fun i g hi => by
      dsimp only
      rw [run_pure]
      simp (disch := omega) only [read_eq, show StageB.C.alpha = 102 from rfl, opens_add, opens_lit 53 (by decide),
        opens_lit 58 (by decide), StageB.Air.mul, sel_lit 4 (by decide)]
      simp +arith only [o, feW]) h4
  have qpw := powN_word hpw
  rw [← e, qpw, q4, qp, k0, k1]
  unfold chainW L7W E0W
  simp only [hW_append, hW_cons, hW_nil, read_eq, show StageB.C.alpha = 102 from rfl, powA, StageB.Air.mul,
    StageB.Air.scale, o, feW, sel_lit 4 (by decide), sel_lit 7 (by decide), opens_lit 48 (by decide),
    opens_lit 49 (by decide), opens_lit 50 (by decide), opens_lit 51 (by decide), opens_lit 52 (by decide),
    opens_lit 53 (by decide), opens_lit 58 (by decide), opens_lit 59 (by decide), opens_lit 60 (by decide),
    opens_lit 76 (by decide), opens_lit 84 (by decide), opens_lit 85 (by decide), opens_lit 86 (by decide),
    opens_lit 87 (by decide), opens_lit 88 (by decide), Nat.reduceAdd, Nat.reduceSub]

end Refine.AirW
