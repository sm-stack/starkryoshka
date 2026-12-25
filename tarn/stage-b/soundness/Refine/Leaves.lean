import Refine.Exec
import Queries

/-!
# Opened leaves, raw (Phase B7b, Mathlib-free)

`foldRow` and `fold1` are exact sums of products under word bounds
(`rsum`), and `leaves0`/`leaves1` store, for each distinct index, the leaf
hash, the domain point and the folded leaf, then move the cursor by one
leaf per index.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- `∑_{q<n} f q * g q`. -/
def rsum (f g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rsum f g n + f n * g n

/-- Or of `f 0, …, f (n-1)`. -/
def orF (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wor (orF f n) (f n)

theorem rsum_le {f g : Nat → Nat} {B : Nat} : ∀ n, (∀ q, q < n → f q * g q ≤ B) → rsum f g n ≤ n * B
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := rsum_le n (fun q hq => h q (by omega))
    have := h n (by omega)
    simp only [rsum, Nat.succ_mul]; omega

theorem rsum_succ (f g : Nat → Nat) (n : Nat) : rsum f g (n + 1) = rsum f g n + f n * g n := rfl

theorem orF_succ (f : Nat → Nat) (n : Nat) : orF f (n + 1) = wor (orF f n) (f n) := rfl

/-- The four 64-bit limbs of a word, top first. -/
def lw (w : Nat) : Nat → Nat
  | 0 => wshr 192 w
  | 1 => wand (wshr 128 w) StageB.lane
  | 2 => wand (wshr 64 w) StageB.lane
  | _ => wand w StageB.lane

theorem lw_lt (w t : Nat) (hw : w < 2 ^ 256) : lw w t < 2 ^ 64 := by
  have hl : ∀ x, wand x StageB.lane < 2 ^ 64 := fun x =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  match t with
  | 0 => show wshr 192 w < 2 ^ 64; unfold wshr; rw [if_t (by decide)]; omega
  | 1 => exact hl _
  | 2 => exact hl _
  | _ + 3 => exact hl _

/-- Limb `q` of a round-zero leaf at `pos`: 32 base elements of 8 bytes. -/
def limb8 (cd : Call) (pos q : Nat) : Nat := lw (cd (pos + 32 * (q / 4))) (q % 4)

theorem limb8_at (cd : Call) (pos i t : Nat) (ht : t < 4) :
    limb8 cd pos (4 * i + t) = lw (cd (pos + 32 * i)) t := by
  unfold limb8; rw [show (4 * i + t) / 4 = i by omega, show (4 * i + t) % 4 = t by omega]

theorem limb8_at0 (cd : Call) (pos i : Nat) : limb8 cd pos (4 * i) = lw (cd (pos + 32 * i)) 0 := by
  have := limb8_at cd pos i 0 (by decide); rwa [Nat.add_zero] at this

theorem step4 {U a0 a1 a2 a3 w0 w1 w2 w3 : Nat} (h : U + a0 * w0 + a1 * w1 + a2 * w2 + a3 * w3 < 2 ^ 256) :
    wadd (wadd (wadd (wadd U (wmul a0 w0)) (wmul a1 w1)) (wmul a2 w2)) (wmul a3 w3) =
      U + a0 * w0 + a1 * w1 + a2 * w2 + a3 * w3 := by
  unfold wadd wmul
  rw [Nat.mod_eq_of_lt (show a0 * w0 < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show U + a0 * w0 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show a1 * w1 < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show U + a0 * w0 + a1 * w1 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show a2 * w2 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show U + a0 * w0 + a1 * w1 + a2 * w2 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show a3 * w3 < 2 ^ 256 by omega), Nat.mod_eq_of_lt h]

theorem rsum4 (f g : Nat → Nat) (i : Nat) : rsum f g (4 * (i + 1)) =
    rsum f g (4 * i) + f (4 * i) * g (4 * i) + f (4 * i + 1) * g (4 * i + 1) + f (4 * i + 2) * g (4 * i + 2) +
      f (4 * i + 3) * g (4 * i + 3) := by
  rw [show 4 * (i + 1) = 4 * i + 3 + 1 by omega, rsum_succ, show 4 * i + 3 = 4 * i + 2 + 1 by omega, rsum_succ,
    show 4 * i + 2 = 4 * i + 1 + 1 by omega, rsum_succ, rsum_succ]

theorem wadd_mul {u a w : Nat} (h : u + a * w < 2 ^ 256) : wadd u (wmul a w) = u + a * w := by
  unfold wadd wmul
  rw [Nat.mod_eq_of_lt (show a * w < 2 ^ 256 by omega), Nat.mod_eq_of_lt h]

/-- The folded row as `foldRow` returns it, and its canonicity carries. -/
def rowU (s : Array Nat) (cd : Call) (pos : Nat) : Nat := rsum (limb8 cd pos) (fun q => s[306 + q]!) 32
def rowV (s : Array Nat) (cd : Call) (pos : Nat) : Nat := rsum (limb8 cd pos) (fun q => s[338 + q]!) 32
def rowAcc (cd : Call) (pos : Nat) : Nat := orF (fun i => StageB.spill (cd (pos + 32 * i))) 8
def rowVal (s : Array Nat) (cd : Call) (pos : Nat) : Nat :=
  StageB.join (wmod (StageB.limb0 (rowU s cd pos)) StageB.p)
    (wmod (StageB.limb1 (rowU s cd pos) (rowV s cd pos)) StageB.p) (wmod (StageB.limb2 (rowV s cd pos)) StageB.p)

theorem prod_le {a w : Nat} (ha : a < 2 ^ 64) (hw : w < 2 ^ 186) : a * w ≤ 2 ^ 250 := by
  have := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hw)
  rw [← Nat.pow_add] at this; exact this

theorem foldRow_spec {s : Array Nat} {pos : Nat} {cd : Call} {r : Nat × Nat}
    (hpos : pos + 256 < 2 ^ 200) (hwt : ∀ q, q < 64 → s[306 + q]! < 2 ^ 186)
    (e : StageB.foldRow s pos cd = .ok r) :
    s.size = 370 ∧ r = (rowVal s cd pos, rowAcc cd pos) := by
  unfold StageB.foldRow at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  have ef := run_pure_ok e1
  clear e e0 e1
  subst ef
  refine ⟨hsz, ?_⟩
  have hlim : ∀ i q, q < 4 * i → limb8 cd pos q < 2 ^ 64 := fun i q _ => lw_lt _ _ (Call.word_lt _ _)
  have L := forIn_inv0 (fun i st => st.1 = rsum (limb8 cd pos) (fun q => s[306 + q]!) (4 * i) ∧
      st.2.1 = rsum (limb8 cd pos) (fun q => s[338 + q]!) (4 * i) ∧
      st.2.2 = orF (fun i => StageB.spill (cd (pos + 32 * i))) i) ⟨rfl, rfl, rfl⟩ ?_ hx
  · obtain ⟨h1, h2, h3⟩ := L
    show (StageB.join _ _ _, _) = _
    rw [h1, h2, h3]; rfl
  intro i ⟨u, v, acc⟩ r hi ⟨g1, g2, g3⟩ hr
  have hr := run_pure_ok hr
  subst hr
  simp only at g1 g2 g3
  subst g1 g2 g3
  have hw : Tarn.wadd pos (Tarn.wmul 32 i) = pos + 32 * i := by
    unfold Tarn.wmul; rw [Nat.mod_eq_of_lt (by omega)]; exact wadd_small (by omega)
  have hk : ∀ t, t < 4 → wand (wadd (wmul 4 i) t) 31 = 4 * i + t := by
    intro t ht
    unfold wmul; rw [Nat.mod_eq_of_lt (by omega), wadd_small (by omega)]
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have hk0 : wand (wmul 4 i) 31 = 4 * i := by
    have := hk 0 (by decide); rwa [show wadd (wmul 4 i) 0 = wmul 4 i from by
      unfold wadd; exact Nat.mod_eq_of_lt (by unfold wmul; exact Nat.mod_lt _ (by decide))] at this
  have wt1 : ∀ m, m < 32 → StageB.S.wt m = 306 + m := fun m hm => wadd_small (by omega)
  have wt2 : ∀ m, m < 32 → StageB.S.wt (wadd 32 m) = 338 + m := fun m hm => by
    rw [show wadd 32 m = 32 + m from wadd_small (by omega)]; exact (wadd_small (by omega)).trans (by omega)
  have bu := rsum_le (f := limb8 cd pos) (g := fun q => s[306 + q]!) (B := 2 ^ 250) (4 * i)
    (fun q hq => prod_le (hlim i q hq) (hwt q (by omega)))
  have bv := rsum_le (f := limb8 cd pos) (g := fun q => s[338 + q]!) (B := 2 ^ 250) (4 * i)
    (fun q hq => prod_le (hlim i q hq) (by have := hwt (32 + q) (by omega); rwa [show 306 + (32 + q) = 338 + q by omega] at this))
  have pr : ∀ t, t < 4 → ∀ m, m < 64 → lw (cd (pos + 32 * i)) t * s[306 + m]! ≤ 2 ^ 250 :=
    fun t _ m hm => prod_le (lw_lt _ _ (Call.word_lt _ _)) (hwt m hm)
  have p0 := pr 0 (by decide) (4 * i) (by omega); have p1 := pr 1 (by decide) (4 * i + 1) (by omega)
  have p2 := pr 2 (by decide) (4 * i + 2) (by omega); have p3 := pr 3 (by decide) (4 * i + 3) (by omega)
  have q0 := pr 0 (by decide) (32 + 4 * i) (by omega); have q1 := pr 1 (by decide) (32 + (4 * i + 1)) (by omega)
  have q2 := pr 2 (by decide) (32 + (4 * i + 2)) (by omega); have q3 := pr 3 (by decide) (32 + (4 * i + 3)) (by omega)
  simp only [lw, show ∀ m, 306 + (32 + m) = 338 + m from fun m => by omega] at p0 p1 p2 p3 q0 q1 q2 q3
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp only []
  · rw [loadWord_eq, hw, hk0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), read_eq, read_eq, read_eq,
      read_eq, wt1 _ (by omega), wt1 _ (by omega), wt1 _ (by omega), wt1 _ (by omega), step4 (by omega),
      rsum4, limb8_at0, limb8_at _ _ _ 1 (by decide), limb8_at _ _ _ 2 (by decide), limb8_at _ _ _ 3 (by decide)]
    simp only [lw]
  · rw [loadWord_eq, hw, hk0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), read_eq, read_eq, read_eq,
      read_eq, wt2 _ (by omega), wt2 _ (by omega), wt2 _ (by omega), wt2 _ (by omega), step4 (by omega),
      rsum4, limb8_at0, limb8_at _ _ _ 1 (by decide), limb8_at _ _ _ 2 (by decide), limb8_at _ _ _ 3 (by decide)]
    simp only [lw]
  · rw [orF_succ, loadWord_eq, hw]

theorem slot_add (base i : Nat) (h : base + i < 2 ^ 200) : wadd (wadd base 0) i = base + i := by
  rw [wadd_small (a := base) (b := 0) (by omega), Nat.add_zero, wadd_small h]

theorem rsum_congr {f g g' : Nat → Nat} : ∀ n, (∀ q, q < n → g q = g' q) → rsum f g n = rsum f g' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rsum]; rw [rsum_congr n (fun q hq => h q (by omega)), h n (by omega)]

theorem rowVal_congr {s t : Array Nat} (cd : Call) (pos : Nat) (h : ∀ q, q < 64 → s[306 + q]! = t[306 + q]!) :
    rowVal s cd pos = rowVal t cd pos := by
  have hu : rowU s cd pos = rowU t cd pos := rsum_congr 32 (fun q hq => h q (by omega))
  have hv : rowV s cd pos = rowV t cd pos := rsum_congr 32 (fun q hq => by
    have := h (32 + q) (by omega); rwa [show 306 + (32 + q) = 338 + q by omega] at this)
  unfold rowVal; rw [hu, hv]

/-- The hash a domain point is cut from. -/
def ptHash (round index : Nat) (cd : Call) : Nat :=
  keccakOf cd [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631, 5, 27),
    (round, 31, 1), (index, 24, 8)]

theorem point_raw (round index : Nat) (cd : Call) :
    StageB.point round index cd = .ok (wshr 193 (ptHash round index cd)) := by
  unfold StageB.point StdDo.run
  delta StdDo.Action
  simp only [bind, pure, seq_run, ret_run, keccakPacked_run, Except.bind]
  rfl

theorem run_point_ok {round index x : Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.point round index) : StdDo.Action Nat) cd = .ok x) :
    x = wshr 193 (ptHash round index cd) := by
  have e' : StageB.point round index cd = .ok x := e
  rw [point_raw] at e'; injection e'.symm

/-- The leaf hash of a round-zero leaf: frame, index, 256 bytes. -/
def leafHash0 (cd : Call) (index pos : Nat) : Nat :=
  keccakOf cd [(81129638428773781145497452412936, 18, 14), (index, 24, 8), (256, 28, 4),
    (cd pos, 0, 32), (cd (wadd pos 32), 0, 32), (cd (wadd pos 64), 0, 32), (cd (wadd pos 96), 0, 32),
    (cd (wadd pos 128), 0, 32), (cd (wadd pos 160), 0, 32), (cd (wadd pos 192), 0, 32),
    (cd (wadd pos 224), 0, 32)]

/-- The carries of the first `n` leaves. -/
def accs0 (cd : Call) (start n : Nat) : Nat := orF (fun k => rowAcc cd (start + 256 * k)) n

theorem leaves0_spec {s s' : Array Nat} {start : Nat} {cd : Call} (hstart : start + 4096 < 2 ^ 200)
    (hwt : ∀ q, q < 64 → s[306 + q]! < 2 ^ 186)
    (e : StageB.leaves0 s start cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧
      (∀ j, j < wand s[195]! 15 → s'[196 + j]! = leafHash0 cd s[212 + j]! (start + 256 * j) ∧
        s'[228 + j]! = wshr 193 (ptHash 0 s[212 + j]! cd) ∧ s'[244 + j]! = rowVal s cd (start + 256 * j)) ∧
      (∀ i, i < 14 → wand s[179 + i]! 15 < wand s[195]! 15 →
        s'[260 + i]! = wshr 193 (ptHash 0 s[212 + wand s[179 + i]! 15]! cd)) ∧
      s'[98]! = wand s[98]! (wiszero (wand (accs0 cd start (wand s[195]! 15))
        6277101735386680763835789423207666416120802188537744064512)) ∧
      s'[101]! = start + 256 * wand s[195]! 15 ∧
      ∀ k, (k < 98 ∨ k = 99 ∨ k = 100 ∨ (101 < k ∧ k < 196) ∨ (212 ≤ k ∧ k < 228) ∨ 274 ≤ k) →
        s'[k]! = s[k]! := by
  unfold StageB.leaves0 at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  have ef := run_pure_ok e2
  clear e e0 e1 e2
  subst ef
  have hn : wand s[195]! 15 ≤ 15 := Nat.and_le_right
  rw [read_eq, show StageB.S.count = 195 from rfl] at hx
  generalize wand s[195]! 15 = n at hx hn ⊢
  have L := forIn_inv0 (fun j st => st.1.size = 370 ∧ st.2.1 = start + 256 * j ∧
      st.2.2 = accs0 cd start j ∧
      (∀ k, k < j → st.1[196 + k]! = leafHash0 cd s[212 + k]! (start + 256 * k) ∧
        st.1[228 + k]! = wshr 193 (ptHash 0 s[212 + k]! cd) ∧ st.1[244 + k]! = rowVal s cd (start + 256 * k)) ∧
      ∀ k, (k < 196 ∨ (212 ≤ k ∧ k < 228) ∨ 260 ≤ k) → st.1[k]! = s[k]!)
    ⟨hsz, by show start = start + 256 * 0; omega, rfl, fun k h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_ hx
  · obtain ⟨a1, a2, a3, a4, a5⟩ := L
    have L2 := forIn_inv0 (fun i st => st.size = 370 ∧
        (∀ i', i' < i → st[260 + i']! = x.1[228 + wand x.1[179 + i']! 15]!) ∧
        ∀ k, (k < 260 ∨ 274 ≤ k) → st[k]! = x.1[k]!)
      ⟨a1, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_ hy
    · obtain ⟨b1, b2, b3⟩ := L2
      simp only [show StageB.S.ok = 98 from rfl, show StageB.S.cursor = 101 from rfl]
      have fr : ∀ k, k ≠ 98 → k ≠ 101 →
          ((y.set! 98 (wand (StdDo.uncheckedRead y 98) (wiszero (wand x.2.2
            6277101735386680763835789423207666416120802188537744064512)))).set! 101 x.2.1)[k]! =
            y[k]! := fun k k1 k2 => by
        rw [get_set_ne _ _ _ _ (by show 101 ≠ k; omega), get_set_ne _ _ _ _ (by show 98 ≠ k; omega)]
      refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Exec.size_set, Exec.size_set]; exact b1
      · intro j hj
        rw [fr _ (by omega) (by omega), fr _ (by omega) (by omega), fr _ (by omega) (by omega),
          b3 _ (by omega), b3 _ (by omega), b3 _ (by omega)]
        exact a4 j hj
      · intro i hi hp
        rw [fr _ (by omega) (by omega), b2 i hi, a5 (179 + i) (by omega)]
        exact (a4 _ hp).2.1
      · rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by rw [b1]; decide), read_eq,
          b3 _ (by omega), a5 _ (by omega), a3]
      · rw [get_set_eq _ _ _ (by rw [Exec.size_set, b1]; decide), a2]
      · intro k hk
        rw [fr _ (by omega) (by omega), b3 _ (by omega), a5 _ (by omega)]
    intro i st r hi ⟨g1, g2, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    have q1 : StageB.S.xs i = 260 + i := wadd_small (by omega)
    have q2 : StdDo.uncheckedRead st (StageB.S.place i) = x.1[179 + i]! := by
      rw [read_eq, show StageB.S.place i = 179 + i from wadd_small (by omega), g3 _ (by omega)]
    have hpl : wand x.1[179 + i]! 15 ≤ 15 := Nat.and_le_right
    have q3 : wadd (StageB.S.pts 0) (wand x.1[179 + i]! 15) = 228 + wand x.1[179 + i]! 15 :=
      slot_add 228 _ (by omega)
    refine ⟨_, rfl, ?_⟩
    rw [q1, q2, q3, read_eq, g3 _ (by omega)]
    refine ⟨by rw [Exec.size_set]; exact g1, ?_, ?_⟩
    · intro i' hi'
      by_cases e : i' = i
      · subst e; rw [get_set_eq _ _ _ (by omega)]
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 i' (by omega)
    · intro k hk
      rw [get_set_ne _ _ _ _ (by omega)]; exact g3 k hk
  intro j ⟨st, pos, acc⟩ r hj ⟨g1, g2, g3, g4, g5⟩ hr
  simp only at g1 g2 g3 g4 g5
  subst g2 g3
  obtain ⟨d, hd, hr⟩ := run_bind_ok hr
  have hd := run_keccak_ok hd
  obtain ⟨xp, hxp, hr⟩ := run_bind_ok hr
  have hxp := run_point_ok hxp
  obtain ⟨fr, hfr, hr⟩ := run_bind_ok hr
  have hidx : StdDo.uncheckedRead st (StageB.S.idx j) = s[212 + j]! := by
    rw [read_eq, show StageB.S.idx j = 212 + j from wadd_small (by omega), g5 _ (by omega)]
  have n1 : StageB.S.nodes j = 196 + j := wadd_small (by omega)
  have n2 : StageB.S.pts j = 228 + j := wadd_small (by omega)
  have n3 : StageB.S.val j = 244 + j := wadd_small (by omega)
  dsimp only at hd hxp hfr
  rw [hidx] at hd hxp
  rw [n1, n2] at hfr
  obtain ⟨-, hfr⟩ := foldRow_spec (by omega) (fun q hq => by
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), g5 _ (by omega)]; exact hwt q hq) hfr
  subst hfr hd hxp
  rw [rowVal_congr cd _ (t := s) (fun q hq => by
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), g5 _ (by omega)])] at hr
  have hr := run_pure_ok hr
  subst hr
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [n1, n2, n3]
  refine ⟨by rw [Exec.size_set, Exec.size_set, Exec.size_set]; exact g1, ?_, ?_, ?_, ?_⟩
  · exact (wadd_small (by omega)).trans (by omega)
  · rfl
  · intro k hk
    by_cases e : k = j
    · subst e
      refine ⟨?_, ?_, ?_⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]; rfl
      · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
      · rw [get_set_eq _ _ _ (by rw [Exec.size_set, Exec.size_set]; omega)]
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g4 k (by omega)
  · intro k hk
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
    exact g5 k hk

/-- `∑_{k<n} f k`. -/
def fsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => fsum f n + f n

theorem fsum_le {f : Nat → Nat} {B : Nat} : ∀ n, (∀ k, k < n → f k ≤ B) → fsum f n ≤ n * B
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := fsum_le n (fun k hk => h k (by omega)); have := h n (by omega)
    simp only [fsum, Nat.succ_mul]; omega

/-- The limbs of the round-one weight `a = s[eq k]` and leaf element `b`. -/
abbrev al0 (a : Nat) := wshr 160 a
abbrev al1 (a : Nat) := wand (wshr 80 a) StageB.low
abbrev al2 (a : Nat) := wand a StageB.low
abbrev bl0 (b : Nat) := wshr 192 b
abbrev bl1 (b : Nat) := wand (wshr 128 b) StageB.lane
abbrev bl2 (b : Nat) := wand (wshr 64 b) StageB.lane

/-- The three unreduced limb sums of the product of entry `k`. -/
def dx (a b : Nat) : Nat := al1 a * bl2 b + al2 a * bl1 b + al0 a * bl0 b
def dy (a b : Nat) : Nat := al1 a * bl2 b + al2 a * bl1 b + al2 a * bl2 b + al1 a * bl0 b + al0 a * bl1 b
def dz (a b : Nat) : Nat := al2 a * bl2 b + al2 a * bl0 b + al1 a * bl1 b + al0 a * bl2 b

/-- The leaf element `k` of a round-one leaf at `pos`, 24 bytes each. -/
abbrev leaf1 (cd : Call) (pos k : Nat) : Nat := cd (pos + 24 * k)

/-- The canonicity carries of `fold1`. -/
def acc1 (cd : Call) (pos : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wor (wor (wor (acc1 cd pos k) (wadd (bl0 (leaf1 cd pos k)) 4294967295))
      (wadd (bl1 (leaf1 cd pos k)) 4294967295)) (wadd (bl2 (leaf1 cd pos k)) 4294967295)

/-- The folded round-one leaf. -/
def row1Val (s : Array Nat) (cd : Call) (pos : Nat) : Nat :=
  StageB.pack (fsum (fun k => dx s[274 + k]! (leaf1 cd pos k)) 32) (fsum (fun k => dy s[274 + k]! (leaf1 cd pos k)) 32)
    (fsum (fun k => dz s[274 + k]! (leaf1 cd pos k)) 32)

theorem al_lt {a : Nat} (ha : a < 2 ^ 240) : al0 a < 2 ^ 80 ∧ al1 a < 2 ^ 80 ∧ al2 a < 2 ^ 80 := by
  refine ⟨?_, Nat.lt_of_le_of_lt Nat.and_le_right (by decide), Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
  show wshr 160 a < _; unfold wshr; rw [if_t (by decide)]; omega

theorem bl_lt {b : Nat} (hb : b < 2 ^ 256) : bl0 b < 2 ^ 64 ∧ bl1 b < 2 ^ 64 ∧ bl2 b < 2 ^ 64 := by
  refine ⟨?_, Nat.lt_of_le_of_lt Nat.and_le_right (by decide), Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
  show wshr 192 b < _; unfold wshr; rw [if_t (by decide)]; omega

theorem p144 {a b : Nat} (ha : a < 2 ^ 80) (hb : b < 2 ^ 64) : a * b < 2 ^ 144 := by
  have := Nat.mul_lt_mul'' ha hb; rwa [← Nat.pow_add] at this

theorem d_le {a b : Nat} (ha : a < 2 ^ 240) (hb : b < 2 ^ 256) :
    dx a b ≤ 5 * 2 ^ 144 ∧ dy a b ≤ 5 * 2 ^ 144 ∧ dz a b ≤ 5 * 2 ^ 144 := by
  obtain ⟨a0, a1, a2⟩ := al_lt ha; obtain ⟨b0, b1, b2⟩ := bl_lt hb
  have := p144 a0 b0; have := p144 a0 b1; have := p144 a0 b2; have := p144 a1 b0; have := p144 a1 b1
  have := p144 a1 b2; have := p144 a2 b0; have := p144 a2 b1; have := p144 a2 b2
  unfold dx dy dz; omega

theorem fold1_spec {s : Array Nat} {pos : Nat} {cd : Call} {r : Nat × Nat}
    (hpos : pos + 768 < 2 ^ 200) (heq : ∀ k, k < 32 → s[274 + k]! < 2 ^ 240)
    (e : StageB.fold1 s pos cd = .ok r) :
    s.size = 370 ∧ r = (row1Val s cd pos, acc1 cd pos 32) := by
  unfold StageB.fold1 at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  have ef := run_pure_ok e1
  clear e e0 e1
  subst ef
  refine ⟨hsz, ?_⟩
  have L := forIn_inv0 (fun i st => st.1 = fsum (fun k => dx s[274 + k]! (leaf1 cd pos k)) i ∧
      st.2.1 = fsum (fun k => dy s[274 + k]! (leaf1 cd pos k)) i ∧
      st.2.2.1 = fsum (fun k => dz s[274 + k]! (leaf1 cd pos k)) i ∧ st.2.2.2 = acc1 cd pos i)
    ⟨rfl, rfl, rfl, rfl⟩ ?_ hx
  · obtain ⟨h1, h2, h3, h4⟩ := L
    show (StageB.pack _ _ _, _) = _
    rw [h1, h2, h3, h4]; rfl
  intro i ⟨X, Y, Z, acc⟩ r hi ⟨g1, g2, g3, g4⟩ hr
  have hr := run_pure_ok hr
  subst hr
  simp only at g1 g2 g3 g4
  have bx := fsum_le (f := fun k => dx s[274 + k]! (leaf1 cd pos k)) (B := 5 * 2 ^ 144) i
    (fun k hk => (d_le (heq k (by omega)) (Call.word_lt _ _)).1)
  have by' := fsum_le (f := fun k => dy s[274 + k]! (leaf1 cd pos k)) (B := 5 * 2 ^ 144) i
    (fun k hk => (d_le (heq k (by omega)) (Call.word_lt _ _)).2.1)
  have bz := fsum_le (f := fun k => dz s[274 + k]! (leaf1 cd pos k)) (B := 5 * 2 ^ 144) i
    (fun k hk => (d_le (heq k (by omega)) (Call.word_lt _ _)).2.2)
  rw [← g1] at bx; rw [← g2] at by'; rw [← g3] at bz
  subst g4
  have hw : Tarn.wadd pos (Tarn.wmul 24 i) = pos + 24 * i := by
    unfold Tarn.wmul; rw [Nat.mod_eq_of_lt (by omega)]; exact wadd_small (by omega)
  have hA : StdDo.uncheckedRead s (StageB.S.eq i) = s[274 + i]! := by
    rw [read_eq, show StageB.S.eq i = 274 + i from wadd_small (by omega)]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [] <;> rw [loadWord_eq, hw] <;> (try rw [hA])
  · rw [g1]; show _ = fsum _ i + dx _ _
    obtain ⟨a0, a1, a2⟩ := al_lt (heq i hi); obtain ⟨b0, b1, b2⟩ := bl_lt (Call.word_lt cd (pos + 24 * i))
    have := p144 a0 b0; have := p144 a1 b2; have := p144 a2 b1
    rw [← g1]; unfold dx wadd wmul at *; simp only [al0, al1, al2, bl0, bl1, bl2, leaf1] at *; omega
  · rw [g2]; show _ = fsum _ i + dy _ _
    obtain ⟨a0, a1, a2⟩ := al_lt (heq i hi); obtain ⟨b0, b1, b2⟩ := bl_lt (Call.word_lt cd (pos + 24 * i))
    have := p144 a0 b1; have := p144 a1 b0; have := p144 a1 b2; have := p144 a2 b1; have := p144 a2 b2
    rw [← g2]; unfold dy wadd wmul at *; simp only [al0, al1, al2, bl0, bl1, bl2, leaf1] at *; omega
  · rw [g3]; show _ = fsum _ i + dz _ _
    obtain ⟨a0, a1, a2⟩ := al_lt (heq i hi); obtain ⟨b0, b1, b2⟩ := bl_lt (Call.word_lt cd (pos + 24 * i))
    have := p144 a0 b2; have := p144 a1 b1; have := p144 a2 b0; have := p144 a2 b2
    rw [← g3]; unfold dz wadd wmul at *; simp only [al0, al1, al2, bl0, bl1, bl2, leaf1] at *; omega
  · rfl

theorem row1Val_congr {s t : Array Nat} (cd : Call) (pos : Nat) (h : ∀ k, k < 32 → s[274 + k]! = t[274 + k]!) :
    row1Val s cd pos = row1Val t cd pos := by
  have e : ∀ (g : Nat → Nat → Nat), fsum (fun k => g s[274 + k]! (leaf1 cd pos k)) 32 =
      fsum (fun k => g t[274 + k]! (leaf1 cd pos k)) 32 := by
    intro g
    have : ∀ n, n ≤ 32 → fsum (fun k => g s[274 + k]! (leaf1 cd pos k)) n =
        fsum (fun k => g t[274 + k]! (leaf1 cd pos k)) n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro hn; simp only [fsum]; rw [ih (by omega), h n (by omega)]
    exact this 32 (Nat.le_refl _)
  unfold row1Val; rw [e dx, e dy, e dz]

/-- The leaf hash of a round-one leaf: frame, index, 768 bytes. -/
def leafHash1 (cd : Call) (index pos : Nat) : Nat :=
  keccakOf cd [(81129638428773781145501747380232, 18, 14), (index, 24, 8), (768, 28, 4), (cd pos, 0, 32),
    (cd (wadd pos 32), 0, 32),
    (cd (wadd pos 64), 0, 32),
    (cd (wadd pos 96), 0, 32),
    (cd (wadd pos 128), 0, 32),
    (cd (wadd pos 160), 0, 32),
    (cd (wadd pos 192), 0, 32),
    (cd (wadd pos 224), 0, 32),
    (cd (wadd pos 256), 0, 32),
    (cd (wadd pos 288), 0, 32),
    (cd (wadd pos 320), 0, 32),
    (cd (wadd pos 352), 0, 32),
    (cd (wadd pos 384), 0, 32),
    (cd (wadd pos 416), 0, 32),
    (cd (wadd pos 448), 0, 32),
    (cd (wadd pos 480), 0, 32),
    (cd (wadd pos 512), 0, 32),
    (cd (wadd pos 544), 0, 32),
    (cd (wadd pos 576), 0, 32),
    (cd (wadd pos 608), 0, 32),
    (cd (wadd pos 640), 0, 32),
    (cd (wadd pos 672), 0, 32),
    (cd (wadd pos 704), 0, 32),
    (cd (wadd pos 736), 0, 32)]

/-- The carries of the first `n` round-one leaves. -/
def accs1 (cd : Call) (start n : Nat) : Nat := orF (fun k => acc1 cd (start + 768 * k) 32) n

theorem leaves1_spec {s s' : Array Nat} {start : Nat} {cd : Call} (hstart : start + 12288 < 2 ^ 200)
    (heq : ∀ k, k < 32 → s[274 + k]! < 2 ^ 240)
    (e : StageB.leaves1 s start cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧
      (∀ j, j < wand s[195]! 15 → s'[196 + j]! = leafHash1 cd s[212 + j]! (start + 768 * j) ∧
        s'[228 + j]! = wshr 193 (ptHash 1 s[212 + j]! cd) ∧ s'[244 + j]! = row1Val s cd (start + 768 * j)) ∧
      s'[98]! = wand s[98]! (wiszero (wand (accs1 cd start (wand s[195]! 15)) 18446744073709551616)) ∧
      s'[101]! = start + 768 * wand s[195]! 15 ∧
      ∀ k, (k < 98 ∨ k = 99 ∨ k = 100 ∨ (101 < k ∧ k < 196) ∨ (212 ≤ k ∧ k < 228) ∨ 260 ≤ k) →
        s'[k]! = s[k]! := by
  unfold StageB.leaves1 at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  have ef := run_pure_ok e1
  clear e e0 e1
  subst ef
  have hn : wand s[195]! 15 ≤ 15 := Nat.and_le_right
  rw [read_eq, show StageB.S.count = 195 from rfl] at hx
  generalize wand s[195]! 15 = n at hx hn ⊢
  have L := forIn_inv0 (fun j st => st.1.size = 370 ∧ st.2.1 = start + 768 * j ∧
      st.2.2 = accs1 cd start j ∧
      (∀ k, k < j → st.1[196 + k]! = leafHash1 cd s[212 + k]! (start + 768 * k) ∧
        st.1[228 + k]! = wshr 193 (ptHash 1 s[212 + k]! cd) ∧ st.1[244 + k]! = row1Val s cd (start + 768 * k)) ∧
      ∀ k, (k < 196 ∨ (212 ≤ k ∧ k < 228) ∨ 260 ≤ k) → st.1[k]! = s[k]!)
    ⟨hsz, by show start = start + 768 * 0; omega, rfl, fun k h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ ?_ hx
  · obtain ⟨a1, a2, a3, a4, a5⟩ := L
    simp only [show StageB.S.ok = 98 from rfl, show StageB.S.cursor = 101 from rfl]
    have fr : ∀ k, k ≠ 98 → k ≠ 101 →
        ((x.1.set! 98 (wand (StdDo.uncheckedRead x.1 98) (wiszero (wand x.2.2
          18446744073709551616)))).set! 101 x.2.1)[k]! = x.1[k]! := fun k k1 k2 => by
      rw [get_set_ne _ _ _ _ (by show 101 ≠ k; omega), get_set_ne _ _ _ _ (by show 98 ≠ k; omega)]
    refine ⟨hsz, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Exec.size_set, Exec.size_set]; exact a1
    · intro j hj
      rw [fr _ (by omega) (by omega), fr _ (by omega) (by omega), fr _ (by omega) (by omega)]
      exact a4 j hj
    · rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by rw [a1]; decide), read_eq, a5 _ (by omega), a3]
    · rw [get_set_eq _ _ _ (by rw [Exec.size_set, a1]; decide), a2]
    · intro k hk
      rw [fr _ (by omega) (by omega), a5 _ (by omega)]
  intro j ⟨st, pos, acc⟩ r hj ⟨g1, g2, g3, g4, g5⟩ hr
  simp only at g1 g2 g3 g4 g5
  subst g2 g3
  obtain ⟨d, hd, hr⟩ := run_bind_ok hr
  have hd := run_keccak_ok hd
  obtain ⟨xp, hxp, hr⟩ := run_bind_ok hr
  have hxp := run_point_ok hxp
  obtain ⟨fr, hfr, hr⟩ := run_bind_ok hr
  have hidx : StdDo.uncheckedRead st (StageB.S.idx j) = s[212 + j]! := by
    rw [read_eq, show StageB.S.idx j = 212 + j from wadd_small (by omega), g5 _ (by omega)]
  have n1 : StageB.S.nodes j = 196 + j := wadd_small (by omega)
  have n2 : StageB.S.pts j = 228 + j := wadd_small (by omega)
  have n3 : StageB.S.val j = 244 + j := wadd_small (by omega)
  dsimp only at hd hxp hfr
  rw [hidx] at hd hxp
  rw [n1, n2] at hfr
  obtain ⟨-, hfr⟩ := fold1_spec (by omega) (fun k hk => by
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), g5 _ (by omega)]; exact heq k hk) hfr
  subst hfr hd hxp
  rw [row1Val_congr cd _ (t := s) (fun k hk => by
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), g5 _ (by omega)])] at hr
  have hr := run_pure_ok hr
  subst hr
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [n1, n2, n3]
  refine ⟨by rw [Exec.size_set, Exec.size_set, Exec.size_set]; exact g1, ?_, ?_, ?_, ?_⟩
  · exact (wadd_small (by omega)).trans (by omega)
  · rfl
  · intro k hk
    by_cases e : k = j
    · subst e
      refine ⟨?_, ?_, ?_⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]; rfl
      · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
      · rw [get_set_eq _ _ _ (by rw [Exec.size_set, Exec.size_set]; omega)]
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g4 k (by omega)
  · intro k hk
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
    exact g5 k hk

/-- Leaf positions: `start`, then `step` further each time, wrapping as
the verifier's `+` does. -/
def lpos (start step : Nat) : Nat → Nat
  | 0 => start
  | j + 1 => wadd (lpos start step j) step

/-- The shape of `leaves0`, with no bound: the node of distinct index `j`
is the leaf hash of the 256 bytes at `lpos start 256 j`, the cursor ends
after the last leaf, and the count, the indices and the frame stay. -/
theorem leaves0_shape {s s' : Array Nat} {start : Nat} {cd : Call}
    (e : StageB.leaves0 s start cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧ (∀ j, j < wand s[195]! 15 → s'[196 + j]! < 2 ^ 256 ∧
        s'[196 + j]! = leafHash0 cd s[212 + j]! (lpos start 256 j)) ∧
      s'[101]! = lpos start 256 (wand s[195]! 15) ∧
      ∀ k, (k < 98 ∨ k = 99 ∨ k = 100 ∨ (101 < k ∧ k < 196) ∨ (212 ≤ k ∧ k < 228)) → s'[k]! = s[k]! := by
  unfold StageB.leaves0 at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  have ef := run_pure_ok e2
  clear e e0 e1 e2
  subst ef
  have hn : wand s[195]! 15 ≤ 15 := Nat.and_le_right
  rw [read_eq, show StageB.S.count = 195 from rfl] at hx
  generalize wand s[195]! 15 = n at hx hn ⊢
  have L := forIn_inv0 (fun j st => st.1.size = 370 ∧ st.2.1 = lpos start 256 j ∧
      (∀ k, k < j → st.1[196 + k]! < 2 ^ 256 ∧ st.1[196 + k]! = leafHash0 cd s[212 + k]! (lpos start 256 k)) ∧
      ∀ k, (k < 196 ∨ (212 ≤ k ∧ k < 228) ∨ 260 ≤ k) → st.1[k]! = s[k]!)
    ⟨hsz, rfl, fun k h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?st hx
  case st =>
    intro j ⟨st, pos, acc⟩ r hj ⟨g1, g2, g4, g5⟩ hr
    simp only at g1 g2 g4 g5
    subst g2
    obtain ⟨d, hd, hr⟩ := run_bind_ok hr
    have hd := run_keccak_ok hd
    have hidx : StdDo.uncheckedRead st (StageB.S.idx j) = s[212 + j]! := by
      rw [read_eq, show StageB.S.idx j = 212 + j from wadd_small (by omega), g5 _ (by omega)]
    obtain ⟨xp, hxp, hr⟩ := run_bind_ok hr
    obtain ⟨fr, hfr, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    dsimp only at hd
    rw [hidx] at hd
    subst hr hd
    refine ⟨_, rfl, ?_⟩
    have n1 : StageB.S.nodes j = 196 + j := wadd_small (by omega)
    have n2 : StageB.S.pts j = 228 + j := wadd_small (by omega)
    have n3 : StageB.S.val j = 244 + j := wadd_small (by omega)
    try dsimp only
    rw [n1, n2, n3]
    refine ⟨by rw [Exec.size_set, Exec.size_set, Exec.size_set]; exact g1, rfl, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases e : k = j
      · subst e
        rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
        exact ⟨keccakOf_lt _ _, rfl⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        exact g4 k (by omega)
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g5 k hk
  obtain ⟨a1, a2, a4, a5⟩ := L
  have L2 := forIn_inv0 (fun _ st => st.size = 370 ∧ ∀ k, (k < 260 ∨ 274 ≤ k) → st[k]! = x.1[k]!)
    ⟨a1, fun _ _ => rfl⟩ ?st2 hy
  case st2 =>
    intro i st r hi ⟨g1, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    rw [show StageB.S.xs i = 260 + i from wadd_small (by omega)]
    exact ⟨by rw [Exec.size_set]; exact g1, fun k hk => by rw [get_set_ne _ _ _ _ (by omega)]; exact g3 k hk⟩
  obtain ⟨b1, b3⟩ := L2
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.cursor = 101 from rfl]
  refine ⟨hsz, by rw [Exec.size_set, Exec.size_set]; exact b1, fun j hj => ?_, ?_, fun k hk => ?_⟩
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), b3 _ (by omega)]; exact a4 j hj
  · rw [get_set_eq _ _ _ (by rw [Exec.size_set, b1]; decide)]; exact a2
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), b3 _ (by omega), a5 _ (by omega)]

/-- The shape of `leaves1`, with no bound. -/
theorem leaves1_shape {s s' : Array Nat} {start : Nat} {cd : Call}
    (e : StageB.leaves1 s start cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧ (∀ j, j < wand s[195]! 15 → s'[196 + j]! < 2 ^ 256 ∧
        s'[196 + j]! = leafHash1 cd s[212 + j]! (lpos start 768 j) ∧
        s'[228 + j]! = wshr 193 (ptHash 1 s[212 + j]! cd)) ∧
      s'[101]! = lpos start 768 (wand s[195]! 15) ∧
      ∀ k, (k < 98 ∨ k = 99 ∨ k = 100 ∨ (101 < k ∧ k < 196) ∨ (212 ≤ k ∧ k < 228) ∨ 260 ≤ k) →
        s'[k]! = s[k]! := by
  unfold StageB.leaves1 at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  have ef := run_pure_ok e1
  clear e e0 e1
  subst ef
  have hn : wand s[195]! 15 ≤ 15 := Nat.and_le_right
  rw [read_eq, show StageB.S.count = 195 from rfl] at hx
  generalize wand s[195]! 15 = n at hx hn ⊢
  have L := forIn_inv0 (fun j st => st.1.size = 370 ∧ st.2.1 = lpos start 768 j ∧
      (∀ k, k < j → st.1[196 + k]! < 2 ^ 256 ∧ st.1[196 + k]! = leafHash1 cd s[212 + k]! (lpos start 768 k) ∧
        st.1[228 + k]! = wshr 193 (ptHash 1 s[212 + k]! cd)) ∧
      ∀ k, (k < 196 ∨ (212 ≤ k ∧ k < 228) ∨ 260 ≤ k) → st.1[k]! = s[k]!)
    ⟨hsz, rfl, fun k h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?st hx
  case st =>
    intro j ⟨st, pos, acc⟩ r hj ⟨g1, g2, g4, g5⟩ hr
    simp only at g1 g2 g4 g5
    subst g2
    obtain ⟨d, hd, hr⟩ := run_bind_ok hr
    have hd := run_keccak_ok hd
    obtain ⟨xp, hxp, hr⟩ := run_bind_ok hr
    have hxp := run_point_ok hxp
    have hidx : StdDo.uncheckedRead st (StageB.S.idx j) = s[212 + j]! := by
      rw [read_eq, show StageB.S.idx j = 212 + j from wadd_small (by omega), g5 _ (by omega)]
    obtain ⟨fr, hfr, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    dsimp only at hxp hd
    rw [hidx] at hxp hd
    subst hr hd hxp
    refine ⟨_, rfl, ?_⟩
    have n1 : StageB.S.nodes j = 196 + j := wadd_small (by omega)
    have n2 : StageB.S.pts j = 228 + j := wadd_small (by omega)
    have n3 : StageB.S.val j = 244 + j := wadd_small (by omega)
    try dsimp only
    rw [n1, n2, n3]
    refine ⟨by rw [Exec.size_set, Exec.size_set, Exec.size_set]; exact g1, rfl, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases e : k = j
      · subst e
        refine ⟨?_, ?_, ?_⟩
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
          exact keccakOf_lt _ _
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]; rfl
        · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        exact g4 k (by omega)
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g5 k hk
  obtain ⟨a1, a2, a4, a5⟩ := L
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.cursor = 101 from rfl]
  refine ⟨hsz, by rw [Exec.size_set, Exec.size_set]; exact a1, fun j hj => ?_, ?_, fun k hk => ?_⟩
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega)]; exact a4 j hj
  · rw [get_set_eq _ _ _ (by rw [Exec.size_set, a1]; decide)]; exact a2
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), a5 _ (by omega)]

end Refine.Raw
