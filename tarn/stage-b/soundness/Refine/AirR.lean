import Refine.Rep

/-!
# The permutation rows over `F` (Phase B7c, Leg C)

`perm_F`: the word `permW s` that `airPerm` leaves in slot 345 is the
Horner sum of the first four selector groups of `AirF.airList`, from the
openings, the coin and the selectors of `s`.
-/

namespace Refine

open StageB.Bounds Refine.AirW Finset

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

/-- Horner from an accumulator `X`. -/
noncomputable def hF (α X : F) (L : List F) : F := L.foldl (fun t e => t * α + e) X

theorem hF_eq (α X : F) (L : List F) : hF α X L = X * α ^ L.length + AirF.horner α L := by
  induction L using List.reverseRecOn with
  | nil => simp [hF, AirF.horner]
  | append_singleton L x ih =>
    have e : AirF.horner α (L ++ [x]) = AirF.horner α L * α + x := by
      rw [AirF.horner_append]; simp [AirF.horner]
    simp only [hF, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, e, List.length_append, List.length_singleton, pow_succ]; ring

theorem hF_append (α X : F) (L M : List F) : hF α X (L ++ M) = hF α (hF α X L) M := by
  unfold hF; rw [List.foldl_append]

theorem hF_zero (α : F) (L : List F) : hF α 0 L = AirF.horner α L := rfl

theorem hF_close (α X c : F) (L : List F) :
    hF α X (L.map (c * ·)) = X * α ^ L.length + c * AirF.horner α L := by
  rw [hF_eq, AirF.horner_map_mul, List.length_map]

/-! ### Powers -/

theorem bit_eq (n i : ℕ) (hi : i < 256) :
    ((Tarn.wand (Tarn.wshr i n) 1 == 1) = true) ↔ n / 2 ^ i % 2 = 1 := by
  rw [wshr_eq _ _ hi]
  show (n / 2 ^ i &&& 1 == 1) = true ↔ _
  rw [Nat.and_one_is_mod]; simp

theorem rep_powW {a : ℕ} {α : F} (n : ℕ) (ha : Rep 0xffffffff00000001 a α) : ∀ i, i ≤ 8 →
    Rep 0xffffffff00000001 (powW a n i).1 (α ^ (n % 2 ^ i)) ∧ Rep 0xffffffff00000001 (powW a n i).2 (α ^ 2 ^ i)
  | 0, _ => ⟨(rep_one.mono (by norm_num)).congr (by simp [Nat.mod_one]), ha.congr (by simp)⟩
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := rep_powW n ha i (by omega)
    have hm : n % 2 ^ (i + 1) = n % 2 ^ i + 2 ^ i * (n / 2 ^ i % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]
    refine ⟨?_, (rep_times h2 h2 (by norm_num) (by norm_num)).congr (by rw [← pow_add, pow_succ, mul_two])⟩
    unfold powW
    by_cases c : (Tarn.wand (Tarn.wshr i n) 1 == 1) = true
    · rw [if_pos c]
      have hb := (bit_eq n i (by omega)).1 c
      refine (rep_times h1 h2 (by norm_num) (by norm_num)).congr ?_
      rw [hm, hb, mul_one, pow_add]
    · rw [if_neg c]
      have hb : n / 2 ^ i % 2 = 0 := by
        have := (bit_eq n i (by omega)).not.1 c; omega
      refine h1.congr ?_
      rw [hm, hb, mul_zero, add_zero]

theorem rep_powA {s : Array ℕ} {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) (n : ℕ) (hn : n < 256) :
    Rep 0xffffffff00000001 (powA s n) (α ^ n) := by
  have := (rep_powW n ha 8 le_rfl).1
  rwa [Nat.mod_eq_of_lt (by norm_num; omega)] at this

/-! ### The external layer -/

theorem rep_mds {B : ℕ} {x : ℕ → ℕ} {y : ℕ → F} (hx : ∀ j, j < 16 → Rep B (x j) (y j))
    (hB : 7 * B ≤ 0x100000000000000000000) {j : ℕ} (hj : j < 16) :
    Rep (7 * B) (mdsW x j) (AirF.mds y j) := by
  unfold mdsW AirF.mds
  dsimp only
  have h0 := hx (4 * (j / 4)) (by omega)
  have h1 := hx (4 * (j / 4) + 1) (by omega)
  have h2 := hx (4 * (j / 4) + 2) (by omega)
  have h3 := hx (4 * (j / 4) + 3) (by omega)
  have t := rep_wadd (rep_wadd (rep_wadd h0 h1 (by omega)) h2 (by omega)) h3 (by omega)
  have d0 := rep_wmul h0 (k := 2) (by norm_num) (by omega)
  have d1 := rep_wmul h1 (k := 2) (by norm_num) (by omega)
  have d2 := rep_wmul h2 (k := 2) (by norm_num) (by omega)
  have d3 := rep_wmul h3 (k := 2) (by norm_num) (by omega)
  by_cases c0 : j % 4 = 0
  · rw [if_pos c0, if_pos c0]
    exact (rep_wadd (rep_wadd t h0 (by omega)) d1 (by omega)).mono (by omega) |>.congr (by push_cast; ring)
  rw [if_neg c0, if_neg c0]
  by_cases c1 : j % 4 = 1
  · rw [if_pos c1, if_pos c1]
    exact (rep_wadd (rep_wadd t h1 (by omega)) d2 (by omega)).mono (by omega) |>.congr (by push_cast; ring)
  rw [if_neg c1, if_neg c1]
  by_cases c2 : j % 4 = 2
  · rw [if_pos c2, if_pos c2]
    exact (rep_wadd (rep_wadd t h2 (by omega)) d3 (by omega)).mono (by omega) |>.congr (by push_cast; ring)
  rw [if_neg c2, if_neg c2]
  exact (rep_wadd (rep_wadd t h3 (by omega)) d0 (by omega)).mono (by omega) |>.congr (by push_cast; ring)

theorem rep_ext {B : ℕ} {x : ℕ → ℕ} {y : ℕ → F} (hx : ∀ j, j < 16 → Rep B (x j) (y j))
    (hB : 35 * B ≤ 0x100000000000000000000) {l : ℕ} (hl : l < 16) :
    Rep (35 * B) (extW x l) (AirF.ext y l) := by
  unfold extW AirF.ext
  have m := fun j (hj : j < 16) => rep_mds hx (by omega) hj
  exact (rep_wadd (m l hl) (rep_wadd (rep_wadd (rep_wadd (m _ (by omega)) (m _ (by omega)) (by omega))
    (m _ (by omega)) (by omega)) (m _ (by omega)) (by omega)) (by omega)).mono (by omega)

/-! ### Rows -/

section
variable {s : Array ℕ}

/-- The openings, the coin and the selectors of `s` in `F`. -/
noncomputable abbrev oF (s : Array ℕ) (j : ℕ) : F := toF s[204 + j]!

theorem rep_o (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) {j : ℕ} (hj : j < 89) :
    Rep 0x10000000000000000 s[204 + j]! (oF s j) := ⟨ho j hj, rfl⟩

theorem rep_sbW {B : ℕ} {L : ℕ → ℕ} {Y : ℕ → F} (hL : ∀ l, l < 16 → Rep B (L l) (Y l))
    (hB : B ≤ 0xffff0000000000000000) (r : ℕ) (hr : r < 1000) {l : ℕ} (hl : l < 16) :
    Rep 0xffffffff00000001 (sbW L r l) ((Y l + AirF.key (r + l)) ^ 7) := by
  unfold sbW
  have hw : Tarn.wadd r l = r + l := Refine.Exec.wadd_small (by omega)
  have k := (rep_key (Tarn.wadd r l)).congr (congrArg AirF.key hw)
  exact rep_sbox (rep_wadd (hL l hl) k (by omega)) (by omega)

theorem rep_rowW (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!)
    {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) {B BG g : ℕ} {G : F} {L : ℕ → ℕ} {Y : ℕ → F}
    (hL : ∀ l, l < 16 → Rep B (L l) (Y l)) (hB : B ≤ 0xffff0000000000000000)
    (hg : Rep BG g G) (hBG : BG ≤ 0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100))
    (r c : ℕ) (hr : r < 1000) (hc : c ≤ 73) :
    Rep (0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100)) (rowW s g L r c)
      (hF α G ((List.range 16).map fun l => oF s (c + l) - AirF.rnd Y r l)) := by
  unfold rowW
  rw [hornerW_eq_hW]
  refine rep_hW hg ha (forall2_range 16 fun l hl => ?_) hBG (by norm_num)
  have e := rep_ext (fun j hj => rep_sbW hL hB r hr hj) (by norm_num) hl
  have t := rep_o ho (j := c + l) (by omega)
  rw [← Nat.add_assoc] at t
  exact rep_sub t e (by norm_num) (by norm_num)

theorem rep_match (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!)
    {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) {BG g : ℕ} {G : F}
    (hg : Rep BG g G) (hBG : BG ≤ 0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100))
    (a b : ℕ) (ha' : a ≤ 85) (hb : b ≤ 85) :
    Rep (0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100)) (hornerW g s[102]! (oW s a) (oW s b) 4)
      (hF α G ((List.range 4).map fun l => oF s (a + l) - oF s (b + l))) := by
  rw [hornerW_eq_hW]
  refine rep_hW hg ha (forall2_range 4 fun l hl => ?_) hBG (by norm_num)
  have t1 := rep_o ho (j := a + l) (by omega)
  have t2 := rep_o ho (j := b + l) (by omega)
  rw [← Nat.add_assoc] at t1 t2
  exact rep_sub t1 (t2.mono (C := 0xffffffff0000000101) (by norm_num)) (by norm_num) (by norm_num)

/-! ### The partial rounds -/

set_option maxRecDepth 100000 in
theorem keyW151 : keyW 151 = 1 := by decide

theorem key_eq (i : ℕ) : AirF.key i = (keyW i : F) := rfl

theorem rep_pStep {B BA pv k a : ℕ} {z : ℕ → ℕ} {Z : ℕ → F} {pvF A α kF : F}
    (hz : ∀ l, l < 16 → Rep B (z l) (Z l)) (hB1 : 0x10000000000000000 ≤ B)
    (hB : B ≤ 0x10000000000000000 + 22 * 0xffffffff00000001)
    (hA : Rep BA (z 16) A) (hBA : BA ≤ 0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100))
    (hpv : Rep 0x10000000000000000 pv pvF) (ha : Rep 0xffffffff00000001 a α)
    (hk : Rep 0x10000000000000000 (StageB.ofBase k) kF) :
    (∀ l, l < 16 → Rep (0xffffffff00000001 + B) (pStepW pv k a z l)
      (if l = 0 then (pvF + ∑ l ∈ Ico 1 16, Z l) + pvF * AirF.diag 0
        else (pvF + ∑ l ∈ Ico 1 16, Z l) + Z l * AirF.diag l)) ∧
    Rep (0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100)) (pStepW pv k a z 16)
      (A * α + (pvF - (Z 0 + kF) ^ 7)) := by
  have z1 := hz 1 (by omega); have z2 := hz 2 (by omega); have z3 := hz 3 (by omega)
  have z4 := hz 4 (by omega); have z5 := hz 5 (by omega); have z6 := hz 6 (by omega)
  have z7 := hz 7 (by omega); have z8 := hz 8 (by omega); have z9 := hz 9 (by omega)
  have z10 := hz 10 (by omega); have z11 := hz 11 (by omega); have z12 := hz 12 (by omega)
  have z13 := hz 13 (by omega); have z14 := hz 14 (by omega); have z15 := hz 15 (by omega)
  have sm := rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd
    (rep_wadd (rep_wadd (rep_wadd (rep_wadd (rep_wadd hpv z1 (by omega)) z2 (by omega)) z3 (by omega)) z4 (by omega))
    z5 (by omega)) z6 (by omega)) z7 (by omega)) z8 (by omega)) z9 (by omega)) z10 (by omega)) z11 (by omega))
    z12 (by omega)) z13 (by omega)) z14 (by omega)) z15 (by omega)
  have al := rep_times1 sm (by omega) (k := 1) (by norm_num)
  have es : pvF + Z 1 + Z 2 + Z 3 + Z 4 + Z 5 + Z 6 + Z 7 + Z 8 + Z 9 + Z 10 + Z 11 + Z 12 + Z 13 + Z 14 + Z 15
      = pvF + ∑ l ∈ Ico 1 16, Z l := by
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [es] at al
  refine ⟨fun l hl => ?_, ?_⟩
  · unfold pStepW
    dsimp only
    by_cases c0 : l = 0
    · subst c0
      rw [if_pos rfl, if_pos rfl]
      exact (rep_wadd al (rep_times1 hpv (by norm_num) (keyW_lt 150 |>.trans (by norm_num))) (by omega)).mono
        (by omega) |>.congr (by rw [AirF.diag, key_eq]; push_cast; ring)
    rw [if_neg c0, if_neg c0]
    by_cases c1 : l = 1
    · subst c1
      rw [if_pos rfl]
      exact (rep_wadd al z1 (by omega)).congr (by rw [AirF.diag, key_eq, keyW151]; push_cast; ring)
    rw [if_neg c1, if_pos hl]
    exact (rep_wadd al (rep_times1 (hz l hl) (by omega) (keyW_lt _ |>.trans (by norm_num))) (by omega)).mono
      (by omega) |>.congr (by rw [AirF.diag, key_eq]; push_cast; ring)
  · unfold pStepW
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have sb := rep_sbox (rep_wadd (hz 0 (by omega)) hk (by omega)) (by omega)
    exact rep_wadd (rep_times hA ha (by omega) (by norm_num)) (rep_sub hpv sb (by norm_num) (by norm_num))
      (by norm_num)

/-- The partial-round lanes after `j` rounds. -/
abbrev pPj (s : Array ℕ) (j : ℕ) : ℕ → ℕ := pL (fun l => if l < 16 then oW s 0 l else 0) (oW s 16) s[102]! j

theorem rep_pL (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!)
    {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) : ∀ j, j ≤ 22 →
    (∀ l, l < 16 → Rep (0x10000000000000000 + j * 0xffffffff00000001) (pPj s j l) (AirF.pstate (oF s) j l)) ∧
    Rep (0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100)) (pPj s j 16)
      (hF α 0 ((List.range j).map fun j => oF s (16 + j) - (AirF.pstate (oF s) j 0 + AirF.key (64 + j)) ^ 7))
  | 0, _ => by
    refine ⟨fun l hl => ?_, ?_⟩
    · show Rep _ (if l < 16 then oW s 0 l else 0) _
      rw [if_pos hl]
      have := rep_o ho (j := l) (by omega)
      exact (this.mono (by norm_num)).congr rfl
    · show Rep _ (if 16 < 16 then oW s 0 16 else 0) _
      rw [if_neg (by decide)]
      exact (rep_zero.mono (by norm_num)).congr (by simp [hF])
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := rep_pL ho ha j (by omega)
    have hpv := rep_o ho (j := 16 + j) (by omega)
    rw [← Nat.add_assoc] at hpv
    have hw : Tarn.wadd 64 j = 64 + j := Refine.Exec.wadd_small (by omega)
    have hk := (rep_key (Tarn.wadd 64 j)).congr (congrArg AirF.key hw)
    obtain ⟨q1, q2⟩ := rep_pStep h1 (by omega) (by omega) h2 le_rfl hpv ha hk
    refine ⟨fun l hl => ?_, ?_⟩
    · show Rep _ (pStepW (oW s 16 j) (keyW (Tarn.wadd 64 j)) s[102]! (pPj s j) l) _
      refine ((q1 l hl).mono (by omega)).congr ?_
      simp only [AirF.pstate]
    · show Rep _ (pStepW (oW s 16 j) (keyW (Tarn.wadd 64 j)) s[102]! (pPj s j) 16) _
      refine q2.congr ?_
      rw [List.range_succ, List.map_append, hF_append]
      simp [hF]

theorem g_len (o : ℕ → F) : (AirF.g0 o).length = 68 ∧ (AirF.g1 o).length = 58 ∧ (AirF.g2 o).length = 32 ∧
    (AirF.g3 o).length = 4 := by
  simp [AirF.g0, AirF.g1, AirF.g2, AirF.g3]

/-- **The permutation rows over `F`.** -/
theorem perm_F (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!)
    {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) {BS : ℕ} {S : ℕ → F}
    (hS : ∀ i, i < 4 → Rep BS s[317 + i]! (S i)) (hBS : BS ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (permW s) (AirF.horner α ((AirF.g0 (oF s)).map (S 0 * ·) ++
      (AirF.g1 (oF s)).map (S 1 * ·) ++ (AirF.g2 (oF s)).map (S 2 * ·) ++ (AirF.g3 (oF s)).map (S 3 * ·))) := by
  have lo : ∀ c, c ≤ 73 → ∀ l, l < 16 → Rep 0x10000000000000000 (oW s c l) (oF s (c + l)) := fun c hc l hl => by
    have := rep_o ho (j := c + l) (by omega)
    rwa [← Nat.add_assoc] at this
  have lo0 : ∀ l, l < 16 → Rep 0x10000000000000000 (oW s 0 l) (oF s l) := fun l hl => by
    have := lo 0 (by omega) l hl; rwa [Nat.zero_add] at this
  have E : (0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100) : ℕ) ≤ 0x100000000000000000000 := by
    norm_num
  have z := rep_zero.mono (C := 0xffffffff00000001 + (0x10000000000000000 + 0xffffffff0000000100)) (by norm_num)
  have r0 := rep_rowW ho ha (L := extW (oW s 0)) (Y := AirF.ext (oF s))
    (fun l hl => rep_ext lo0 (by norm_num) hl) (by norm_num) z le_rfl 0 16 (by norm_num) (by norm_num)
  have r1 := rep_rowW ho ha (lo 16 (by norm_num)) (by norm_num) r0 le_rfl 16 32 (by norm_num) (by norm_num)
  have r2 := rep_rowW ho ha (lo 32 (by norm_num)) (by norm_num) r1 le_rfl 32 48 (by norm_num) (by norm_num)
  have r3 := rep_rowW ho ha (lo 48 (by norm_num)) (by norm_num) r2 le_rfl 48 64 (by norm_num) (by norm_num)
  have m0 := rep_match ho ha r3 le_rfl 80 0 (by norm_num) (by norm_num)
  have t0 := rep_dot2 (rep_zero) (rep_powA ha 68 (by norm_num)) (hS 0 (by norm_num)) m0 (by norm_num) (by norm_num)
    hBS E
  obtain ⟨p1, p2⟩ := rep_pL ho ha 22 le_rfl
  have q0 := rep_rowW ho ha (L := pP s) p1 (by norm_num) p2 le_rfl 86 38 (by norm_num) (by norm_num)
  have q1 := rep_rowW ho ha (lo 38 (by norm_num)) (by norm_num) q0 le_rfl 102 64 (by norm_num) (by norm_num)
  have m1 := rep_match ho ha q1 le_rfl 80 54 (by norm_num) (by norm_num)
  have t1 := rep_dot2 t0 (rep_powA ha 58 (by norm_num)) (hS 1 (by norm_num)) m1 (by norm_num) (by norm_num) hBS E
  have u0 := rep_rowW ho ha lo0 (by norm_num) z le_rfl 118 16 (by norm_num) (by norm_num)
  have u1 := rep_rowW ho ha (lo 16 (by norm_num)) (by norm_num) u0 le_rfl 134 32 (by norm_num) (by norm_num)
  have t2 := rep_dot2 t1 (rep_powA ha 32 (by norm_num)) (hS 2 (by norm_num)) u1 (by norm_num) (by norm_num) hBS E
  have m3 := rep_match ho ha z le_rfl 76 44 (by norm_num) (by norm_num)
  have t3 := rep_dot2 t2 (rep_powA ha 4 (by norm_num)) (hS 3 (by norm_num)) m3 (by norm_num) (by norm_num) hBS E
  refine t3.congr ?_
  obtain ⟨l0, l1, l2, l3⟩ := g_len (oF s)
  rw [← hF_zero, hF_append, hF_append, hF_append, hF_close, hF_close, hF_close, hF_close, l0, l1, l2, l3,
    hF_zero]
  simp only [AirF.g0, AirF.g1, AirF.g2, AirF.g3, ← hF_zero, hF_append, Nat.zero_add]

end

end Refine
