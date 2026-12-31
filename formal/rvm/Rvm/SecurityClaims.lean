import Rvm.SecurityClaimsConstructive

/-! The proof of `Spec.AlgebraicClaims`. -/
namespace Rvm

open Spec

private theorem pair {R : Rel} {ports : List LeafPorts} (two : ports.length = 2)
    (h : ∀ C F {s₀ s₁ : Statement}, s₀.Admitted → s₁.Admitted →
      ∃ d a, aggregatePublicHash C [s₀.leaf C, s₁.leaf C] = some d ∧
        R C F (statementWords d) a ∧ ports.map (·.statement a) = [s₀, s₁]) :
    CommitComplete R ports := by
  intro C F ss length ok
  rw [two] at length
  match ss, length with
  | [s₀, s₁], _ => exact h C F (ok s₀ (.head _)) (ok s₁ (.tail _ (.head _)))

private theorem quad {R : Rel} {ports : List LeafPorts} (four : ports.length = 4)
    (h : ∀ C F {s₀ s₁ s₂ s₃ : Statement}, s₀.Admitted → s₁.Admitted → s₂.Admitted →
      s₃.Admitted → ∃ d a,
        aggregatePublicHash C [s₀.leaf C, s₁.leaf C, s₂.leaf C, s₃.leaf C] = some d ∧
        R C F (statementWords d) a ∧ ports.map (·.statement a) = [s₀, s₁, s₂, s₃]) :
    CommitComplete R ports := by
  intro C F ss length ok
  rw [four] at length
  match ss, length with
  | [s₀, s₁, s₂, s₃], _ =>
    exact h C F (ok s₀ (.head _)) (ok s₁ (.tail _ (.head _)))
      (ok s₂ (.tail _ (.tail _ (.head _)))) (ok s₃ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem algebraic_security_claims : Spec.AlgebraicClaims where
  goldilocks_and_cubic_field_sound :=
    ⟨P_prime, fun _ => Fp.mul_inv_cancel, Ef.U_cubed, Ef.no_root, fun _ => Ef.mul_inv_cancel,
      fun _ _ => Ef.mul_eq_zero_iff, fun _ _ _ _ _ _ => Ef.ef_basis_injective,
      fun _ => Ef.quartic_roots_0123⟩
  digits_and_base_element_sound :=
    ⟨fun _ h =>
        have ⟨digits, _, lt, value, _, output, high⟩ := Digits.digits_sound h
        ⟨digits, lt, value, output, high⟩,
      fun _ => Digits.short_sound,
      fun _ _ low top h =>
        have ⟨lt, _, zero⟩ := Digits.work_sound low top h
        ⟨lt, zero⟩,
      fun _ => Digits.base_element_iff, fun _ _ _ => Digits.index_narrow_sound⟩
  restarts_and_capacity_sound :=
    ⟨fun _ _ valid restarts =>
        ⟨fun _ row _ => marked_at_point_eq_row valid restarts row,
          fun r _ => marked_at_point_eq_mle valid restarts r,
          (hash_end_exact valid restarts).2,
          fun _ start row => (restart_capacity_reset valid restarts start row).2.2,
          fun _ pos lt free row => (normal_transcript_capacity_carry valid pos lt free row).2.2⟩,
      fun _ _ => Machine.air_id_tag_injective⟩
  compiled_machines_metadata_valid := compiled_machines_valid
  production_k2_k4_commit_sound_complete_and_separated :=
    ⟨⟨rfl, fun _ _ _ _ => production_commit2_sound, pair rfl production_commit2_complete⟩,
      ⟨rfl, fun _ _ _ _ => production_commit4_sound, quad rfl production_commit4_complete⟩,
      fun _ _ _ _ _ => production_domain_separation,
      List.forall_mem_cons.2 ⟨fun _ _ _ _ => production_folds_compress.1,
        List.forall_mem_singleton.2 fun _ _ _ _ => production_folds_compress.2⟩⟩
  standalone_k2_k4_commit_sound_complete_and_separated :=
    ⟨⟨rfl, fun _ _ _ _ => commit2_compiled_sound, pair rfl commit2_compiled_complete⟩,
      ⟨rfl, fun _ _ _ _ => commit4_compiled_sound, quad rfl commit4_compiled_complete⟩,
      fun _ _ _ _ _ => compiled_domain_separation,
      List.forall_mem_cons.2 ⟨fun _ _ _ _ => compiled_folds_compress (.inr (.inl rfl)),
        List.forall_mem_singleton.2 fun _ _ _ _ => compiled_folds_compress (.inr (.inr rfl))⟩⟩

end Rvm
