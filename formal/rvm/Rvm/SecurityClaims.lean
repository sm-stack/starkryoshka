import Rvm.AirEquiv
import Rvm.AirSkip
import Rvm.ProductionChildren
import Rvm.ProductionShrink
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
    ⟨fun _ => Digits.digits_sound, fun _ => Digits.short_sound, fun _ _ => Digits.work_sound,
      fun _ => Digits.base_element_iff, fun _ _ _ => Digits.index_narrow_sound⟩
  restarts_and_capacity_sound :=
    ⟨fun _ _ valid restarts =>
        ⟨fun _ row _ => marked_at_point_eq_row valid restarts row,
          fun r _ => marked_at_point_eq_mle valid restarts r,
          (hash_end_exact valid restarts).1, (hash_end_exact valid restarts).2,
          fun _ => restart_capacity_reset valid restarts,
          fun _ => normal_transcript_capacity_carry valid⟩,
      fun _ _ => Machine.air_id_tag_injective⟩
  compiled_machines_metadata_valid := compiled_machines_valid
  aggregate_k2_k4_commit_sound_complete_and_separated :=
    ⟨⟨rfl, fun _ _ _ _ => production_commit2_sound, pair rfl production_commit2_complete⟩,
      ⟨rfl, fun _ _ _ _ => production_commit4_sound, quad rfl production_commit4_complete⟩,
      fun _ _ _ _ _ => production_domain_separation,
      List.forall_mem_cons.2 ⟨fun _ _ _ _ => production_folds_compress.1,
        List.forall_mem_singleton.2 fun _ _ _ _ => production_folds_compress.2⟩⟩
  chips_iff_contracts _ nodup :=
    ⟨fun _ _ _ reads => ⟨fun enough => Chips.gate_chip_iff_row nodup enough reads,
        fun enough => Chips.dot_chip_iff_row nodup enough reads⟩,
      fun _ => ⟨Chips.sbox_chip_iff_seventh nodup, Chips.fixed_chip_iff nodup,
        Chips.digits_chip_iff nodup⟩,
      fun _ => Chips.constant_chip_iff_base nodup⟩
  row_constraint_batches_82_equations := Bus.row_constraint_eq_batch
  rust_air_symbolic_equiv := rust_air_symbolic_equiv
  native_skips_exact :=
    ⟨fun _ restarts _ => native_skip_exact restarts, fun _ _ => skip_exact_on_rows,
      skip_conditions_needed⟩
  fold_rows_sound _ _ _ _ _ _ := Chips.fold_rows
  poseidon2_three_rows_iff _ nodup enough :=
    ⟨fun _ _ _ => ⟨Poseidon2.three_rows_trace nodup enough, fun trace => trace.output.1⟩,
      Poseidon2.poseidon2_three_rows_iff nodup enough⟩
  logup_memory_coherent :=
    ⟨fun _ _ ne _ => Bus.tuple_fingerprint_distinct ne, fun _ _ valid restarts =>
      ⟨fun _ _ _ _ => Bus.memory_address_injective valid, fun _ _ _ =>
        ⟨fun _ _ => Trace.accepted_of_constraints valid restarts, fun h =>
          ⟨fun _ => h.memory_bus_coherent, h.fixed_cells, fun _ => h.public_cells, fun _ hi => by
            rw [h.constant_word hi]
            exact Ef.ofBase_isBase _⟩⟩⟩⟩
  logup_sound_without_separation :=
    ⟨fun _ _ => Bus.tuples_cancel_of_betas, fun _ _ valid restarts _ _ _ _ =>
      Trace.accepted_of_bivariate_constraints valid restarts⟩
  merkle_chain_sound :=
    ⟨fun _ _ _ hm hn => ⟨(generator_levels hm).1, (generator_levels hm).2 _ hn⟩,
      fun _ _ _ _ _ h => ⟨fun _ _ _ => h.chain_sound,
        fun _ canonical absorbs _ _ _ => h.alone canonical absorbs,
        fun _ => h.compression_chain_ends⟩⟩
  accepted_trace_sound _ _ _ _ _ h :=
    ⟨fun _ => h.gate_row, fun _ => h.dot_row, fun _ low high _ => h.digit_row low high,
      fun _ => h.sbox_row, fun _ => h.equality_row, fun _ => h.permutation, h.program_digest,
      fun _ low block _ => h.extension_fold_row low block,
      fun _ low block _ => h.base_fold_row low block, fun _ _ _ => FoldRow.Opens.holds,
      fun _ => h.slice_satisfies⟩
  transcript_tape_sound :=
    ⟨fun _ _ _ _ _ h _ => h.transcript_tape,
      fun tape _ _ _ start => transcriptInput_segment tape start⟩
  accepted_trace_commits _ _ :=
    ⟨fun h => ⟨h.program_digest, accepted_commits2 h⟩,
      fun h => ⟨h.program_digest, accepted_commits4 h⟩⟩
  recursive_arithmetic_matches_native :=
    ⟨horner_matches_native, aux_value_matches_native, zerocheck_matches_native,
      eq_table_and_functional_matches_native, sumcheck_matches_native, read_fold_matches_chip,
      zerocheck_equation_iff⟩
  recursive_whir_matches_native l _ s π run :=
    have ⟨before, last, _⟩ := whir_claims_match_native l s π run
    ⟨before, last, fun _ _ _ _ _ => whir_matches_native⟩
  openings_form_one_tree_or_collide _ _ _ _ _ _ _ _ _ := Verifier.Checks.openings_consistent
  aggregation_rows_enforce_regular :=
    ⟨frobenius_isBase, fun _ _ _ le => outside_rows_iff le, fun check _ _ _ =>
      check_rows_iff_regular check⟩
  recursive_verifier_sound _ _ _ _ _ _ _ _ _ _ _ := recursive_verifier_sound
  legacy_recursive_verifier_sound _ _ _ _ _ _ _ _ _ _ := legacy_recursive_verifier_sound
  shrink_wrapper_sound :=
    ⟨outer_statement_is_leaf, fun _ _ _ _ _ _ _ _ _ _ => shrink_wrapper_sound⟩
  legacy_shrink_wrapper_sound _ _ _ _ _ _ _ _ _ _ := legacy_shrink_wrapper_sound
  accepted_aggregate_verifies_children _ _ :=
    ⟨accepted_aggregate2_verifies_children, accepted_aggregate4_verifies_children⟩
  accepted_shrink_verifies_aggregate _ _ :=
    ⟨accepted_shrink2_verifies_aggregate, accepted_shrink4_verifies_aggregate⟩

end Rvm
