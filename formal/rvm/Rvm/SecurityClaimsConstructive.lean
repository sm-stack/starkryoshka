import Rvm.Drift
import Rvm.Spec.Claims

/-! The proof of `Spec.ConstructiveClaims`. `Audit.lean` rejects this module if any
part of it depends on `Classical.choice`. -/
namespace Rvm

open Soundness

theorem constructive_security_claims : Spec.ConstructiveClaims where
  statement_id_gate _ := Iff.rfl
  pack_roundtrip_and_injective :=
    ⟨fun _ _ _ _ => pack_word_lt_P, fun _ => unpack_pack, fun _ _ => pack_injective, pack_unpack⟩
  model_constants_match_rust :=
    have ⟨modulus, half, hash, transcript, leaf, leaf16, node, batch, generator, id, vkey, _⟩ :=
      compiled_constants_agree
    ⟨modulus, half, hash, transcript, leaf, leaf16, node, batch, generator, id, vkey,
      by decide +kernel⟩
  aggregate_commit_slices_canonical := aggregate_commit_slices_canonical
  aggregate_commit_slices_pin_cells := aggregate_commit_slices_pin_cells
  batch_binding_and_domain_separation _ :=
    ⟨fun _ _ _ => batch_binding, fun _ _ _ _ _ _ _ => batch_domain_separation⟩
  budget_aggregate_layers_exact := ⟨aggregate2_layer_exact, aggregate4_layer_exact⟩
  budget_k2_all_225_pairs_admitted :=
    ⟨rfl, by decide +kernel, aggregate2_all_pairs_admitted⟩
  budget_k2_worst_case := aggregate2_worst_pair
  budget_k4_all_83521_quads_admitted :=
    ⟨rfl, by decide +kernel, aggregate4_all_quads_admitted⟩
  budget_k4_worst_case := aggregate4_worst_quad
  budget_refusals_k2_and_k4 :=
    ⟨⟨single_chain_bridge_refused_k2.1, single_chain_bridge_refused_k2.2,
        single_chain_bridge_refused_k4⟩,
      weak_first_proofs_refused_k4, leanpcs_end_to_end_refused_k4,
      fun _ => leanpcs_client_refused_k4⟩
  budget_k2_single_chain_bridge_fits := ⟨admitted2_split, single_chain_bridge_fits_k2⟩
  soundcalc_outward_rounding_and_work :=
    ⟨fun b => ⟨Soundcalc.invRoot_sq_ge b, Soundcalc.invRoot_tight b⟩,
      fun _ _ _ _ _ _ _ h => ⟨Soundcalc.miss_mono h, Soundcalc.listSize_mono h,
        Soundcalc.errorLinear_mono h, Soundcalc.errorPowers_mono h⟩,
      fun _ pos => ⟨fun _ _ => Soundcalc.WhirConfig.whirUnionAt_mono pos,
        fun _ => Soundcalc.WhirConfig.whirUnionAt_le_whirUnion pos⟩,
      fun _ _ _ pos root strict =>
        ⟨strict.factor_lt root, strict.miss_lt_one, Soundcalc.rho_lt_miss_sq pos root⟩,
      fun _ _ _ _ _ => Soundcalc.errorLinearGamma_le,
      Soundcalc.WhirConfig.exactListSizeSq_le, fun _ _ _ => Soundcalc.WhirConfig.excluded_ge,
      fun m b _ _ _ _ => Soundcalc.WhirConfig.conservative_ge m b,
      fun w h => ⟨Soundcalc.grinding_count w, Soundcalc.grinding_prob_eq h⟩⟩
  soundcalc_rvm_layers_derived :=
    have ⟨⟨blocks, paths⟩, two, four⟩ := Soundcalc.aggregate_permutations_exact
    ⟨rfl, fun s hs => ⟨Soundcalc.all_rvm_schedules_valid s hs, fun i hi =>
        ⟨(Soundcalc.all_rvm_schedules_valid s hs).1.radius i hi |>.1,
          Soundcalc.rvm_roots_exact s hs i hi⟩⟩,
      ⟨Soundcalc.aggBridgeN22_derived, Soundcalc.aggShrinkN20_derived,
        Soundcalc.singleBridgeN22_derived, Soundcalc.shrinkN20_derived,
        Soundcalc.aggBridgePcs_derived⟩,
      ⟨Soundcalc.aggregateLayer2_derived.1, Soundcalc.aggregateLayer2_derived.2,
        Soundcalc.aggregateLayer4_derived.1, Soundcalc.aggregateLayer4_derived.2⟩,
      Soundcalc.agg_johnson_m_optimal,
      ⟨blocks, paths, blocks ▸ paths ▸ two, blocks ▸ paths ▸ four⟩,
      Soundcalc.rvm_sizes_agree⟩
  soundcalc_binary_openings :=
    ⟨fun _ => Soundcalc.binary_outward, Soundcalc.opening_roots_exact,
      fun b => ⟨Soundcalc.uniqueMiss_radius b, fun _ _ => Soundcalc.strictJbr_iff_uniqueMiss⟩,
      Soundcalc.bytecode_levels_valid, Soundcalc.openings_valid,
      fun _ h => ⟨h.radius.1, h.radius.2.1⟩⟩
  soundcalc_budget_derived :=
    ⟨⟨rfl, Soundcalc.dual_schedules_valid⟩, Soundcalc.all_profiles_derived.1,
      Soundcalc.all_profiles_derived.2, Soundcalc.all_layers_derived,
      Soundcalc.fullHeightClient_is_max, fun s _ _ => Soundcalc.dedicatedError_mono s,
      Soundcalc.dual_johnson_m_optimal⟩
  rust_lean_drift_sample_matches :=
    ⟨compiled_digits_agree, compiled_capacity_agrees, compiled_hash_end_agrees, fun i hi =>
      ⟨compiled_selectors_agree.1 i hi, compiled_selectors_agree.2 i hi⟩,
      compiled_tree_hashes_agree, compiled_path_agrees, compiled_batches_agree⟩
  rust_lean_chips_match := compiled_chips_agree
  rust_lean_poseidon2_matches := ⟨compiled_permutation_rows_agree, compiled_permutation_agrees⟩
  rust_lean_lookups_match :=
    ⟨compiled_public_sum_agrees, compiled_terms_agree.1, compiled_terms_agree.2, fun i hi =>
      ⟨compiled_lookups_agree.1 i hi, compiled_lookups_agree.2 i hi⟩⟩
  rust_lean_constraint_matches := compiled_constraint_agrees
  child_key_and_schedule_fit :=
    ⟨child_key_fits.1, child_schedule_rounds, child_key_fits.2⟩
  aggregate_keys_fit := aggregate_keys_fit
  ood_filter_exponents := ood_exponents
  child_ports_are_transcript_cells := child_ports_are_transcript_cells
  rust_lean_verifier_matches :=
    ⟨compiled_verifier_formulas_agree, compiled_outer_statement_agrees,
      compiled_extension_leaf_agrees, compiled_transcript_agrees, compiled_zerocheck_agrees,
      compiled_query_agrees, compiled_terminal_agrees.1, compiled_terminal_agrees.2,
      compiled_sample_regular⟩

end Rvm
