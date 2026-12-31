import Rvm.Drift
import Rvm.Spec.Claims

/-! The proof of `Spec.ConstructiveClaims`. `Audit.lean` rejects this module if any
part of it depends on `Classical.choice`. -/
namespace Rvm

open Soundness

theorem constructive_security_claims : Spec.ConstructiveClaims where
  statement_id_gate _ := Iff.rfl
  pack_roundtrip_and_injective :=
    ⟨fun _ _ _ _ h₀ h₁ h₂ h₃ =>
        have ⟨lt, le, eq⟩ := pack_word_lt_P h₀ h₁ h₂ h₃
        ⟨Nat.lt_trans lt le, eq⟩,
      fun _ => unpack_pack, fun _ _ => pack_injective, pack_unpack⟩
  production_chunks_canonical := production_chunks_canonical
  batch_binding_and_domain_separation _ :=
    ⟨fun _ _ _ => batch_binding, fun _ _ _ _ _ _ _ h k =>
      have ⟨collision, extract⟩ := batch_domain_separation h k
      ⟨_, extract, collision⟩⟩
  budget_aggregate_layers_exact :=
    ⟨⟨aggregate2_layer_exact.2.1, aggregate2_layer_exact.2.2.1⟩,
      ⟨aggregate4_layer_exact.2.1, aggregate4_layer_exact.2.2.1⟩⟩
  budget_k2_all_225_pairs_admitted :=
    ⟨rfl, by decide +kernel, aggregate2_all_pairs_admitted⟩
  budget_k2_worst_case := ⟨_, aggregate2_worst_pair⟩
  budget_k4_all_83521_quads_admitted :=
    ⟨rfl, by decide +kernel, aggregate4_all_quads_admitted⟩
  budget_k4_worst_case := ⟨_, aggregate4_worst_quad⟩
  budget_refusals_k2_and_k4 :=
    ⟨⟨single_chain_bridge_refused_k2.1, single_chain_bridge_refused_k2.2,
        single_chain_bridge_refused_k4⟩,
      weak_first_proofs_refused_k4, leanpcs_end_to_end_refused_k4,
      fun _ => leanpcs_client_refused_k4⟩
  rust_lean_drift_sample_matches :=
    ⟨compiled_digits_agree, compiled_capacity_agrees, compiled_hash_end_agrees, fun i hi =>
      ⟨compiled_selectors_agree.1 i hi, compiled_selectors_agree.2 i hi⟩⟩

end Rvm
