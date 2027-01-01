import GkrKeccak.Spec

/-! Proofs of the claims of phases 2 and 3. This module is constructive: it uses no
`Classical.choice` and no native evaluation. -/
namespace GkrKeccak

theorem phase2_claims : Spec.Phase2Claims where
  mask_partial_sums := ZK.all_partial_sums_match
  stream_opening_hvzk g guard s hr w hw :=
    ⟨ZK.simulatorShift g guard s hr w, ZK.stream_opening_perfect_hvzk g guard s hr w hw⟩
  witness_indistinguishable g guard hr a b ha hb :=
    ⟨ZK.witnessShift g guard a b, ZK.stream_opening_witness_indistinguishable g guard hr a b ha hb⟩
  fixed_claim_hvzk := ZK.fixed_claim_simulator
  hvzk_protocol_field := ProtocolField.hvzk_counts_E192

section
open ZK.BinarySpace ZK.Char2Field ProtocolField RingSwitch PairedOpening Piop

theorem phase3_claims : Spec.Phase3Claims where
  rabin := rabin_64
  modulus_irreducible := ⟨rfl, P64_irreducible⟩
  field_K := ⟨⟨inferInstance⟩, K64.space_card, K64.word_injective, mul_inv_cancel, K64.frob_64,
    cubic_no_root_in_K64⟩
  field_E := ⟨⟨inferInstance⟩, ⟨inferInstance⟩, E192.space_card, mul_inv_cancel, E192.frob_192,
    E192.extension.1, E192.basis⟩
  field_matches_rust := ⟨K64.mul_matches_rust, K64.square_matches_rust, E192.mul_matches_rust,
    E192.frob_64, E192.inv_matches_rust⟩
  generator_orbit := ⟨⟨rfl, rfl, rfl⟩, E192.gen_orbit_valid⟩
  ring_switch_complete f g r := ⟨ringWeight_completeness E192.gen_orbit_valid.1 f g r,
    ringWeight_eq_phi f g r⟩
  moore_row_survives _ h :=
    have ⟨p, b, survives, _⟩ :=
      moore_row_survives E192.gen_orbit_valid.1 E192.gen_orbit_valid.2 h
    ⟨p, b, survives⟩
  ring_switch_sound := ring_switch_sound_E192
  paired_batch := ⟨fun _ _ _ _ => paired_complete rfl rfl rfl rfl, paired_eval_sound_E192⟩
  paired_opening_error := paired_opening_error_E192
  root_event_union events := by
    have h := roots_union_bound events
    rwa [E192.space_card] at h
  degree_grid := degree_grid
  degree_bounds := ⟨depth32_piop_below_2_neg_170, blueprint_piop_below_2_neg_150,
    indexed_piop_below_2_neg_150⟩
  l1_bound p hp events positive charge failure wrapper opening :=
    root_events_l1_bound_E192 p hp events positive charge failure wrapper opening
  sphincs_binding H pk msg sig d ok := by
    obtain ⟨valid, unique, top, layers⟩ := Sphincs.sphincs_verify_extract H pk msg sig d ok
    exact ⟨valid, unique, top, fun j nodes path =>
      ⟨Sphincs.fixed_ends_eq H _ (d j) (valid j).1 nodes, layers j nodes path⟩⟩

end
end GkrKeccak
