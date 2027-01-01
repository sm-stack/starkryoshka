import GkrKeccak.Spec

/-! Proof of the claims of phase 1. They use the `bv_decide` certificates of `GadgetProofs` and
`Layout`. -/
namespace GkrKeccak

theorem phase1_claims : Spec.Phase1Claims where
  checked_add64 := ⟨checked_add64_sound, checked_add64_complete⟩
  assert_le64 := assert_le64_iff
  word96_canonical := word96_canonical
  checked_add96 := ⟨checked_add96_sound, checked_add96_complete⟩
  assert_le96 := assert_le96_iff
  select := ⟨select_standard_sound, select_compact_sound⟩
  frontier_step := frontier_step_write_logic_sound
  xor_pack_public := xor_pack_public_iff
  fixtures_cover_constraints c := ⟨c.tag_lt, compiled_fixtures_cover_constraints c⟩
  frontier_is_tree H := ⟨empty_frontier H, merkle_frontier_append_preserves H,
    merkle_frontier_root_eq_tree_root H, merkle_frontier_close_eq_full_tree H⟩
  frontier_binding H B z := extract_frontier_collision_sound H B z
  collisions_exist := ⟨bound_collision, node_collision⟩
  entry_layout log lo hi :=
    ⟨fun t h =>
      have ⟨disjoint, decodes⟩ := Layout.entry_no_overflow_and_disjoint log lo hi t h
      ⟨disjoint, decodes, Layout.entry_nonzero log lo hi t h⟩,
      Layout.entry_injective log lo hi⟩
  entry_degrees log lo hi :=
    have ⟨ranges, degrees⟩ := Layout.ranges_width_bound log lo hi
    ⟨ranges, degrees, fun j => Layout.extra_output_address_in_bounds log j lo hi⟩
  zk_layout_disjoint l lo hi :=
    ⟨(ZkLayout.active_masks_within_limb_block l lo hi).1, fun i il ih =>
      ZkLayout.disjoint_quadrant_no_overlap l i lo hi il ih⟩

end GkrKeccak
