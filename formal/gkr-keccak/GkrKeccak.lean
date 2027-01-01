import GkrKeccak.GadgetProofs
import GkrKeccak.Collision
import GkrKeccak.Frontier
import GkrKeccak.Layout
import GkrKeccak.ZkLayout
import GkrKeccak.Simulator
import GkrKeccak.PiopSoundness
import GkrKeccak.RingSwitch
import GkrKeccak.PairedOpening
import GkrKeccak.Sphincs
import GkrKeccak.ProtocolField
import GkrKeccak.Spec
import GkrKeccak.SecurityClaims
import GkrKeccak.SecurityClaimsConstructive

#print axioms GkrKeccak.checked_add64_sound
#print axioms GkrKeccak.checked_add64_complete
#print axioms GkrKeccak.assert_le64_iff
#print axioms GkrKeccak.word96_canonical
#print axioms GkrKeccak.checked_add96_sound
#print axioms GkrKeccak.checked_add96_complete
#print axioms GkrKeccak.assert_le96_iff
#print axioms GkrKeccak.select_standard_sound
#print axioms GkrKeccak.select_compact_sound
#print axioms GkrKeccak.frontier_step_write_logic_sound
#print axioms GkrKeccak.xor_pack_public_sound
#print axioms GkrKeccak.xor_pack_public_iff
#print axioms GkrKeccak.Constraint.tag_lt
#print axioms GkrKeccak.compiled_fixtures_cover_constraints

#print axioms GkrKeccak.Extracted.imp
#print axioms GkrKeccak.Extracted.elim
#print axioms GkrKeccak.distinct_pair_sound
#print axioms GkrKeccak.first_some_sound
#print axioms GkrKeccak.eq_or_collision
#print axioms GkrKeccak.not_collision_of_injective
#print axioms GkrKeccak.collision_of_length_lt
#print axioms GkrKeccak.collision_of_enum
#print axioms GkrKeccak.bound_collision
#print axioms GkrKeccak.node_collision

#print axioms GkrKeccak.empty_frontier
#print axioms GkrKeccak.merkle_frontier_root_eq_tree_root
#print axioms GkrKeccak.merkle_frontier_append_preserves
#print axioms GkrKeccak.merkle_frontier_close_eq_full_tree
#print axioms GkrKeccak.extract_tree_collision_sound
#print axioms GkrKeccak.merkle_tree_binding
#print axioms GkrKeccak.extract_bound_collision_sound
#print axioms GkrKeccak.merkle_frontier_root_bound_no_inflation
#print axioms GkrKeccak.extract_frontier_collision_sound
#print axioms GkrKeccak.merkle_frontier_root_bound_binding
#print axioms GkrKeccak.merkle_frontier_root_bound_no_inflation_of_injective
#print axioms GkrKeccak.bound_not_injective

#print axioms GkrKeccak.Layout.entry_no_overflow_and_disjoint
#print axioms GkrKeccak.Layout.top_bit_reached
#print axioms GkrKeccak.Layout.entry_nonzero
#print axioms GkrKeccak.Layout.entry_injective
#print axioms GkrKeccak.Layout.ranges_width_bound
#print axioms GkrKeccak.Layout.extra_output_address_in_bounds

#print axioms GkrKeccak.ZkLayout.block_index_bijective
#print axioms GkrKeccak.ZkLayout.active_masks_within_limb_block
#print axioms GkrKeccak.ZkLayout.geometry
#print axioms GkrKeccak.ZkLayout.disjoint_quadrant_no_overlap
#print axioms GkrKeccak.ZkLayout.extend_point_annihilates_witness_quadrants

-- Phase 2
#print axioms GkrKeccak.ZK.add_zero
#print axioms GkrKeccak.ZK.add_cancel
#print axioms GkrKeccak.ZK.add_left_cancel
#print axioms GkrKeccak.ZK.translate_eq
#print axioms GkrKeccak.ZK.add_apply
#print axioms GkrKeccak.ZK.zero_apply
#print axioms GkrKeccak.ZK.neg_eq
#print axioms GkrKeccak.ZK.sub_eq_add
#print axioms GkrKeccak.ZK.mul_zero
#print axioms GkrKeccak.ZK.zero_mul
#print axioms GkrKeccak.ZK.mul_one
#print axioms GkrKeccak.ZK.add_mul
#print axioms GkrKeccak.ZK.scale_inv
#print axioms GkrKeccak.ZK.GF8.extension
#print axioms GkrKeccak.ZK.char2_ext3_nonvacuous
#print axioms GkrKeccak.ZK.perm_unique
#print axioms GkrKeccak.ZK.bijection_preserves_count
#print axioms GkrKeccak.ZK.transcript_count_eq

#print axioms GkrKeccak.ZK.innovation_boolean_sum_zero
#print axioms GkrKeccak.ZK.all_partial_sums_match
#print axioms GkrKeccak.ZK.quadratic_shift
#print axioms GkrKeccak.ZK.step_linear
#print axioms GkrKeccak.ZK.round_message_bijection
#print axioms GkrKeccak.ZK.stream_coupling
#print axioms GkrKeccak.ZK.sumcheck_stream_perfect_zk
#print axioms GkrKeccak.ZK.masked_chi_identity

#print axioms GkrKeccak.ZK.linear_surjection_bijection
#print axioms GkrKeccak.ZK.pad_polynomials_vanish_on_queries
#print axioms GkrKeccak.ZK.Linear.zero
#print axioms GkrKeccak.ZK.Linear.preserve_kernel
#print axioms GkrKeccak.ZK.Opening.recover_fold_messages
#print axioms GkrKeccak.ZK.Opening.row_compensation
#print axioms GkrKeccak.ZK.Opening.lane_compensation
#print axioms GkrKeccak.ZK.Opening.index_cross_zero
#print axioms GkrKeccak.ZK.Opening.table_claim
#print axioms GkrKeccak.ZK.Opening.row_sum_upper
#print axioms GkrKeccak.ZK.Opening.kernel_complement_blinding

#print axioms GkrKeccak.ZK.dummy_consistent
#print axioms GkrKeccak.ZK.stream_opening_witness_indistinguishable
#print axioms GkrKeccak.ZK.stream_opening_perfect_hvzk
#print axioms GkrKeccak.ZK.perfect_hvzk_counts
#print axioms GkrKeccak.ZK.mix_shaped_iff
#print axioms GkrKeccak.ZK.fixed_claim_simulator

-- Phase 3
#print axioms GkrKeccak.Piop.distinct_roots
#print axioms GkrKeccak.Piop.polynomial_root_count
#print axioms GkrKeccak.Piop.root_event_bound
#print axioms GkrKeccak.Piop.count_or
#print axioms GkrKeccak.Piop.roots_union_bound
#print axioms GkrKeccak.Piop.Space.length_prod
#print axioms GkrKeccak.Piop.Space.length_pi
#print axioms GkrKeccak.Piop.Space.countP_bijection
#print axioms GkrKeccak.Piop.Space.countP_fst
#print axioms GkrKeccak.Piop.RootEvent.lift_bad
#print axioms GkrKeccak.Piop.TwoStage.count_le
#print axioms GkrKeccak.Piop.TwoStage.events_degree
#print axioms GkrKeccak.Piop.TwoStage.events_cover
#print axioms GkrKeccak.Piop.TwoStage.union_bound
#print axioms GkrKeccak.Piop.depth32_piop_below_2_neg_170
#print axioms GkrKeccak.Piop.blueprint_piop_below_2_neg_150
#print axioms GkrKeccak.Piop.indexed_piop_below_2_neg_150
#print axioms GkrKeccak.Piop.composed_gkr_keccak_l1_bound
#print axioms GkrKeccak.Piop.pinned_l1_bound
#print axioms GkrKeccak.Piop.root_events_l1_bound
#print axioms GkrKeccak.Piop.degree_grid

#print axioms GkrKeccak.RingSwitch.eq_iff_add_eq_zero
#print axioms GkrKeccak.RingSwitch.sum_congr
#print axioms GkrKeccak.RingSwitch.sum_zero
#print axioms GkrKeccak.RingSwitch.sum_add
#print axioms GkrKeccak.RingSwitch.mul_sum
#print axioms GkrKeccak.RingSwitch.sum_comm
#print axioms GkrKeccak.RingSwitch.sum_append
#print axioms GkrKeccak.RingSwitch.sum_mul_index
#print axioms GkrKeccak.RingSwitch.sum_single
#print axioms GkrKeccak.RingSwitch.lsum_add
#print axioms GkrKeccak.RingSwitch.mul_lsum
#print axioms GkrKeccak.RingSwitch.sum_lsum
#print axioms GkrKeccak.RingSwitch.sq_add
#print axioms GkrKeccak.RingSwitch.sq_mul
#print axioms GkrKeccak.RingSwitch.sq_ne_zero
#print axioms GkrKeccak.RingSwitch.frob_zero
#print axioms GkrKeccak.RingSwitch.frob_one
#print axioms GkrKeccak.RingSwitch.frob_add
#print axioms GkrKeccak.RingSwitch.frob_mul
#print axioms GkrKeccak.RingSwitch.frob_pow
#print axioms GkrKeccak.RingSwitch.frob_add_exp
#print axioms GkrKeccak.RingSwitch.frob_sum
#print axioms GkrKeccak.RingSwitch.frob_prod
#print axioms GkrKeccak.RingSwitch.frob_lsum
#print axioms GkrKeccak.RingSwitch.frob_ne_zero
#print axioms GkrKeccak.RingSwitch.frob_ne
#print axioms GkrKeccak.RingSwitch.frob_injective
#print axioms GkrKeccak.RingSwitch.frob_conj
#print axioms GkrKeccak.RingSwitch.eval_append
#print axioms GkrKeccak.RingSwitch.eval_range
#print axioms GkrKeccak.RingSwitch.polyEval_eq_eval
#print axioms GkrKeccak.RingSwitch.phi_eq_coefficients
#print axioms GkrKeccak.RingSwitch.frob_inner
#print axioms GkrKeccak.RingSwitch.ringTarget_eq_expanded
#print axioms GkrKeccak.RingSwitch.ringTarget_add
#print axioms GkrKeccak.RingSwitch.ringTarget_eq_iff
#print axioms GkrKeccak.RingSwitch.ringTarget_blocks
#print axioms GkrKeccak.RingSwitch.frob_block
#print axioms GkrKeccak.RingSwitch.row_eq_frob_eval
#print axioms GkrKeccak.RingSwitch.moore_rows_not_all_vanish
#print axioms GkrKeccak.RingSwitch.moore_row_survives
#print axioms GkrKeccak.RingSwitch.GF64.gf2_64_orbit_certified
#print axioms GkrKeccak.RingSwitch.GF64.rust_square_orbit
#print axioms GkrKeccak.RingSwitch.transfer_orbit_hom
#print axioms GkrKeccak.RingSwitch.phi_add
#print axioms GkrKeccak.RingSwitch.phi_zero
#print axioms GkrKeccak.RingSwitch.phi_lsum
#print axioms GkrKeccak.RingSwitch.phi_mul_bit
#print axioms GkrKeccak.RingSwitch.ringWeight_eq_phi
#print axioms GkrKeccak.RingSwitch.ringWeight_completeness
#print axioms GkrKeccak.RingSwitch.eval_pair
#print axioms GkrKeccak.RingSwitch.ring_switch_bad_count
#print axioms GkrKeccak.RingSwitch.ring_switch_bad_fraction
#print axioms GkrKeccak.RingSwitch.ring_switch_root_events
#print axioms GkrKeccak.RingSwitch.ring_switch_sound
#print axioms GkrKeccak.RingSwitch.ring_switch_sound_gen

#print axioms GkrKeccak.PairedOpening.pairedEval_functional
#print axioms GkrKeccak.PairedOpening.paired_complete
#print axioms GkrKeccak.PairedOpening.paired_diff_factor
#print axioms GkrKeccak.PairedOpening.paired_eval_bad_count
#print axioms GkrKeccak.PairedOpening.paired_eval_bad_fraction
#print axioms GkrKeccak.PairedOpening.paired_eval_root_events
#print axioms GkrKeccak.PairedOpening.paired_batch_on_coins
#print axioms GkrKeccak.PairedOpening.paired_opening_error_bound
#print axioms GkrKeccak.PairedOpening.paired_opening_root_split

#print axioms GkrKeccak.Sphincs.chain_iter_compose
#print axioms GkrKeccak.Sphincs.chain_complete
#print axioms GkrKeccak.Sphincs.cond_chain_eq
#print axioms GkrKeccak.Sphincs.cond_chain_eq_chain_iter
#print axioms GkrKeccak.Sphincs.fixed_ends_eq
#print axioms GkrKeccak.Sphincs.target_sum_no_dominance
#print axioms GkrKeccak.Sphincs.Binding.no_collision
#print axioms GkrKeccak.Sphincs.not_binding
#print axioms GkrKeccak.Sphincs.extract_layer_collision_sound
#print axioms GkrKeccak.Sphincs.layer_binding
#print axioms GkrKeccak.Sphincs.encoding_unique
#print axioms GkrKeccak.Sphincs.sphincs_verify_extract
#print axioms GkrKeccak.Sphincs.sphincs_verify_sound

#print axioms GkrKeccak.ProtocolField.Poly2.zero_add
#print axioms GkrKeccak.ProtocolField.Poly2.add_comm
#print axioms GkrKeccak.ProtocolField.Poly2.add_assoc
#print axioms GkrKeccak.ProtocolField.Poly2.add_self
#print axioms GkrKeccak.ProtocolField.Poly2.mul_add
#print axioms GkrKeccak.ProtocolField.Poly2.add_mul
#print axioms GkrKeccak.ProtocolField.Poly2.mul_zero
#print axioms GkrKeccak.ProtocolField.Poly2.zero_mul
#print axioms GkrKeccak.ProtocolField.Poly2.mul_one
#print axioms GkrKeccak.ProtocolField.Poly2.one_mul
#print axioms GkrKeccak.ProtocolField.Poly2.mul_assoc
#print axioms GkrKeccak.ProtocolField.Poly2.mul_comm
#print axioms GkrKeccak.ProtocolField.Poly2.deg_mul
#print axioms GkrKeccak.ProtocolField.Poly2.mul_ne_zero
#print axioms GkrKeccak.ProtocolField.Poly2.mul_eq_zero_iff
#print axioms GkrKeccak.ProtocolField.Poly2.euclidean_division
#print axioms GkrKeccak.ProtocolField.Poly2.polyExtGcd_spec
#print axioms GkrKeccak.ProtocolField.QuotField.cls_eq_iff
#print axioms GkrKeccak.ProtocolField.QuotField.cls_rem
#print axioms GkrKeccak.ProtocolField.QuotField.cls_add
#print axioms GkrKeccak.ProtocolField.QuotField.cls_mul
#print axioms GkrKeccak.ProtocolField.frob_eq_pow
#print axioms GkrKeccak.ProtocolField.QuotField.frob_deg
#print axioms GkrKeccak.ProtocolField.frob_mul_index
#print axioms GkrKeccak.ProtocolField.frob_gcd
#print axioms GkrKeccak.ProtocolField.rabin_64
#print axioms GkrKeccak.ProtocolField.P64_irreducible
#print axioms GkrKeccak.ProtocolField.K64.word_injective
#print axioms GkrKeccak.ProtocolField.K64.frob_64
#print axioms GkrKeccak.ProtocolField.K64.space_card
#print axioms GkrKeccak.ProtocolField.cubic_no_root_in_K64
#print axioms GkrKeccak.ProtocolField.Cubic.mul_adj
#print axioms GkrKeccak.ProtocolField.Cubic.norm_eq_zero_iff
#print axioms GkrKeccak.ProtocolField.K64.mul_matches_rust
#print axioms GkrKeccak.ProtocolField.reduce_matches_rust
#print axioms GkrKeccak.ProtocolField.K64.square_matches_rust
#print axioms GkrKeccak.ProtocolField.E192.extension
#print axioms GkrKeccak.ProtocolField.E192.basis
#print axioms GkrKeccak.ProtocolField.E192.mul_matches_rust
#print axioms GkrKeccak.ProtocolField.E192.rust_vectors
#print axioms GkrKeccak.ProtocolField.E192.frob_64
#print axioms GkrKeccak.ProtocolField.E192.frob_192
#print axioms GkrKeccak.ProtocolField.E192.inv_matches_rust
#print axioms GkrKeccak.ProtocolField.E192.gen_orbit_valid
#print axioms GkrKeccak.ProtocolField.E192.space_card
#print axioms GkrKeccak.ProtocolField.ring_switch_sound_E192
#print axioms GkrKeccak.ProtocolField.paired_eval_sound_E192
#print axioms GkrKeccak.ProtocolField.paired_opening_error_E192
#print axioms GkrKeccak.ProtocolField.root_events_l1_bound_E192
#print axioms GkrKeccak.ProtocolField.hvzk_counts_E192
#print axioms GkrKeccak.ProtocolField.protocol_field_nonvacuous

-- The claims of `GkrKeccak.Spec`
#print axioms GkrKeccak.phase1_claims
#print axioms GkrKeccak.phase2_claims
#print axioms GkrKeccak.phase3_claims
