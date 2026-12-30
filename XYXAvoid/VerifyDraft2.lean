/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid
public import XYXAvoid.MaxLean

/-!
# Axiom audit for `XYXAvoid.Draft2` (616 explicitly listed theorems and lemmas)

Prints the kernel axioms of the 616 explicitly listed public theorems and
lemmas in the import closure of `XYXAvoid.Draft2`, one module at a time in
dependency order (excluding `Sanity.lean`, public non-theorem declarations,
and compiler-generated auxiliary theorems such as `*.eq_1`).
`XYXAvoid.Draft2` declares nothing itself and only imports `XYXAvoid` and
`XYXAvoid.MaxLean`, so this file imports those two directly and the audit
stays inside the root module's import closure.
A clean audit shows only `propext`, `Classical.choice` and `Quot.sound`:
never `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any other
axiom.
-/

-- Basic.lean (34)
#print axioms XYXAvoid.isFactor_iff_isInfix
#print axioms XYXAvoid.isFactor_refl
#print axioms XYXAvoid.isFactor_trans
#print axioms XYXAvoid.isFactor_append_left
#print axioms XYXAvoid.isFactor_append_right
#print axioms XYXAvoid.isFactor_of_prefix
#print axioms XYXAvoid.isFactor_map
#print axioms XYXAvoid.isFactor_length_le
#print axioms XYXAvoid.isFactor_iff_exists_idx
#print axioms XYXAvoid.isFactor_of_extract
#print axioms XYXAvoid.prefixOf_length
#print axioms XYXAvoid.prefixOf_getElem
#print axioms XYXAvoid.prefixOf_prefix_of_le
#print axioms XYXAvoid.isFactorInf_iff_exists_prefix
#print axioms XYXAvoid.isFactorInf_of_prefix
#print axioms XYXAvoid.isFactorInf_map
#print axioms XYXAvoid.occursDigraph_of_isFactor
#print axioms XYXAvoid.occursDigraph_of_prefix
#print axioms XYXAvoid.occursDigraphInf_of_prefix
#print axioms XYXAvoid.not_avoidable2_of_forall_len
#print axioms XYXAvoid.occursDigraph_map
#print axioms XYXAvoid.occursDigraphInf_map
#print axioms XYXAvoid.occursDigraph_map_not_iff
#print axioms XYXAvoid.occursDigraph_of_cube
#print axioms XYXAvoid.occursDigraphInf_of_cube
#print axioms XYXAvoid.occurs_of_hom
#print axioms XYXAvoid.occursInf_of_hom
#print axioms XYXAvoid.avoidsInf_of_hom
#print axioms XYXAvoid.avoidable2_of_hom
#print axioms XYXAvoid.avoidable2_of_subgraph
#print axioms XYXAvoid.avoidable2_of_emb
#print axioms XYXAvoid.avoidable2_iff_of_iso
#print axioms XYXAvoid.tt_k_avoidable2_of_tt5
#print axioms XYXAvoid.tt_not_avoidable2_of_le

-- Morphisms.lean (52)
#print axioms XYXAvoid.applyMorph_nil
#print axioms XYXAvoid.applyMorph_cons
#print axioms XYXAvoid.applyMorph_singleton
#print axioms XYXAvoid.applyMorph_append
#print axioms XYXAvoid.applyMorph_ne_nil
#print axioms XYXAvoid.applyMorph_length_ge
#print axioms XYXAvoid.applyMorph_prefix_of_prefix
#print axioms XYXAvoid.applyMorph_isFactor
#print axioms XYXAvoid.iterMorph_zero
#print axioms XYXAvoid.iterMorph_succ
#print axioms XYXAvoid.iterMorph_append
#print axioms XYXAvoid.iterMorph_comm
#print axioms XYXAvoid.iterMorph_ne_nil
#print axioms XYXAvoid.iterMorph_prefix_step
#print axioms XYXAvoid.iterMorph_prefix_le
#print axioms XYXAvoid.iterMorph_length_lt_succ
#print axioms XYXAvoid.lt_iterMorph_length
#print axioms XYXAvoid.getElem_eq_of_prefix
#print axioms XYXAvoid.fixedPoint_eq_iterMorph_getElem
#print axioms XYXAvoid.fixedPoint_prefix_eq
#print axioms XYXAvoid.fixedPoint_prefix_take
#print axioms XYXAvoid.fixedPoint_isFactorInf_of_iter
#print axioms XYXAvoid.lt_applyMorph_prefix_length
#print axioms XYXAvoid.applyMorphInf_eq_getElem
#print axioms XYXAvoid.applyMorphInf_prefix_eq
#print axioms XYXAvoid.applyMorphInf_prefix_take
#print axioms XYXAvoid.applyMorphInf_isFactorInf_of_prefix
#print axioms XYXAvoid.applyMorph_isFactorInf
#print axioms XYXAvoid.fB5_nonempty
#print axioms XYXAvoid.fB5_prolongable
#print axioms XYXAvoid.b5_iter_lengths
#print axioms XYXAvoid.b5_prefix_17
#print axioms XYXAvoid.tau_nonempty
#print axioms XYXAvoid.U_prefix_100
#print axioms XYXAvoid.fNar_nonempty
#print axioms XYXAvoid.fNar_prolongable
#print axioms XYXAvoid.nar_iter_lengths
#print axioms XYXAvoid.nar_prefix_13
#print axioms XYXAvoid.alpha_nonempty
#print axioms XYXAvoid.beta_nonempty
#print axioms XYXAvoid.gamma_nonempty
#print axioms XYXAvoid.W_alpha_prefix_19
#print axioms XYXAvoid.W_beta_prefix_19
#print axioms XYXAvoid.U_prefix_7
#print axioms XYXAvoid.U_prefix_9
#print axioms XYXAvoid.U_prefix_13
#print axioms XYXAvoid.C3_occurs_U_prefix7
#print axioms XYXAvoid.C3_occurs_U
#print axioms XYXAvoid.TT3_occurs_U_prefix9
#print axioms XYXAvoid.TT3_occurs_U
#print axioms XYXAvoid.TT4_occurs_U_prefix13
#print axioms XYXAvoid.TT4_occurs_U

-- Descent.lean (28)
#print axioms XYXAvoid.applyMorph_injective_of_prefixCode
#print axioms XYXAvoid.applyMorph_injective_of_suffixCode
#print axioms XYXAvoid.fB5_isSuffixCode
#print axioms XYXAvoid.applyMorph_fB5_injective
#print axioms XYXAvoid.fB5_image_length_bounds
#print axioms XYXAvoid.fB5_iter3_expanding
#print axioms XYXAvoid.iterMorph_fB5_3_length_ge
#print axioms XYXAvoid.fNar_isSuffixCode
#print axioms XYXAvoid.applyMorph_fNar_injective
#print axioms XYXAvoid.alpha_isSuffixCode
#print axioms XYXAvoid.applyMorph_alpha_injective
#print axioms XYXAvoid.gamma_isPrefixCode
#print axioms XYXAvoid.applyMorph_gamma_injective
#print axioms XYXAvoid.tau_image_length_bounds
#print axioms XYXAvoid.tau_injective_letters
#print axioms XYXAvoid.validB5_tail
#print axioms XYXAvoid.validB5_of_append_left
#print axioms XYXAvoid.validB5_of_append_right
#print axioms XYXAvoid.validB5_of_isFactor
#print axioms XYXAvoid.validB5_applyMorph_fB5
#print axioms XYXAvoid.validB5_iterMorph_fB5
#print axioms XYXAvoid.validB5_of_isFactorInf_b5
#print axioms XYXAvoid.fB5_strictly_expanding_on_validB5
#print axioms XYXAvoid.applyMorph_tau_injective_on_validB5
#print axioms XYXAvoid.applyMorph_tau_injective_on_b5_factors
#print axioms XYXAvoid.well_founded_descent_soundness
#print axioms XYXAvoid.xyx_descent_soundness
#print axioms XYXAvoid.freeze_or_desub_soundness

-- Tournaments.lean (20)
#print axioms XYXAvoid.isFactor_of_checkFactorAt
#print axioms XYXAvoid.checkTT3Tree_sound
#print axioms XYXAvoid.checkC3Tree_sound
#print axioms XYXAvoid.tt3CertTree_valid
#print axioms XYXAvoid.c3CertTree_valid
#print axioms XYXAvoid.tt3_unavoidable_17
#print axioms XYXAvoid.tt3_not_avoidable2
#print axioms XYXAvoid.c3_unavoidable_17
#print axioms XYXAvoid.c3_not_avoidable2
#print axioms XYXAvoid.mem_dedupPairs
#print axioms XYXAvoid.mem_xyxPairs_of_isFactor
#print axioms XYXAvoid.hasTT3_of_occurs
#print axioms XYXAvoid.hasC3_of_occurs
#print axioms XYXAvoid.w16Sharp_length
#print axioms XYXAvoid.hasTT3_w16Sharp
#print axioms XYXAvoid.hasC3_w16Sharp
#print axioms XYXAvoid.tt3_sharp_16
#print axioms XYXAvoid.c3_sharp_16
#print axioms XYXAvoid.tt_k_avoidable2_of_U_avoids_tt5
#print axioms XYXAvoid.tt_k_avoidability_threshold

-- Census.lean (83)
#print axioms XYXAvoid.mem_gt_of_isStrictlySorted
#print axioms XYXAvoid.nodup_of_isStrictlySorted
#print axioms XYXAvoid.mergeCheck_sound
#print axioms XYXAvoid.pow2_eq
#print axioms XYXAvoid.packBits_lt
#print axioms XYXAvoid.hasBit_packBits
#print axioms XYXAvoid.packBits_hasBit
#print axioms XYXAvoid.mask_eq_of_hasBit
#print axioms XYXAvoid.arcOfIdx_ne
#print axioms XYXAvoid.idxOfArc_arcOfIdx
#print axioms XYXAvoid.arcOfIdx_idxOfArc
#print axioms XYXAvoid.maskToDigraph_digraphToMask_adj
#print axioms XYXAvoid.exists_mask_iso
#print axioms XYXAvoid.perm4_left_inv
#print axioms XYXAvoid.perm4_right_inv
#print axioms XYXAvoid.perm4Equiv_injective
#print axioms XYXAvoid.perm4_surj
#print axioms XYXAvoid.permArcInv_permArc
#print axioms XYXAvoid.permArc_permArcInv
#print axioms XYXAvoid.hasBit_permMask
#print axioms XYXAvoid.hasBit_permMask_permArc
#print axioms XYXAvoid.permArc_idxOfArc
#print axioms XYXAvoid.permMask_id
#print axioms XYXAvoid.permMask_inv
#print axioms XYXAvoid.permMask_comp
#print axioms XYXAvoid.canon4Val_lt
#print axioms XYXAvoid.canon4_le_permMask
#print axioms XYXAvoid.exists_permMask_eq_canon4
#print axioms XYXAvoid.canon4_eq_self_of_le
#print axioms XYXAvoid.canon4_permMask
#print axioms XYXAvoid.mem_dedupNat
#print axioms XYXAvoid.nodup_dedupNat
#print axioms XYXAvoid.canon218Nat_length
#print axioms XYXAvoid.canon218Nat_lt
#print axioms XYXAvoid.canon218Nat_nodup
#print axioms XYXAvoid.canon218Nat_canonical
#print axioms XYXAvoid.canon218Nat_orbit_sum
#print axioms XYXAvoid.canon218List_map_val
#print axioms XYXAvoid.canon218List_nodup
#print axioms XYXAvoid.canon218Finset_card
#print axioms XYXAvoid.canon4_eq_self_of_mem_canon218
#print axioms XYXAvoid.orbitFinset_card_eq_orbitListNat
#print axioms XYXAvoid.orbitFinset_disjoint
#print axioms XYXAvoid.biUnion_orbitFinset_eq_univ
#print axioms XYXAvoid.canon4_mem_canon218
#print axioms XYXAvoid.image_canon4_eq_canon218
#print axioms XYXAvoid.card_all_classes_4
#print axioms XYXAvoid.card_classes_4
#print axioms XYXAvoid.subMaskFast_eq_subMask
#print axioms XYXAvoid.embedsMask_iff_bool
#print axioms XYXAvoid.embedsMask_refl
#print axioms XYXAvoid.subMask_iff_hasBit
#print axioms XYXAvoid.embedsMask_trans
#print axioms XYXAvoid.embedsMask_of_perm_left
#print axioms XYXAvoid.embedsMask_of_perm_right
#print axioms XYXAvoid.embedsMask_iff_nonempty_emb
#print axioms XYXAvoid.G2_embeds_G7
#print axioms XYXAvoid.G3_embeds_G8
#print axioms XYXAvoid.min7_antichain
#print axioms XYXAvoid.max5_antichain
#print axioms XYXAvoid.no_min7_embeds_max5
#print axioms XYXAvoid.avoidWits12_valid
#print axioms XYXAvoid.unavoidWits205_valid
#print axioms XYXAvoid.avoid12_nodup
#print axioms XYXAvoid.unavoid205_nodup
#print axioms XYXAvoid.avoid12_length
#print axioms XYXAvoid.unavoid205_length
#print axioms XYXAvoid.canon217_covered
#print axioms XYXAvoid.avoid12_subset_canon217
#print axioms XYXAvoid.unavoid205_subset_canon217
#print axioms XYXAvoid.not_above_and_below
#print axioms XYXAvoid.isAboveMin7_of_mem_avoid12
#print axioms XYXAvoid.isBelowMax5_of_mem_unavoid205
#print axioms XYXAvoid.canon218_mem_tail_of_nonempty
#print axioms XYXAvoid.mask4_dichotomy
#print axioms XYXAvoid.avoidableClasses4_map_val
#print axioms XYXAvoid.card_avoidable_classes
#print axioms XYXAvoid.card_unavoidable_classes
#print axioms XYXAvoid.arcCount_ge_9_of_avoidable
#print axioms XYXAvoid.all_le8_arcs_unavoidable
#print axioms XYXAvoid.card_avoidable_9_arcs
#print axioms XYXAvoid.four_var_classification
#print axioms XYXAvoid.four_var_le8_unavoidable

-- TreeCheck.lean (2)
#print axioms XYXAvoid.list_all_drop_step
#print axioms XYXAvoid.bool_and4_true

-- TreeCore.lean (29)
#print axioms XYXAvoid.occursDigraph_tt5Minus_adj_iff
#print axioms XYXAvoid.avoidsDigraph_tt5Minus_adj_iff
#print axioms XYXAvoid.bitsWord_length
#print axioms XYXAvoid.bitsWord_getElem
#print axioms XYXAvoid.sliceBits_lt
#print axioms XYXAvoid.testBit_sliceBits
#print axioms XYXAvoid.testBit_lt_two_pow_false
#print axioms XYXAvoid.bitsWord_extend_false
#print axioms XYXAvoid.bitsWord_extend_true
#print axioms XYXAvoid.bitsWord_concat
#print axioms XYXAvoid.isFactor_bitsWord_sliceBits
#print axioms XYXAvoid.isFactor_of_checkArcBits
#print axioms XYXAvoid.bitsWord_ne_nil_of_pos
#print axioms XYXAvoid.checkLeaf4_sound
#print axioms XYXAvoid.checkLeaf5Minus_sound
#print axioms XYXAvoid.checkPreorder_sound
#print axioms XYXAvoid.forall_prefix_split
#print axioms XYXAvoid.forall_occurs_of_prefix_false
#print axioms XYXAvoid.wordToBitsAux_eq
#print axioms XYXAvoid.testBit_wordToBits
#print axioms XYXAvoid.wordToBits_eq_sliceBits_of_extract
#print axioms XYXAvoid.sweepLb_sound
#print axioms XYXAvoid.sweepLa_sound
#print axioms XYXAvoid.sweepRo_sound
#print axioms XYXAvoid.hasAdjEdge_of_isFactor
#print axioms XYXAvoid.mem_keys_of_lookup_eq_some
#print axioms XYXAvoid.lookup_and_mem_of_hasAdjEdge
#print axioms XYXAvoid.avoidsDigraph_TT4_of_checkSharp
#print axioms XYXAvoid.avoidsDigraph_TT5Minus_of_checkSharp

-- SharpCheck.lean (2)
#print axioms XYXAvoid.checkMasksValidKeys_drop_step
#print axioms XYXAvoid.checkNoTT5MinusBitKeys_drop_step

-- SharpCore.lean (6)
#print axioms XYXAvoid.sweepLbBit_sound
#print axioms XYXAvoid.sweepLaBit_sound
#print axioms XYXAvoid.sweepRoBit_sound
#print axioms XYXAvoid.hasAdjBit_of_isFactor
#print axioms XYXAvoid.avoidsDigraph_TT4_of_checkSharpBit
#print axioms XYXAvoid.avoidsDigraph_TT5Minus_of_checkSharpBit

-- TT5Check.lean (8)
#print axioms XYXAvoid.genFacsB5Aux_add
#print axioms XYXAvoid.checkShort4ColSlice_drop_step
#print axioms XYXAvoid.checkShortTT34Keys_drop_step
#print axioms XYXAvoid.checkInit8Slice_drop_step
#print axioms XYXAvoid.checkBr6X2Slice_drop_step
#print axioms XYXAvoid.checkS2Slice_drop_step
#print axioms XYXAvoid.checkBC0ToS2Slice_drop_step
#print axioms XYXAvoid.checkSSolsSlice_drop_step

-- CertTT4P0.lean (3)
#print axioms XYXAvoid.treeOkTT4_000
#print axioms XYXAvoid.treeOkTT4_0010
#print axioms XYXAvoid.treeOkTT4_0011

-- CertTT4P1.lean (2)
#print axioms XYXAvoid.treeOkTT4_0100
#print axioms XYXAvoid.treeOkTT4_0101

-- CertTT4P2.lean (2)
#print axioms XYXAvoid.treeOkTT4_0110
#print axioms XYXAvoid.treeOkTT4_0111

-- CertTT5M02P0.lean (3)
#print axioms XYXAvoid.treeOkTT5M02_000
#print axioms XYXAvoid.treeOkTT5M02_0010
#print axioms XYXAvoid.treeOkTT5M02_0011

-- CertTT5M02P1.lean (2)
#print axioms XYXAvoid.treeOkTT5M02_0100
#print axioms XYXAvoid.treeOkTT5M02_0101

-- CertTT5M02P2.lean (2)
#print axioms XYXAvoid.treeOkTT5M02_0110
#print axioms XYXAvoid.treeOkTT5M02_0111

-- CertTT5M03P0.lean (3)
#print axioms XYXAvoid.treeOkTT5M03_000
#print axioms XYXAvoid.treeOkTT5M03_0010
#print axioms XYXAvoid.treeOkTT5M03_0011

-- CertTT5M03P1.lean (2)
#print axioms XYXAvoid.treeOkTT5M03_0100
#print axioms XYXAvoid.treeOkTT5M03_0101

-- CertTT5M03P2.lean (2)
#print axioms XYXAvoid.treeOkTT5M03_0110
#print axioms XYXAvoid.treeOkTT5M03_0111

-- CertTT5M04P0.lean (3)
#print axioms XYXAvoid.treeOkTT5M04_000
#print axioms XYXAvoid.treeOkTT5M04_00100
#print axioms XYXAvoid.treeOkTT5M04_00101

-- CertTT5M04P1.lean (2)
#print axioms XYXAvoid.treeOkTT5M04_00110
#print axioms XYXAvoid.treeOkTT5M04_00111

-- CertTT5M04P2.lean (2)
#print axioms XYXAvoid.treeOkTT5M04_01000
#print axioms XYXAvoid.treeOkTT5M04_01001

-- CertTT5M04P3.lean (2)
#print axioms XYXAvoid.treeOkTT5M04_01010
#print axioms XYXAvoid.treeOkTT5M04_01011

-- CertTT5M04P4.lean (2)
#print axioms XYXAvoid.treeOkTT5M04_01100
#print axioms XYXAvoid.treeOkTT5M04_01101

-- CertTT5M04P5.lean (2)
#print axioms XYXAvoid.treeOkTT5M04_01110
#print axioms XYXAvoid.treeOkTT5M04_01111

-- CertTT5M13P0.lean (3)
#print axioms XYXAvoid.treeOkTT5M13_000
#print axioms XYXAvoid.treeOkTT5M13_0010
#print axioms XYXAvoid.treeOkTT5M13_0011

-- CertTT5M13P1.lean (2)
#print axioms XYXAvoid.treeOkTT5M13_0100
#print axioms XYXAvoid.treeOkTT5M13_0101

-- CertTT5M13P2.lean (2)
#print axioms XYXAvoid.treeOkTT5M13_0110
#print axioms XYXAvoid.treeOkTT5M13_0111

-- CertTT5M14P0.lean (3)
#print axioms XYXAvoid.treeOkTT5M14_000
#print axioms XYXAvoid.treeOkTT5M14_0010
#print axioms XYXAvoid.treeOkTT5M14_0011

-- CertTT5M14P1.lean (2)
#print axioms XYXAvoid.treeOkTT5M14_0100
#print axioms XYXAvoid.treeOkTT5M14_0101

-- CertTT5M14P2.lean (2)
#print axioms XYXAvoid.treeOkTT5M14_0110
#print axioms XYXAvoid.treeOkTT5M14_0111

-- CertTT5M24P0.lean (3)
#print axioms XYXAvoid.treeOkTT5M24_000
#print axioms XYXAvoid.treeOkTT5M24_0010
#print axioms XYXAvoid.treeOkTT5M24_0011

-- CertTT5M24P1.lean (2)
#print axioms XYXAvoid.treeOkTT5M24_0100
#print axioms XYXAvoid.treeOkTT5M24_0101

-- CertTT5M24P2.lean (2)
#print axioms XYXAvoid.treeOkTT5M24_0110
#print axioms XYXAvoid.treeOkTT5M24_0111

-- CertB5SSolsTree.lean (2)
#print axioms XYXAvoid.sSols_tree_match
#print axioms XYXAvoid.sSols_init_ok

-- CertB5SqFree.lean (2)
#print axioms XYXAvoid.b5SqFree_tree_match
#print axioms XYXAvoid.b5SqFree_closed_ok

-- CertB5Tables.lean (6)
#print axioms XYXAvoid.cylSmall_tree_match
#print axioms XYXAvoid.cylSmall_vals_ok
#print axioms XYXAvoid.fdecSmall_tree_match
#print axioms XYXAvoid.fdecSmall_vals_ok
#print axioms XYXAvoid.tauDecPS_tree_match
#print axioms XYXAvoid.tauDecPS_vals_ok

-- CertDomMS0Tree.lean (1)
#print axioms XYXAvoid.domMS0_tree_match

-- CertTT3LongBC0.lean (1)
#print axioms XYXAvoid.bc0_tree_match

-- CertTT3LongBr6.lean (1)
#print axioms XYXAvoid.br6_tree_match

-- CertTT3LongS2.lean (1)
#print axioms XYXAvoid.s2_tree_match

-- CertTT3LongTreesS3.lean (8)
#print axioms XYXAvoid.l0Init_ok
#print axioms XYXAvoid.r0Init_ok
#print axioms XYXAvoid.l0Step_ok
#print axioms XYXAvoid.r0Step_ok
#print axioms XYXAvoid.l0Sets_lens_ok
#print axioms XYXAvoid.r0Sets_lens_ok
#print axioms XYXAvoid.l0Hulls_eq
#print axioms XYXAvoid.r0Hulls_eq

-- CertTauSync.lean (10)
#print axioms XYXAvoid.facs45B5_eq
#print axioms XYXAvoid.tauSync_ok
#print axioms XYXAvoid.short4Col_p0_ok
#print axioms XYXAvoid.short4Col_p1_ok
#print axioms XYXAvoid.short4Col_p2_ok
#print axioms XYXAvoid.shortTT34_complete_ok
#print axioms XYXAvoid.tt3_tree_match
#print axioms XYXAvoid.tt4_tree_match
#print axioms XYXAvoid.tt3_lens_ok
#print axioms XYXAvoid.tt4_lens_ok

-- SharpCert.lean (9)
#print axioms XYXAvoid.sharpOkTT4
#print axioms XYXAvoid.sharpOkTT5M02
#print axioms XYXAvoid.sharpOkTT5M03
#print axioms XYXAvoid.sharpTT5M04_masks_ok
#print axioms XYXAvoid.sharpTT5M04_no_ok
#print axioms XYXAvoid.sharpOkTT5M04
#print axioms XYXAvoid.sharpOkTT5M13
#print axioms XYXAvoid.sharpOkTT5M14
#print axioms XYXAvoid.sharpOkTT5M24

-- PropTT4Min.lean (20)
#print axioms XYXAvoid.tt4_unavoidable_47
#print axioms XYXAvoid.tt4_not_avoidable2
#print axioms XYXAvoid.tt4_sharp_46
#print axioms XYXAvoid.tt5Minus_adj_unavoidable_47
#print axioms XYXAvoid.tt5Minus_adj_not_avoidable2
#print axioms XYXAvoid.tt5Minus_adj_sharp_46
#print axioms XYXAvoid.tt5Minus_02_unavoidable_51
#print axioms XYXAvoid.tt5Minus_02_sharp_50
#print axioms XYXAvoid.tt5Minus_03_unavoidable_51
#print axioms XYXAvoid.tt5Minus_03_sharp_50
#print axioms XYXAvoid.tt5Minus_04_unavoidable_75
#print axioms XYXAvoid.tt5Minus_04_sharp_74
#print axioms XYXAvoid.tt5Minus_13_unavoidable_50
#print axioms XYXAvoid.tt5Minus_13_sharp_49
#print axioms XYXAvoid.tt5Minus_14_unavoidable_51
#print axioms XYXAvoid.tt5Minus_14_sharp_50
#print axioms XYXAvoid.tt5Minus_24_unavoidable_49
#print axioms XYXAvoid.tt5Minus_24_sharp_48
#print axioms XYXAvoid.tt5Minus_all_unavoidable_sharp
#print axioms XYXAvoid.prop_tt4_min_unconditional

-- B5IET.lean (90)
#print axioms XYXAvoid.sqrt5_pos
#print axioms XYXAvoid.sqrt5_sq
#print axioms XYXAvoid.two_lt_sqrt5
#print axioms XYXAvoid.sqrt5_lt_three
#print axioms XYXAvoid.phi_pos
#print axioms XYXAvoid.one_lt_phi
#print axioms XYXAvoid.phi_lt_two
#print axioms XYXAvoid.phi_sq
#print axioms XYXAvoid.phi_cube
#print axioms XYXAvoid.neg_inv_phi
#print axioms XYXAvoid.five_dvd_of_five_dvd_sq
#print axioms XYXAvoid.int_sq_eq_five_mul_sq_aux
#print axioms XYXAvoid.int_sq_eq_five_mul_sq
#print axioms XYXAvoid.int_add_int_mul_phi_eq_zero
#print axioms XYXAvoid.ZPhiS.toReal_zero
#print axioms XYXAvoid.ZPhiS.toReal_add
#print axioms XYXAvoid.ZPhiS.toReal_sub
#print axioms XYXAvoid.ZPhiS.toReal_neg
#print axioms XYXAvoid.ZPhiS.isPos_iff_toReal_pos
#print axioms XYXAvoid.ZPhiS.ltB_iff_toReal_lt
#print axioms XYXAvoid.ZPhiS.leB_iff_toReal_le
#print axioms XYXAvoid.ZPhiS.maxB_toReal
#print axioms XYXAvoid.ZPhiS.minB_toReal
#print axioms XYXAvoid.ZPhiS.absB_toReal
#print axioms XYXAvoid.ZPhiS.mulNegPhi_toReal
#print axioms XYXAvoid.ZPhiS.halfLo_le
#print axioms XYXAvoid.ZPhiS.le_halfHi
#print axioms XYXAvoid.ZPhiS.jLo_toReal
#print axioms XYXAvoid.ZPhiS.jHi_toReal
#print axioms XYXAvoid.ZIv.isEmpty_eq_false_of_mem
#print axioms XYXAvoid.ZIv.mem_inter
#print axioms XYXAvoid.ZIv.mem_add
#print axioms XYXAvoid.ZIv.mem_sub
#print axioms XYXAvoid.ZIv.mem_addPt
#print axioms XYXAvoid.ZIv.mem_subPt
#print axioms XYXAvoid.ZIv.mem_half
#print axioms XYXAvoid.ZIv.mem_hull
#print axioms XYXAvoid.ZIv.minDist_lt_abs
#print axioms XYXAvoid.prefixOf_zero
#print axioms XYXAvoid.prefixOf_succ
#print axioms XYXAvoid.prefixOf_add
#print axioms XYXAvoid.iterMorph_add
#print axioms XYXAvoid.fixedPoint_applyMorph_prefix_isPrefix
#print axioms XYXAvoid.fB5_length_bounds
#print axioms XYXAvoid.b5_zero
#print axioms XYXAvoid.blockStart_zero
#print axioms XYXAvoid.blockStart_succ
#print axioms XYXAvoid.blockStart_strictMono
#print axioms XYXAvoid.blockStart_ge_succ_of_pos
#print axioms XYXAvoid.b5_prefix_blockStart
#print axioms XYXAvoid.exists_block_decomp
#print axioms XYXAvoid.lS_toReal
#print axioms XYXAvoid.lambdaPrime_nil
#print axioms XYXAvoid.lambdaPrime_cons
#print axioms XYXAvoid.lambdaPrime_append
#print axioms XYXAvoid.lambdaS_foldl_toReal
#print axioms XYXAvoid.lambdaS_toReal
#print axioms XYXAvoid.lambdaS_coords
#print axioms XYXAvoid.lambdaPrime_ne_zero_of_ne_nil
#print axioms XYXAvoid.lambdaPrime_fB5_letter
#print axioms XYXAvoid.lambdaPrime_applyMorph_fB5
#print axioms XYXAvoid.pLo_toReal
#print axioms XYXAvoid.pHi_toReal
#print axioms XYXAvoid.cut_chain
#print axioms XYXAvoid.inLetterInterval_unique
#print axioms XYXAvoid.coding_step_inclusion
#print axioms XYXAvoid.b5_prefix_in_letter_interval
#print axioms XYXAvoid.b5_prefix_mem_fullJ
#print axioms XYXAvoid.prefixOf_b5_add_take
#print axioms XYXAvoid.lambdaPrime_prefixOf_occ
#print axioms XYXAvoid.b5_occ_mem_cyl
#print axioms XYXAvoid.b5_occ_mem_lcyl
#print axioms XYXAvoid.isFactorInf_b5_cyl_nonempty
#print axioms XYXAvoid.cylAux_append
#print axioms XYXAvoid.isFactorInf_b5_cylNonEmpty
#print axioms XYXAvoid.occ_b5_of_between
#print axioms XYXAvoid.cyl_dist_lt_abs_lambda_of_not_square
#print axioms XYXAvoid.b5_uvu_opposite_signs_of_not_square
#print axioms XYXAvoid.oppStep_sound
#print axioms XYXAvoid.prop2Iter_sound
#print axioms XYXAvoid.prop2Feasible_sound
#print axioms XYXAvoid.prop3Iter_sound
#print axioms XYXAvoid.prop3Feasible_sound
#print axioms XYXAvoid.fB5_getElem_zero_boundary
#print axioms XYXAvoid.fB5_getElem_one_not_boundary
#print axioms XYXAvoid.b5_block_boundary_iff
#print axioms XYXAvoid.sOf_length_le_one
#print axioms XYXAvoid.pOf_length_le_one
#print axioms XYXAvoid.b5_slice_eq_applyMorph
#print axioms XYXAvoid.fB5_sync_factor

-- CertB5SSolsP0.lean (1)
#print axioms XYXAvoid.sSols_slice0_ok

-- CertB5SSolsP1.lean (1)
#print axioms XYXAvoid.sSols_slice1_ok

-- CertB5SSolsP2.lean (1)
#print axioms XYXAvoid.sSols_slice2_ok

-- CertB5SSolsP3.lean (1)
#print axioms XYXAvoid.sSols_slice3_ok

-- FastChecks.lean (3)
#print axioms XYXAvoid.checkCase1SliceFast_drop_step
#print axioms XYXAvoid.checkCase2SliceFast_drop_step
#print axioms XYXAvoid.checkS3SliceFast_drop_step

-- CertDomMS0P0.lean (1)
#print axioms XYXAvoid.domMS0_vals_p0_ok

-- CertDomMS0P1.lean (1)
#print axioms XYXAvoid.domMS0_vals_p1_ok

-- CertDomMS0P2.lean (1)
#print axioms XYXAvoid.domMS0_vals_p2_ok

-- CertDomMS0P3.lean (1)
#print axioms XYXAvoid.domMS0_vals_p3_ok

-- CertFastTables.lean (12)
#print axioms XYXAvoid.shortsB5Lit_eq
#print axioms XYXAvoid.shortsB5Len3Lit_eq
#print axioms XYXAvoid.shortsB5ShiftLit_eq
#print axioms XYXAvoid.typesB5ShiftLit_eq
#print axioms XYXAvoid.ends2IvsLit_eq
#print axioms XYXAvoid.typesTauIvsLit_eq
#print axioms XYXAvoid.l0SetsAt_ok
#print axioms XYXAvoid.r0SetsAt_ok
#print axioms XYXAvoid.l0HullsAt_ok
#print axioms XYXAvoid.r0HullsAt_ok
#print axioms XYXAvoid.preSlot_tree_match
#print axioms XYXAvoid.preSlot_vals_ok

-- CertTT3LongBaseBC0A.lean (2)
#print axioms XYXAvoid.bc0_to_s2_p0_ok
#print axioms XYXAvoid.bc0_to_s2_p1_ok

-- CertTT3LongBaseBC0B.lean (2)
#print axioms XYXAvoid.bc0_to_s2_p2_ok
#print axioms XYXAvoid.bc0_to_s2_p3_ok

-- CertTT3LongBaseBr6.lean (2)
#print axioms XYXAvoid.br6_x2_p0_ok
#print axioms XYXAvoid.br6_x2_p1_ok

-- CertTT3LongBaseS2.lean (2)
#print axioms XYXAvoid.s2_p0_ok
#print axioms XYXAvoid.s2_p1_ok

-- CertTT3LongInit.lean (4)
#print axioms XYXAvoid.init8_p0_ok
#print axioms XYXAvoid.init8_p1_ok
#print axioms XYXAvoid.init8_p2_ok
#print axioms XYXAvoid.init8_p3_ok

-- B5Sync.lean (52)
#print axioms XYXAvoid.fB5C_eq_fB5
#print axioms XYXAvoid.tauC_eq_tau
#print axioms XYXAvoid.applyC_eq_applyMorph
#print axioms XYXAvoid.getElem_eq_of_eq
#print axioms XYXAvoid.getElem_idx_eq
#print axioms XYXAvoid.NatBST.lookup_mem_keys
#print axioms XYXAvoid.mem_bstToListAcc_of_mem_acc
#print axioms XYXAvoid.lookup_mem_bstToListAcc
#print axioms XYXAvoid.exists_of_bstMatchesList
#print axioms XYXAvoid.testBit_lt_pow_false
#print axioms XYXAvoid.shift_or_inj
#print axioms XYXAvoid.shift_or_lt
#print axioms XYXAvoid.packB5Aux_append
#print axioms XYXAvoid.packB5_append_singleton
#print axioms XYXAvoid.packB5Aux_lt
#print axioms XYXAvoid.packB5_lt
#print axioms XYXAvoid.packB5_lt_of_le
#print axioms XYXAvoid.packB5_injective
#print axioms XYXAvoid.packBinAux_append
#print axioms XYXAvoid.packBin_append_singleton
#print axioms XYXAvoid.packBinAux_pos
#print axioms XYXAvoid.packBin_pos
#print axioms XYXAvoid.packBinAux_lt
#print axioms XYXAvoid.packBin_lt
#print axioms XYXAvoid.packBin_injective
#print axioms XYXAvoid.packSqState_inj
#print axioms XYXAvoid.packSState_inj
#print axioms XYXAvoid.stripPrefix?_eq_some_iff
#print axioms XYXAvoid.stripSuffix?_eq_some_iff
#print axioms XYXAvoid.allFin5_mem
#print axioms XYXAvoid.exactDecAux_complete
#print axioms XYXAvoid.fdec_complete
#print axioms XYXAvoid.tauDec_complete
#print axioms XYXAvoid.lcovAux_complete
#print axioms XYXAvoid.rcovAux_complete
#print axioms XYXAvoid.genFacsB5_complete
#print axioms XYXAvoid.shortsB5_complete
#print axioms XYXAvoid.allM11_complete
#print axioms XYXAvoid.b5_fdec_step
#print axioms XYXAvoid.b5_lcov_step
#print axioms XYXAvoid.b5_rcov_step
#print axioms XYXAvoid.sOf_mem_typesB5
#print axioms XYXAvoid.b5_fB5_desub_xmx
#print axioms XYXAvoid.b5SqFree_no_sol
#print axioms XYXAvoid.b5_squarefree
#print axioms XYXAvoid.cyl_dist_lt_abs_lambda
#print axioms XYXAvoid.b5_uvu_opposite_signs
#print axioms XYXAvoid.lambdaPrime_abs_lt_jSpan
#print axioms XYXAvoid.minDist_nonneg
#print axioms XYXAvoid.sIetFeasible_sound
#print axioms XYXAvoid.sSols_entry_complete
#print axioms XYXAvoid.getSSols_complete

-- TauSync.lean (21)
#print axioms XYXAvoid.tauStart_zero
#print axioms XYXAvoid.tauStart_succ
#print axioms XYXAvoid.tauStart_strictMono
#print axioms XYXAvoid.U_prefix_tauStart
#print axioms XYXAvoid.U_slice_eq_applyMorph
#print axioms XYXAvoid.exists_tau_block_decomp
#print axioms XYXAvoid.applyMorph_tau_length_le
#print axioms XYXAvoid.tau_factor_in_block
#print axioms XYXAvoid.tauCuts_mem_iff
#print axioms XYXAvoid.tauStart_of_tauCuts
#print axioms XYXAvoid.tau_sync_factor
#print axioms XYXAvoid.tau_sync_core_unique
#print axioms XYXAvoid.tau_dec_step
#print axioms XYXAvoid.tau_lcov_step
#print axioms XYXAvoid.tau_rcov_step
#print axioms XYXAvoid.listBoolToBits_testBit
#print axioms XYXAvoid.packBin_eq_packBinBits
#print axioms XYXAvoid.short_xyx_col_and_edge
#print axioms XYXAvoid.no_tt5_5short
#print axioms XYXAvoid.short_tt3_mem_tt3List
#print axioms XYXAvoid.short_tt4_mem_tt4List

-- CertTT3LongS3P0.lean (1)
#print axioms XYXAvoid.s3_slice0_ok

-- CertTT3LongS3P1.lean (1)
#print axioms XYXAvoid.s3_slice1_ok

-- CertTT3LongS3P2.lean (1)
#print axioms XYXAvoid.s3_slice2_ok

-- CertTT3LongS3P3.lean (1)
#print axioms XYXAvoid.s3_slice3_ok

-- CertTT3LongS3P4.lean (1)
#print axioms XYXAvoid.s3_slice4_ok

-- CertTT3LongS3P5.lean (1)
#print axioms XYXAvoid.s3_slice5_ok

-- CertTT3LongS3P6.lean (1)
#print axioms XYXAvoid.s3_slice6_ok

-- CertTT3LongS3P7.lean (1)
#print axioms XYXAvoid.s3_slice7_ok

-- CertCase1.lean (2)
#print axioms XYXAvoid.case1_p0_ok
#print axioms XYXAvoid.case1_p1_ok

-- CertCase2P0.lean (3)
#print axioms XYXAvoid.len3_classification_ok
#print axioms XYXAvoid.len3_no_case2_ok
#print axioms XYXAvoid.case2_p0_ok

-- CertCase2P1.lean (1)
#print axioms XYXAvoid.case2_p1_ok

-- CertCase2P2.lean (1)
#print axioms XYXAvoid.case2_p2_ok

-- CertCase2P3.lean (1)
#print axioms XYXAvoid.case2_p3_ok

-- CertTT3LongMatch.lean (1)
#print axioms XYXAvoid.s3_tree_match

-- TT5Avoid.lean (19)
#print axioms XYXAvoid.tau_extract_aua
#print axioms XYXAvoid.tau_extract_uau
#print axioms XYXAvoid.domMEnds_sound
#print axioms XYXAvoid.domSEnds_sound
#print axioms XYXAvoid.domForSlot_sound
#print axioms XYXAvoid.no_tt5_case1
#print axioms XYXAvoid.tau_extract_u1u2u1
#print axioms XYXAvoid.no_tt5_case2
#print axioms XYXAvoid.feasible8_sound
#print axioms XYXAvoid.feasible2Var_sound
#print axioms XYXAvoid.x2IvCheck_sound
#print axioms XYXAvoid.x2SoundFeasS2_sound
#print axioms XYXAvoid.killX2Desub_sound
#print axioms XYXAvoid.s2_no_solution
#print axioms XYXAvoid.bc0_no_solution
#print axioms XYXAvoid.s3_no_solution
#print axioms XYXAvoid.no_tt3_3long
#print axioms XYXAvoid.U_avoids_tt5
#print axioms XYXAvoid.tt5_avoidable2

-- MaxLean.lean (2)
#print axioms XYXAvoid.thm_tt5_avoid_unconditional
#print axioms XYXAvoid.thm_threshold_unconditional
