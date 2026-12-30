/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertTT3LongBC0
public import XYXAvoid.CertTT3LongS2
import XYXAvoid.CertTT3LongBaseBC0A -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem bc0_p2_c0 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 0).take 125) = true := rfl
private theorem bc0_p2_c1 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 125).take 125) = true := rfl
private theorem bc0_p2_c2 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 250).take 125) = true := rfl
private theorem bc0_p2_c3 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 375).take 125) = true := rfl
private theorem bc0_p2_c4 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 500).take 125) = true := rfl
private theorem bc0_p2_c5 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 625).take 125) = true := rfl
private theorem bc0_p2_c6 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 750).take 125) = true := rfl
private theorem bc0_p2_c7 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 875).take 125) = true := rfl
private theorem bc0_p2_c8 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List2).drop 1000).take 125) = true := rfl
private theorem bc0_p2_c9 : checkBC0ToS2Slice fdecSmallTbl s2Tree ((bc0List2).drop 1125) = true := rfl
theorem bc0_to_s2_p2_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List2 = true :=
  checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 0 125 bc0_p2_c0 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 125 125 bc0_p2_c1 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 250 125 bc0_p2_c2 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 375 125 bc0_p2_c3 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 500 125 bc0_p2_c4 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 625 125 bc0_p2_c5 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 750 125 bc0_p2_c6 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 875 125 bc0_p2_c7 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List2) 1000 125 bc0_p2_c8 (bc0_p2_c9)))))))))

private theorem bc0_p3_c0 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 0).take 125) = true := rfl
private theorem bc0_p3_c1 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 125).take 125) = true := rfl
private theorem bc0_p3_c2 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 250).take 125) = true := rfl
private theorem bc0_p3_c3 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 375).take 125) = true := rfl
private theorem bc0_p3_c4 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 500).take 125) = true := rfl
private theorem bc0_p3_c5 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 625).take 125) = true := rfl
private theorem bc0_p3_c6 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 750).take 125) = true := rfl
private theorem bc0_p3_c7 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 875).take 125) = true := rfl
private theorem bc0_p3_c8 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List3).drop 1000).take 125) = true := rfl
private theorem bc0_p3_c9 : checkBC0ToS2Slice fdecSmallTbl s2Tree ((bc0List3).drop 1125) = true := rfl
theorem bc0_to_s2_p3_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List3 = true :=
  checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 0 125 bc0_p3_c0 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 125 125 bc0_p3_c1 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 250 125 bc0_p3_c2 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 375 125 bc0_p3_c3 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 500 125 bc0_p3_c4 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 625 125 bc0_p3_c5 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 750 125 bc0_p3_c6 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 875 125 bc0_p3_c7 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List3) 1000 125 bc0_p3_c8 (bc0_p3_c9)))))))))

end XYXAvoid
