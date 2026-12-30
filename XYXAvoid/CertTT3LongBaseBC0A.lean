/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertTT3LongBC0
public import XYXAvoid.CertTT3LongS2
import XYXAvoid.CertFastTables -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem bc0_p0_c0 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 0).take 125) = true := rfl
private theorem bc0_p0_c1 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 125).take 125) = true := rfl
private theorem bc0_p0_c2 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 250).take 125) = true := rfl
private theorem bc0_p0_c3 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 375).take 125) = true := rfl
private theorem bc0_p0_c4 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 500).take 125) = true := rfl
private theorem bc0_p0_c5 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 625).take 125) = true := rfl
private theorem bc0_p0_c6 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 750).take 125) = true := rfl
private theorem bc0_p0_c7 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 875).take 125) = true := rfl
private theorem bc0_p0_c8 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List0).drop 1000).take 125) = true := rfl
private theorem bc0_p0_c9 : checkBC0ToS2Slice fdecSmallTbl s2Tree ((bc0List0).drop 1125) = true := rfl
theorem bc0_to_s2_p0_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List0 = true :=
  checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 0 125 bc0_p0_c0 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 125 125 bc0_p0_c1 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 250 125 bc0_p0_c2 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 375 125 bc0_p0_c3 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 500 125 bc0_p0_c4 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 625 125 bc0_p0_c5 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 750 125 bc0_p0_c6 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 875 125 bc0_p0_c7 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List0) 1000 125 bc0_p0_c8 (bc0_p0_c9)))))))))

private theorem bc0_p1_c0 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 0).take 125) = true := rfl
private theorem bc0_p1_c1 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 125).take 125) = true := rfl
private theorem bc0_p1_c2 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 250).take 125) = true := rfl
private theorem bc0_p1_c3 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 375).take 125) = true := rfl
private theorem bc0_p1_c4 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 500).take 125) = true := rfl
private theorem bc0_p1_c5 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 625).take 125) = true := rfl
private theorem bc0_p1_c6 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 750).take 125) = true := rfl
private theorem bc0_p1_c7 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 875).take 125) = true := rfl
private theorem bc0_p1_c8 : checkBC0ToS2Slice fdecSmallTbl s2Tree (((bc0List1).drop 1000).take 125) = true := rfl
private theorem bc0_p1_c9 : checkBC0ToS2Slice fdecSmallTbl s2Tree ((bc0List1).drop 1125) = true := rfl
theorem bc0_to_s2_p1_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List1 = true :=
  checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 0 125 bc0_p1_c0 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 125 125 bc0_p1_c1 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 250 125 bc0_p1_c2 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 375 125 bc0_p1_c3 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 500 125 bc0_p1_c4 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 625 125 bc0_p1_c5 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 750 125 bc0_p1_c6 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 875 125 bc0_p1_c7 (checkBC0ToS2Slice_drop_step fdecSmallTbl s2Tree (bc0List1) 1000 125 bc0_p1_c8 (bc0_p1_c9)))))))))

end XYXAvoid
