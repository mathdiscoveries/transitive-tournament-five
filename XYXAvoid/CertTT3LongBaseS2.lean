/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertB5SSolsTree
public import XYXAvoid.CertTT3LongS2
import XYXAvoid.CertTT3LongBaseBr6 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem s2_p0_c0 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 0).take 80) = true := rfl
private theorem s2_p0_c1 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 80).take 80) = true := rfl
private theorem s2_p0_c2 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 160).take 80) = true := rfl
private theorem s2_p0_c3 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 240).take 80) = true := rfl
private theorem s2_p0_c4 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 320).take 80) = true := rfl
private theorem s2_p0_c5 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 400).take 80) = true := rfl
private theorem s2_p0_c6 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 480).take 80) = true := rfl
private theorem s2_p0_c7 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 560).take 80) = true := rfl
private theorem s2_p0_c8 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 640).take 80) = true := rfl
private theorem s2_p0_c9 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 720).take 80) = true := rfl
private theorem s2_p0_c10 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 800).take 80) = true := rfl
private theorem s2_p0_c11 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 880).take 80) = true := rfl
private theorem s2_p0_c12 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 960).take 80) = true := rfl
private theorem s2_p0_c13 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 1040).take 80) = true := rfl
private theorem s2_p0_c14 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List0).drop 1120).take 80) = true := rfl
private theorem s2_p0_c15 : checkS2Slice fdecSmallTbl sSolsTree s2Tree ((s2List0).drop 1200) = true := rfl
theorem s2_p0_ok : checkS2Slice fdecSmallTbl sSolsTree s2Tree s2List0 = true :=
  checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 0 80 s2_p0_c0 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 80 80 s2_p0_c1 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 160 80 s2_p0_c2 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 240 80 s2_p0_c3 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 320 80 s2_p0_c4 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 400 80 s2_p0_c5 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 480 80 s2_p0_c6 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 560 80 s2_p0_c7 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 640 80 s2_p0_c8 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 720 80 s2_p0_c9 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 800 80 s2_p0_c10 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 880 80 s2_p0_c11 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 960 80 s2_p0_c12 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 1040 80 s2_p0_c13 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List0) 1120 80 s2_p0_c14 (s2_p0_c15)))))))))))))))

private theorem s2_p1_c0 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 0).take 80) = true := rfl
private theorem s2_p1_c1 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 80).take 80) = true := rfl
private theorem s2_p1_c2 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 160).take 80) = true := rfl
private theorem s2_p1_c3 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 240).take 80) = true := rfl
private theorem s2_p1_c4 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 320).take 80) = true := rfl
private theorem s2_p1_c5 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 400).take 80) = true := rfl
private theorem s2_p1_c6 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 480).take 80) = true := rfl
private theorem s2_p1_c7 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 560).take 80) = true := rfl
private theorem s2_p1_c8 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 640).take 80) = true := rfl
private theorem s2_p1_c9 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 720).take 80) = true := rfl
private theorem s2_p1_c10 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 800).take 80) = true := rfl
private theorem s2_p1_c11 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 880).take 80) = true := rfl
private theorem s2_p1_c12 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 960).take 80) = true := rfl
private theorem s2_p1_c13 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 1040).take 80) = true := rfl
private theorem s2_p1_c14 : checkS2Slice fdecSmallTbl sSolsTree s2Tree (((s2List1).drop 1120).take 80) = true := rfl
private theorem s2_p1_c15 : checkS2Slice fdecSmallTbl sSolsTree s2Tree ((s2List1).drop 1200) = true := rfl
theorem s2_p1_ok : checkS2Slice fdecSmallTbl sSolsTree s2Tree s2List1 = true :=
  checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 0 80 s2_p1_c0 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 80 80 s2_p1_c1 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 160 80 s2_p1_c2 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 240 80 s2_p1_c3 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 320 80 s2_p1_c4 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 400 80 s2_p1_c5 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 480 80 s2_p1_c6 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 560 80 s2_p1_c7 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 640 80 s2_p1_c8 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 720 80 s2_p1_c9 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 800 80 s2_p1_c10 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 880 80 s2_p1_c11 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 960 80 s2_p1_c12 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 1040 80 s2_p1_c13 (checkS2Slice_drop_step fdecSmallTbl sSolsTree s2Tree (s2List1) 1120 80 s2_p1_c14 (s2_p1_c15)))))))))))))))

end XYXAvoid
