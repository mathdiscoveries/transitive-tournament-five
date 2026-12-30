/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5SSolsTree
import XYXAvoid.CertB5SSolsP0 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem sSols_s1_c0 : checkSSolsSlice (((sSolsList1).drop 0).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c1 : checkSSolsSlice (((sSolsList1).drop 15).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c2 : checkSSolsSlice (((sSolsList1).drop 30).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c3 : checkSSolsSlice (((sSolsList1).drop 45).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c4 : checkSSolsSlice (((sSolsList1).drop 60).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c5 : checkSSolsSlice (((sSolsList1).drop 75).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c6 : checkSSolsSlice (((sSolsList1).drop 90).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c7 : checkSSolsSlice (((sSolsList1).drop 105).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c8 : checkSSolsSlice (((sSolsList1).drop 120).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c9 : checkSSolsSlice (((sSolsList1).drop 135).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c10 : checkSSolsSlice (((sSolsList1).drop 150).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c11 : checkSSolsSlice (((sSolsList1).drop 165).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c12 : checkSSolsSlice (((sSolsList1).drop 180).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c13 : checkSSolsSlice (((sSolsList1).drop 195).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c14 : checkSSolsSlice (((sSolsList1).drop 210).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c15 : checkSSolsSlice (((sSolsList1).drop 225).take 15) sSolsTree = true := rfl
private theorem sSols_s1_c16 : checkSSolsSlice ((sSolsList1).drop 240) sSolsTree = true := rfl
theorem sSols_slice1_ok : checkSSolsSlice sSolsList1 sSolsTree = true :=
  checkSSolsSlice_drop_step sSolsTree (sSolsList1) 0 15 sSols_s1_c0 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 15 15 sSols_s1_c1 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 30 15 sSols_s1_c2 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 45 15 sSols_s1_c3 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 60 15 sSols_s1_c4 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 75 15 sSols_s1_c5 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 90 15 sSols_s1_c6 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 105 15 sSols_s1_c7 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 120 15 sSols_s1_c8 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 135 15 sSols_s1_c9 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 150 15 sSols_s1_c10 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 165 15 sSols_s1_c11 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 180 15 sSols_s1_c12 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 195 15 sSols_s1_c13 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 210 15 sSols_s1_c14 (checkSSolsSlice_drop_step sSolsTree (sSolsList1) 225 15 sSols_s1_c15 (sSols_s1_c16))))))))))))))))

end XYXAvoid
