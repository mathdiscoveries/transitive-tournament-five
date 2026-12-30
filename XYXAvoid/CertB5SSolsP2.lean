/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5SSolsTree
import XYXAvoid.CertB5SSolsP1 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem sSols_s2_c0 : checkSSolsSlice (((sSolsList2).drop 0).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c1 : checkSSolsSlice (((sSolsList2).drop 15).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c2 : checkSSolsSlice (((sSolsList2).drop 30).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c3 : checkSSolsSlice (((sSolsList2).drop 45).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c4 : checkSSolsSlice (((sSolsList2).drop 60).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c5 : checkSSolsSlice (((sSolsList2).drop 75).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c6 : checkSSolsSlice (((sSolsList2).drop 90).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c7 : checkSSolsSlice (((sSolsList2).drop 105).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c8 : checkSSolsSlice (((sSolsList2).drop 120).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c9 : checkSSolsSlice (((sSolsList2).drop 135).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c10 : checkSSolsSlice (((sSolsList2).drop 150).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c11 : checkSSolsSlice (((sSolsList2).drop 165).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c12 : checkSSolsSlice (((sSolsList2).drop 180).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c13 : checkSSolsSlice (((sSolsList2).drop 195).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c14 : checkSSolsSlice (((sSolsList2).drop 210).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c15 : checkSSolsSlice (((sSolsList2).drop 225).take 15) sSolsTree = true := rfl
private theorem sSols_s2_c16 : checkSSolsSlice ((sSolsList2).drop 240) sSolsTree = true := rfl
theorem sSols_slice2_ok : checkSSolsSlice sSolsList2 sSolsTree = true :=
  checkSSolsSlice_drop_step sSolsTree (sSolsList2) 0 15 sSols_s2_c0 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 15 15 sSols_s2_c1 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 30 15 sSols_s2_c2 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 45 15 sSols_s2_c3 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 60 15 sSols_s2_c4 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 75 15 sSols_s2_c5 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 90 15 sSols_s2_c6 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 105 15 sSols_s2_c7 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 120 15 sSols_s2_c8 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 135 15 sSols_s2_c9 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 150 15 sSols_s2_c10 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 165 15 sSols_s2_c11 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 180 15 sSols_s2_c12 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 195 15 sSols_s2_c13 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 210 15 sSols_s2_c14 (checkSSolsSlice_drop_step sSolsTree (sSolsList2) 225 15 sSols_s2_c15 (sSols_s2_c16))))))))))))))))

end XYXAvoid
