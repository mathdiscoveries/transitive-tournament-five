/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5SSolsTree
import XYXAvoid.SharpCert -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem sSols_s0_c0 : checkSSolsSlice (((sSolsList0).drop 0).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c1 : checkSSolsSlice (((sSolsList0).drop 15).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c2 : checkSSolsSlice (((sSolsList0).drop 30).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c3 : checkSSolsSlice (((sSolsList0).drop 45).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c4 : checkSSolsSlice (((sSolsList0).drop 60).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c5 : checkSSolsSlice (((sSolsList0).drop 75).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c6 : checkSSolsSlice (((sSolsList0).drop 90).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c7 : checkSSolsSlice (((sSolsList0).drop 105).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c8 : checkSSolsSlice (((sSolsList0).drop 120).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c9 : checkSSolsSlice (((sSolsList0).drop 135).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c10 : checkSSolsSlice (((sSolsList0).drop 150).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c11 : checkSSolsSlice (((sSolsList0).drop 165).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c12 : checkSSolsSlice (((sSolsList0).drop 180).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c13 : checkSSolsSlice (((sSolsList0).drop 195).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c14 : checkSSolsSlice (((sSolsList0).drop 210).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c15 : checkSSolsSlice (((sSolsList0).drop 225).take 15) sSolsTree = true := rfl
private theorem sSols_s0_c16 : checkSSolsSlice ((sSolsList0).drop 240) sSolsTree = true := rfl
theorem sSols_slice0_ok : checkSSolsSlice sSolsList0 sSolsTree = true :=
  checkSSolsSlice_drop_step sSolsTree (sSolsList0) 0 15 sSols_s0_c0 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 15 15 sSols_s0_c1 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 30 15 sSols_s0_c2 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 45 15 sSols_s0_c3 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 60 15 sSols_s0_c4 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 75 15 sSols_s0_c5 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 90 15 sSols_s0_c6 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 105 15 sSols_s0_c7 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 120 15 sSols_s0_c8 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 135 15 sSols_s0_c9 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 150 15 sSols_s0_c10 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 165 15 sSols_s0_c11 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 180 15 sSols_s0_c12 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 195 15 sSols_s0_c13 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 210 15 sSols_s0_c14 (checkSSolsSlice_drop_step sSolsTree (sSolsList0) 225 15 sSols_s0_c15 (sSols_s0_c16))))))))))))))))

end XYXAvoid
