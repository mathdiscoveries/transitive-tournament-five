/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5SSolsTree
import XYXAvoid.CertB5SSolsP2 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem sSols_s3_c0 : checkSSolsSlice (((sSolsList3).drop 0).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c1 : checkSSolsSlice (((sSolsList3).drop 15).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c2 : checkSSolsSlice (((sSolsList3).drop 30).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c3 : checkSSolsSlice (((sSolsList3).drop 45).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c4 : checkSSolsSlice (((sSolsList3).drop 60).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c5 : checkSSolsSlice (((sSolsList3).drop 75).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c6 : checkSSolsSlice (((sSolsList3).drop 90).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c7 : checkSSolsSlice (((sSolsList3).drop 105).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c8 : checkSSolsSlice (((sSolsList3).drop 120).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c9 : checkSSolsSlice (((sSolsList3).drop 135).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c10 : checkSSolsSlice (((sSolsList3).drop 150).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c11 : checkSSolsSlice (((sSolsList3).drop 165).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c12 : checkSSolsSlice (((sSolsList3).drop 180).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c13 : checkSSolsSlice (((sSolsList3).drop 195).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c14 : checkSSolsSlice (((sSolsList3).drop 210).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c15 : checkSSolsSlice (((sSolsList3).drop 225).take 15) sSolsTree = true := rfl
private theorem sSols_s3_c16 : checkSSolsSlice ((sSolsList3).drop 240) sSolsTree = true := rfl
theorem sSols_slice3_ok : checkSSolsSlice sSolsList3 sSolsTree = true :=
  checkSSolsSlice_drop_step sSolsTree (sSolsList3) 0 15 sSols_s3_c0 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 15 15 sSols_s3_c1 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 30 15 sSols_s3_c2 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 45 15 sSols_s3_c3 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 60 15 sSols_s3_c4 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 75 15 sSols_s3_c5 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 90 15 sSols_s3_c6 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 105 15 sSols_s3_c7 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 120 15 sSols_s3_c8 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 135 15 sSols_s3_c9 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 150 15 sSols_s3_c10 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 165 15 sSols_s3_c11 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 180 15 sSols_s3_c12 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 195 15 sSols_s3_c13 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 210 15 sSols_s3_c14 (checkSSolsSlice_drop_step sSolsTree (sSolsList3) 225 15 sSols_s3_c15 (sSols_s3_c16))))))))))))))))

end XYXAvoid
