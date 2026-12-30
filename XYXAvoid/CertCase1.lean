/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertFastTables
public import XYXAvoid.CertTauSync
public import XYXAvoid.CertDomMS0
import XYXAvoid.CertTT3LongS3P7 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem case1_p0_c0 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 0).take 6) = true := rfl
private theorem case1_p0_c1 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 6).take 6) = true := rfl
private theorem case1_p0_c2 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 12).take 6) = true := rfl
private theorem case1_p0_c3 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 18).take 6) = true := rfl
private theorem case1_p0_c4 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 24).take 6) = true := rfl
private theorem case1_p0_c5 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 30).take 6) = true := rfl
private theorem case1_p0_c6 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 36).take 6) = true := rfl
private theorem case1_p0_c7 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 42).take 6) = true := rfl
private theorem case1_p0_c8 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 48).take 6) = true := rfl
private theorem case1_p0_c9 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 54).take 6) = true := rfl
private theorem case1_p0_c10 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 60).take 6) = true := rfl
private theorem case1_p0_c11 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 66).take 6) = true := rfl
private theorem case1_p0_c12 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.take 79).drop 72).take 6) = true := rfl
private theorem case1_p0_c13 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit ((tt4List.take 79).drop 78) = true := rfl
theorem case1_p0_ok : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) = true :=
  checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 0 6 case1_p0_c0 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 6 6 case1_p0_c1 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 12 6 case1_p0_c2 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 18 6 case1_p0_c3 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 24 6 case1_p0_c4 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 30 6 case1_p0_c5 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 36 6 case1_p0_c6 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 42 6 case1_p0_c7 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 48 6 case1_p0_c8 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 54 6 case1_p0_c9 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 60 6 case1_p0_c10 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 66 6 case1_p0_c11 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) 72 6 case1_p0_c12 (case1_p0_c13)))))))))))))

private theorem case1_p1_c0 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 0).take 6) = true := rfl
private theorem case1_p1_c1 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 6).take 6) = true := rfl
private theorem case1_p1_c2 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 12).take 6) = true := rfl
private theorem case1_p1_c3 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 18).take 6) = true := rfl
private theorem case1_p1_c4 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 24).take 6) = true := rfl
private theorem case1_p1_c5 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 30).take 6) = true := rfl
private theorem case1_p1_c6 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 36).take 6) = true := rfl
private theorem case1_p1_c7 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 42).take 6) = true := rfl
private theorem case1_p1_c8 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 48).take 6) = true := rfl
private theorem case1_p1_c9 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 54).take 6) = true := rfl
private theorem case1_p1_c10 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 60).take 6) = true := rfl
private theorem case1_p1_c11 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 66).take 6) = true := rfl
private theorem case1_p1_c12 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 72).take 6) = true := rfl
private theorem case1_p1_c13 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (((tt4List.drop 79).drop 78).take 6) = true := rfl
private theorem case1_p1_c14 : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit ((tt4List.drop 79).drop 84) = true := rfl
theorem case1_p1_ok : checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) = true :=
  checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 0 6 case1_p1_c0 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 6 6 case1_p1_c1 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 12 6 case1_p1_c2 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 18 6 case1_p1_c3 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 24 6 case1_p1_c4 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 30 6 case1_p1_c5 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 36 6 case1_p1_c6 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 42 6 case1_p1_c7 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 48 6 case1_p1_c8 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 54 6 case1_p1_c9 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 60 6 case1_p1_c10 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 66 6 case1_p1_c11 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 72 6 case1_p1_c12 (checkCase1SliceFast_drop_step domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) 78 6 case1_p1_c13 (case1_p1_c14))))))))))))))

end XYXAvoid
