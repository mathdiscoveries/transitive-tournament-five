/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertFastTables
public import XYXAvoid.CertTauSync
public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertDomMS0
import XYXAvoid.CertCase2P0 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem case2_p1_c0 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 0).take 5) = true := rfl
private theorem case2_p1_c1 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 5).take 5) = true := rfl
private theorem case2_p1_c2 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 10).take 5) = true := rfl
private theorem case2_p1_c3 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 15).take 5) = true := rfl
private theorem case2_p1_c4 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 20).take 5) = true := rfl
private theorem case2_p1_c5 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 25).take 5) = true := rfl
private theorem case2_p1_c6 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 30).take 5) = true := rfl
private theorem case2_p1_c7 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 35).take 5) = true := rfl
private theorem case2_p1_c8 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 40).take 5) = true := rfl
private theorem case2_p1_c9 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 45).take 5) = true := rfl
private theorem case2_p1_c10 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 50).take 5) = true := rfl
private theorem case2_p1_c11 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 55).take 5) = true := rfl
private theorem case2_p1_c12 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 60).take 5) = true := rfl
private theorem case2_p1_c13 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 65).take 5) = true := rfl
private theorem case2_p1_c14 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 70).take 5) = true := rfl
private theorem case2_p1_c15 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 75).take 5) = true := rfl
private theorem case2_p1_c16 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 80).take 5) = true := rfl
private theorem case2_p1_c17 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 85).take 5) = true := rfl
private theorem case2_p1_c18 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 90).take 5) = true := rfl
private theorem case2_p1_c19 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 95).take 5) = true := rfl
private theorem case2_p1_c20 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 100).take 5) = true := rfl
private theorem case2_p1_c21 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 105).take 5) = true := rfl
private theorem case2_p1_c22 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 110).take 5) = true := rfl
private theorem case2_p1_c23 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((((tt3List.drop 124).take 124).drop 115).take 5) = true := rfl
private theorem case2_p1_c24 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 124).take 124).drop 120) = true := rfl
theorem case2_p1_ok : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) = true :=
  checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 0 5 case2_p1_c0 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 5 5 case2_p1_c1 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 10 5 case2_p1_c2 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 15 5 case2_p1_c3 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 20 5 case2_p1_c4 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 25 5 case2_p1_c5 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 30 5 case2_p1_c6 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 35 5 case2_p1_c7 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 40 5 case2_p1_c8 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 45 5 case2_p1_c9 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 50 5 case2_p1_c10 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 55 5 case2_p1_c11 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 60 5 case2_p1_c12 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 65 5 case2_p1_c13 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 70 5 case2_p1_c14 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 75 5 case2_p1_c15 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 80 5 case2_p1_c16 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 85 5 case2_p1_c17 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 90 5 case2_p1_c18 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 95 5 case2_p1_c19 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 100 5 case2_p1_c20 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 105 5 case2_p1_c21 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 110 5 case2_p1_c22 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) 115 5 case2_p1_c23 (case2_p1_c24))))))))))))))))))))))))

end XYXAvoid
