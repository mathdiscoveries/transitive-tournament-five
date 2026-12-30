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
import XYXAvoid.CertCase2P2 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem case2_p3_c0 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 0).take 5) = true := rfl
private theorem case2_p3_c1 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 5).take 5) = true := rfl
private theorem case2_p3_c2 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 10).take 5) = true := rfl
private theorem case2_p3_c3 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 15).take 5) = true := rfl
private theorem case2_p3_c4 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 20).take 5) = true := rfl
private theorem case2_p3_c5 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 25).take 5) = true := rfl
private theorem case2_p3_c6 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 30).take 5) = true := rfl
private theorem case2_p3_c7 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 35).take 5) = true := rfl
private theorem case2_p3_c8 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 40).take 5) = true := rfl
private theorem case2_p3_c9 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 45).take 5) = true := rfl
private theorem case2_p3_c10 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 50).take 5) = true := rfl
private theorem case2_p3_c11 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 55).take 5) = true := rfl
private theorem case2_p3_c12 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 60).take 5) = true := rfl
private theorem case2_p3_c13 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 65).take 5) = true := rfl
private theorem case2_p3_c14 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 70).take 5) = true := rfl
private theorem case2_p3_c15 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 75).take 5) = true := rfl
private theorem case2_p3_c16 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 80).take 5) = true := rfl
private theorem case2_p3_c17 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 85).take 5) = true := rfl
private theorem case2_p3_c18 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 90).take 5) = true := rfl
private theorem case2_p3_c19 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 95).take 5) = true := rfl
private theorem case2_p3_c20 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 100).take 5) = true := rfl
private theorem case2_p3_c21 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 105).take 5) = true := rfl
private theorem case2_p3_c22 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 110).take 5) = true := rfl
private theorem case2_p3_c23 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 115).take 5) = true := rfl
private theorem case2_p3_c24 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (((tt3List.drop 372).drop 120).take 5) = true := rfl
private theorem case2_p3_c25 : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 372).drop 125) = true := rfl
theorem case2_p3_ok : checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) = true :=
  checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 0 5 case2_p3_c0 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 5 5 case2_p3_c1 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 10 5 case2_p3_c2 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 15 5 case2_p3_c3 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 20 5 case2_p3_c4 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 25 5 case2_p3_c5 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 30 5 case2_p3_c6 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 35 5 case2_p3_c7 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 40 5 case2_p3_c8 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 45 5 case2_p3_c9 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 50 5 case2_p3_c10 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 55 5 case2_p3_c11 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 60 5 case2_p3_c12 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 65 5 case2_p3_c13 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 70 5 case2_p3_c14 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 75 5 case2_p3_c15 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 80 5 case2_p3_c16 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 85 5 case2_p3_c17 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 90 5 case2_p3_c18 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 95 5 case2_p3_c19 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 100 5 case2_p3_c20 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 105 5 case2_p3_c21 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 110 5 case2_p3_c22 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 115 5 case2_p3_c23 (checkCase2SliceFast_drop_step cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit (tt3List.drop 372) 120 5 case2_p3_c24 (case2_p3_c25)))))))))))))))))))))))))

end XYXAvoid
