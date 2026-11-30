/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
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

theorem case1_p0_ok :
    checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.take 79) = true := rfl

theorem case1_p1_ok :
    checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit (tt4List.drop 79) = true := rfl

end XYXAvoid
