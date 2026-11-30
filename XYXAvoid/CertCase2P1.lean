/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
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

theorem case2_p1_ok :
    checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit ((tt3List.drop 124).take 124) = true := rfl

end XYXAvoid
