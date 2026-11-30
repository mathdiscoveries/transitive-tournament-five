/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertTT3LongBC0
public import XYXAvoid.CertTT3LongS2
import XYXAvoid.CertFastTables -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

theorem bc0_to_s2_p0_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List0 = true := rfl

theorem bc0_to_s2_p1_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List1 = true := rfl

end XYXAvoid
