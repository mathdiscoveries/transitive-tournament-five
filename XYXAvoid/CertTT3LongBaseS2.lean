/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertB5SSolsTree
public import XYXAvoid.CertTT3LongS2
import XYXAvoid.CertTT3LongBaseBr6 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

theorem s2_p0_ok : checkS2Slice fdecSmallTbl sSolsTree s2Tree s2List0 = true := rfl

theorem s2_p1_ok : checkS2Slice fdecSmallTbl sSolsTree s2Tree s2List1 = true := rfl

end XYXAvoid
