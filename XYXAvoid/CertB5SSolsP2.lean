/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5SSolsTree
import XYXAvoid.CertB5SSolsP1 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

theorem sSols_slice2_ok : checkSSolsSlice sSolsList2 sSolsTree = true := rfl

end XYXAvoid
