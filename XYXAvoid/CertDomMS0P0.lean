/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertDomMS0Tree
import XYXAvoid.CertB5SSolsP3 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

theorem domMS0_vals_p0_ok :
    domMS0List0.all (fun e =>
      e.1.2.1.length ≤ 3 && e.1.2.2.length ≤ 3 &&
      e.2 == (domMEnds e.1.1 e.1.2.1 e.1.2.2 [] [], domSEnds e.1.1 e.1.2.1 e.1.2.2 [] [])) = true := rfl

end XYXAvoid
