/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertDomMS0Tree
import XYXAvoid.CertDomMS0P1 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private abbrev domMS0Pred2 := (fun (e : DomMS0Entry) => e.1.2.1.length ≤ 3 && e.1.2.2.length ≤ 3 && e.2 == (domMEnds e.1.1 e.1.2.1 e.1.2.2 [] [], domSEnds e.1.1 e.1.2.1 e.1.2.2 [] []))
private theorem domMS0_p2_c0 : (((domMS0List2).drop 0).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c1 : (((domMS0List2).drop 150).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c2 : (((domMS0List2).drop 300).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c3 : (((domMS0List2).drop 450).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c4 : (((domMS0List2).drop 600).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c5 : (((domMS0List2).drop 750).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c6 : (((domMS0List2).drop 900).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c7 : (((domMS0List2).drop 1050).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c8 : (((domMS0List2).drop 1200).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c9 : (((domMS0List2).drop 1350).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c10 : (((domMS0List2).drop 1500).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c11 : (((domMS0List2).drop 1650).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c12 : (((domMS0List2).drop 1800).take 150).all domMS0Pred2 = true := rfl
private theorem domMS0_p2_c13 : ((domMS0List2).drop 1950).all domMS0Pred2 = true := rfl
theorem domMS0_vals_p2_ok : domMS0List2.all (fun e =>
      e.1.2.1.length ≤ 3 && e.1.2.2.length ≤ 3 &&
      e.2 == (domMEnds e.1.1 e.1.2.1 e.1.2.2 [] [], domSEnds e.1.1 e.1.2.1 e.1.2.2 [] [])) = true :=
  list_all_drop_step (xs := domMS0List2) 0 150 domMS0_p2_c0 (list_all_drop_step (xs := domMS0List2) 150 150 domMS0_p2_c1 (list_all_drop_step (xs := domMS0List2) 300 150 domMS0_p2_c2 (list_all_drop_step (xs := domMS0List2) 450 150 domMS0_p2_c3 (list_all_drop_step (xs := domMS0List2) 600 150 domMS0_p2_c4 (list_all_drop_step (xs := domMS0List2) 750 150 domMS0_p2_c5 (list_all_drop_step (xs := domMS0List2) 900 150 domMS0_p2_c6 (list_all_drop_step (xs := domMS0List2) 1050 150 domMS0_p2_c7 (list_all_drop_step (xs := domMS0List2) 1200 150 domMS0_p2_c8 (list_all_drop_step (xs := domMS0List2) 1350 150 domMS0_p2_c9 (list_all_drop_step (xs := domMS0List2) 1500 150 domMS0_p2_c10 (list_all_drop_step (xs := domMS0List2) 1650 150 domMS0_p2_c11 (list_all_drop_step (xs := domMS0List2) 1800 150 domMS0_p2_c12 (domMS0_p2_c13)))))))))))))

end XYXAvoid
