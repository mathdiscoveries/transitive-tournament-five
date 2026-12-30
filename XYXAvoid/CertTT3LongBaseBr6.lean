/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5SSolsTree
public import XYXAvoid.CertTT3LongBr6
import XYXAvoid.CertTT3LongBaseBC0B -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

private theorem br6_p0_c0 : checkBr6X2Slice sSolsTree (((br6List0).drop 0).take 150) = true := rfl
private theorem br6_p0_c1 : checkBr6X2Slice sSolsTree (((br6List0).drop 150).take 150) = true := rfl
private theorem br6_p0_c2 : checkBr6X2Slice sSolsTree (((br6List0).drop 300).take 150) = true := rfl
private theorem br6_p0_c3 : checkBr6X2Slice sSolsTree (((br6List0).drop 450).take 150) = true := rfl
private theorem br6_p0_c4 : checkBr6X2Slice sSolsTree (((br6List0).drop 600).take 150) = true := rfl
private theorem br6_p0_c5 : checkBr6X2Slice sSolsTree (((br6List0).drop 750).take 150) = true := rfl
private theorem br6_p0_c6 : checkBr6X2Slice sSolsTree (((br6List0).drop 900).take 150) = true := rfl
private theorem br6_p0_c7 : checkBr6X2Slice sSolsTree (((br6List0).drop 1050).take 150) = true := rfl
private theorem br6_p0_c8 : checkBr6X2Slice sSolsTree (((br6List0).drop 1200).take 150) = true := rfl
private theorem br6_p0_c9 : checkBr6X2Slice sSolsTree (((br6List0).drop 1350).take 150) = true := rfl
private theorem br6_p0_c10 : checkBr6X2Slice sSolsTree (((br6List0).drop 1500).take 150) = true := rfl
private theorem br6_p0_c11 : checkBr6X2Slice sSolsTree ((br6List0).drop 1650) = true := rfl
theorem br6_x2_p0_ok : checkBr6X2Slice sSolsTree br6List0 = true :=
  checkBr6X2Slice_drop_step sSolsTree (br6List0) 0 150 br6_p0_c0 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 150 150 br6_p0_c1 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 300 150 br6_p0_c2 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 450 150 br6_p0_c3 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 600 150 br6_p0_c4 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 750 150 br6_p0_c5 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 900 150 br6_p0_c6 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 1050 150 br6_p0_c7 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 1200 150 br6_p0_c8 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 1350 150 br6_p0_c9 (checkBr6X2Slice_drop_step sSolsTree (br6List0) 1500 150 br6_p0_c10 (br6_p0_c11)))))))))))

private theorem br6_p1_c0 : checkBr6X2Slice sSolsTree (((br6List1).drop 0).take 150) = true := rfl
private theorem br6_p1_c1 : checkBr6X2Slice sSolsTree (((br6List1).drop 150).take 150) = true := rfl
private theorem br6_p1_c2 : checkBr6X2Slice sSolsTree (((br6List1).drop 300).take 150) = true := rfl
private theorem br6_p1_c3 : checkBr6X2Slice sSolsTree (((br6List1).drop 450).take 150) = true := rfl
private theorem br6_p1_c4 : checkBr6X2Slice sSolsTree (((br6List1).drop 600).take 150) = true := rfl
private theorem br6_p1_c5 : checkBr6X2Slice sSolsTree (((br6List1).drop 750).take 150) = true := rfl
private theorem br6_p1_c6 : checkBr6X2Slice sSolsTree (((br6List1).drop 900).take 150) = true := rfl
private theorem br6_p1_c7 : checkBr6X2Slice sSolsTree (((br6List1).drop 1050).take 150) = true := rfl
private theorem br6_p1_c8 : checkBr6X2Slice sSolsTree (((br6List1).drop 1200).take 150) = true := rfl
private theorem br6_p1_c9 : checkBr6X2Slice sSolsTree (((br6List1).drop 1350).take 150) = true := rfl
private theorem br6_p1_c10 : checkBr6X2Slice sSolsTree (((br6List1).drop 1500).take 150) = true := rfl
private theorem br6_p1_c11 : checkBr6X2Slice sSolsTree ((br6List1).drop 1650) = true := rfl
theorem br6_x2_p1_ok : checkBr6X2Slice sSolsTree br6List1 = true :=
  checkBr6X2Slice_drop_step sSolsTree (br6List1) 0 150 br6_p1_c0 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 150 150 br6_p1_c1 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 300 150 br6_p1_c2 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 450 150 br6_p1_c3 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 600 150 br6_p1_c4 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 750 150 br6_p1_c5 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 900 150 br6_p1_c6 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 1050 150 br6_p1_c7 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 1200 150 br6_p1_c8 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 1350 150 br6_p1_c9 (checkBr6X2Slice_drop_step sSolsTree (br6List1) 1500 150 br6_p1_c10 (br6_p1_c11)))))))))))

end XYXAvoid
