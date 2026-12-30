/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TreeCheck
import XYXAvoid.CertTT5M04P4 -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

/-! # Zero-Mathlib Packed Decision Tree Certificate `CertTT5M04P5` -/

def treeTT5M04_01110 : List Nat :=
[
  85740438909212841206069818371604496769
]

theorem treeOkTT5M04_01110 : checkPreorderOk (checkLeaf5Minus 3) 70 14 5 treeTT5M04_01110 = true := rfl

def treeTT5M04_01111 : List Nat :=
[
  85740438909212841206069818371604496769
]

theorem treeOkTT5M04_01111 : checkPreorderOk (checkLeaf5Minus 3) 70 15 5 treeTT5M04_01111 = true := rfl

end XYXAvoid
