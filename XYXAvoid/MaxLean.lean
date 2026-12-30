/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.PropTT4Min
public import XYXAvoid.TT5Avoid


@[expose] public section

namespace XYXAvoid

/-!
# Top-Level Unconditional Pure-Kernel Max-Lean Package for `transitive-tournament-five`

Closes ALL proved claims of the companion paper unconditionally inside Lean 4's pure kernel
(`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms `{propext, Classical.choice, Quot.sound}` ONLY):

1. **`prop_tt4_min_unconditional`** (Proposition 4, re-exported from `PropTT4Min.lean`):
   - `TT 4` is unavoidable at length `47`, sharp at length `46`, hence `¬ Avoidable2 (TT 4)`.
   - All 10 single-arc deletions `TT 5 - e_{ij}` (`0 ≤ i < j ≤ 4`) are unavoidable on `{0, 1}`
     with exact sharp maximum avoiding lengths `46, 48, 49, 50, 74`.
2. **`thm_tt5_avoid_unconditional`** (Theorem 1):
   - `AvoidsDigraphInf (TT 5) U ∧ Avoidable2 (TT 5)`.
3. **`thm_threshold_unconditional`** (Theorem 2):
   - `∀ k : ℕ, 3 ≤ k → (Avoidable2 (TT k) ↔ 5 ≤ k)`, unconditionally discharging
     `XYXAvoid.tt_k_avoidability_threshold`.
-/

/-- **Unconditional Theorem 1 (`thm_tt5_avoid_unconditional`)**:
The morphic binary word `U = τ(b5)` avoids `F_{TT5}`, hence `TT 5` is 2-avoidable. -/
theorem thm_tt5_avoid_unconditional : AvoidsDigraphInf (TT 5) U ∧ Avoidable2 (TT 5) :=
  ⟨U_avoids_tt5, tt5_avoidable2⟩

/-- **Unconditional Theorem 2 (`thm_threshold_unconditional`)**:
For every `k ≥ 3`, the transitive tournament XYX-formula `F_{TTk}` is 2-avoidable
if and only if `k ≥ 5` (discharging `XYXAvoid.tt_k_avoidability_threshold` unconditionally). -/
theorem thm_threshold_unconditional : ∀ k : ℕ, 3 ≤ k → (Avoidable2 (TT k) ↔ 5 ≤ k) :=
  tt_k_avoidability_threshold tt4_not_avoidable2 U_avoids_tt5

end XYXAvoid
