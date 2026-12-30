/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TreeCore
public import XYXAvoid.SharpCore
public import XYXAvoid.SharpCert
public import XYXAvoid.CertTT4P0
public import XYXAvoid.CertTT4P1
public import XYXAvoid.CertTT4P2
public import XYXAvoid.CertTT5M02P0
public import XYXAvoid.CertTT5M02P1
public import XYXAvoid.CertTT5M02P2
public import XYXAvoid.CertTT5M03P0
public import XYXAvoid.CertTT5M03P1
public import XYXAvoid.CertTT5M03P2
public import XYXAvoid.CertTT5M04P0
public import XYXAvoid.CertTT5M04P1
public import XYXAvoid.CertTT5M04P2
public import XYXAvoid.CertTT5M04P3
public import XYXAvoid.CertTT5M04P4
public import XYXAvoid.CertTT5M04P5
public import XYXAvoid.CertTT5M13P0
public import XYXAvoid.CertTT5M13P1
public import XYXAvoid.CertTT5M13P2
public import XYXAvoid.CertTT5M14P0
public import XYXAvoid.CertTT5M14P1
public import XYXAvoid.CertTT5M14P2
public import XYXAvoid.CertTT5M24P0
public import XYXAvoid.CertTT5M24P1
public import XYXAvoid.CertTT5M24P2

public import Mathlib.Tactic.FinCases

@[expose] public section

namespace XYXAvoid

/-!
# Unconditional Pure-Kernel Proof of Proposition 4 (`prop_tt4_min`)

Proves 100% unconditionally inside Lean 4's pure kernel (`0 sorry`, `0 native_decide`):
1. **`tt4_unavoidable_47`**, **`tt4_not_avoidable2`**, **`tt4_sharp_46`**:
   Every binary word of length `47` contains an occurrence of `F_{TT4}`, and `47` is sharp
   (witnessed at length `46`).
2. **All 10 single-arc deletions `TT 5 - e_{ij}` (`0 ≤ i < j ≤ 4`)** are unavoidable on `{0, 1}`
   with exact sharp avoiding lengths:
   - `e_{01}, e_{12}, e_{23}, e_{34}`: length `47` (sharp at `46`, via digraph equivalence with `TT 4`),
   - `e_{24}`: length `49` (sharp at `48`),
   - `e_{13}`: length `50` (sharp at `49`),
   - `e_{02}, e_{03}, e_{14}`: length `51` (sharp at `50`),
   - `e_{04}`: length `75` (sharp at `74`).
3. **`prop_tt4_min_unconditional`** combines Proposition 4 with the sharp length for each
   deletion and the explicit conclusion `¬ Avoidable2 (TT 4)`.
-/

private theorem forall_occurs_of_7 {V : Type*} {G : LooplessDigraph V}
    {leafCheck : Nat → Nat → Nat → Bool}
    (hleaf : ∀ bits wlen code, leafCheck bits wlen code = true →
      OccursDigraph G (bitsWord bits wlen))
    {N : Nat} (hN : 4 ≤ N)
    {t000 t0010 t0011 t0100 t0101 t0110 t0111 : List Nat}
    (h000  : checkPreorderOk leafCheck (N - 3) 0 3 t000  = true)
    (h0010 : checkPreorderOk leafCheck (N - 4) 2 4 t0010 = true)
    (h0011 : checkPreorderOk leafCheck (N - 4) 3 4 t0011 = true)
    (h0100 : checkPreorderOk leafCheck (N - 4) 4 4 t0100 = true)
    (h0101 : checkPreorderOk leafCheck (N - 4) 5 4 t0101 = true)
    (h0110 : checkPreorderOk leafCheck (N - 4) 6 4 t0110 = true)
    (h0111 : checkPreorderOk leafCheck (N - 4) 7 4 t0111 = true) :
    ∀ w : List Bool, w.length = N → OccursDigraph G w := by
  have p000 : ∀ w, bitsWord 0 3 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 3) 0 3 t000 h000 w hp (by omega)
  have p0010 : ∀ w, bitsWord 2 4 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 4) 2 4 t0010 h0010 w hp (by omega)
  have p0011 : ∀ w, bitsWord 3 4 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 4) 3 4 t0011 h0011 w hp (by omega)
  have p0100 : ∀ w, bitsWord 4 4 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 4) 4 4 t0100 h0100 w hp (by omega)
  have p0101 : ∀ w, bitsWord 5 4 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 4) 5 4 t0101 h0101 w hp (by omega)
  have p0110 : ∀ w, bitsWord 6 4 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 4) 6 4 t0110 h0110 w hp (by omega)
  have p0111 : ∀ w, bitsWord 7 4 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 4) 7 4 t0111 h0111 w hp (by omega)
  have p001 := forall_prefix_split (bits := 1) (wlen := 3) (by omega) p0010 p0011
  have p010 := forall_prefix_split (bits := 2) (wlen := 3) (by omega) p0100 p0101
  have p011 := forall_prefix_split (bits := 3) (wlen := 3) (by omega) p0110 p0111
  have p00  := forall_prefix_split (bits := 0) (wlen := 2) (by omega) p000  p001
  have p01  := forall_prefix_split (bits := 1) (wlen := 2) (by omega) p010  p011
  have p0   := forall_prefix_split (bits := 0) (wlen := 1) (by omega) p00   p01
  exact forall_occurs_of_prefix_false (by omega) p0

private theorem forall_occurs_of_13 {V : Type*} {G : LooplessDigraph V}
    {leafCheck : Nat → Nat → Nat → Bool}
    (hleaf : ∀ bits wlen code, leafCheck bits wlen code = true →
      OccursDigraph G (bitsWord bits wlen))
    {N : Nat} (hN : 5 ≤ N)
    {t000 t00100 t00101 t00110 t00111 t01000 t01001 t01010 t01011
     t01100 t01101 t01110 t01111 : List Nat}
    (h000   : checkPreorderOk leafCheck (N - 3) 0  3 t000   = true)
    (h00100 : checkPreorderOk leafCheck (N - 5) 4  5 t00100 = true)
    (h00101 : checkPreorderOk leafCheck (N - 5) 5  5 t00101 = true)
    (h00110 : checkPreorderOk leafCheck (N - 5) 6  5 t00110 = true)
    (h00111 : checkPreorderOk leafCheck (N - 5) 7  5 t00111 = true)
    (h01000 : checkPreorderOk leafCheck (N - 5) 8  5 t01000 = true)
    (h01001 : checkPreorderOk leafCheck (N - 5) 9  5 t01001 = true)
    (h01010 : checkPreorderOk leafCheck (N - 5) 10 5 t01010 = true)
    (h01011 : checkPreorderOk leafCheck (N - 5) 11 5 t01011 = true)
    (h01100 : checkPreorderOk leafCheck (N - 5) 12 5 t01100 = true)
    (h01101 : checkPreorderOk leafCheck (N - 5) 13 5 t01101 = true)
    (h01110 : checkPreorderOk leafCheck (N - 5) 14 5 t01110 = true)
    (h01111 : checkPreorderOk leafCheck (N - 5) 15 5 t01111 = true) :
    ∀ w : List Bool, w.length = N → OccursDigraph G w := by
  have p000   : ∀ w, bitsWord 0  3 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 3) 0  3 t000   h000   w hp (by omega)
  have p00100 : ∀ w, bitsWord 4  5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 4  5 t00100 h00100 w hp (by omega)
  have p00101 : ∀ w, bitsWord 5  5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 5  5 t00101 h00101 w hp (by omega)
  have p00110 : ∀ w, bitsWord 6  5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 6  5 t00110 h00110 w hp (by omega)
  have p00111 : ∀ w, bitsWord 7  5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 7  5 t00111 h00111 w hp (by omega)
  have p01000 : ∀ w, bitsWord 8  5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 8  5 t01000 h01000 w hp (by omega)
  have p01001 : ∀ w, bitsWord 9  5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 9  5 t01001 h01001 w hp (by omega)
  have p01010 : ∀ w, bitsWord 10 5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 10 5 t01010 h01010 w hp (by omega)
  have p01011 : ∀ w, bitsWord 11 5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 11 5 t01011 h01011 w hp (by omega)
  have p01100 : ∀ w, bitsWord 12 5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 12 5 t01100 h01100 w hp (by omega)
  have p01101 : ∀ w, bitsWord 13 5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 13 5 t01101 h01101 w hp (by omega)
  have p01110 : ∀ w, bitsWord 14 5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 14 5 t01110 h01110 w hp (by omega)
  have p01111 : ∀ w, bitsWord 15 5 <+: w → w.length = N → OccursDigraph G w :=
    fun w hp hl => checkPreorder_sound hleaf (N - 5) 15 5 t01111 h01111 w hp (by omega)
  have p0010 := forall_prefix_split (bits := 2) (wlen := 4) (by omega) p00100 p00101
  have p0011 := forall_prefix_split (bits := 3) (wlen := 4) (by omega) p00110 p00111
  have p0100 := forall_prefix_split (bits := 4) (wlen := 4) (by omega) p01000 p01001
  have p0101 := forall_prefix_split (bits := 5) (wlen := 4) (by omega) p01010 p01011
  have p0110 := forall_prefix_split (bits := 6) (wlen := 4) (by omega) p01100 p01101
  have p0111 := forall_prefix_split (bits := 7) (wlen := 4) (by omega) p01110 p01111
  have p001  := forall_prefix_split (bits := 1) (wlen := 3) (by omega) p0010  p0011
  have p010  := forall_prefix_split (bits := 2) (wlen := 3) (by omega) p0100  p0101
  have p011  := forall_prefix_split (bits := 3) (wlen := 3) (by omega) p0110  p0111
  have p00   := forall_prefix_split (bits := 0) (wlen := 2) (by omega) p000   p001
  have p01   := forall_prefix_split (bits := 1) (wlen := 2) (by omega) p010   p011
  have p0    := forall_prefix_split (bits := 0) (wlen := 1) (by omega) p00    p01
  exact forall_occurs_of_prefix_false (by omega) p0

/-! ### `TT 4`: Unavoidable at Length 47, Sharp at Length 46 -/

/-- Every binary word of length `47` contains an occurrence of `F_{TT4}`. -/
theorem tt4_unavoidable_47 : ∀ w : List Bool, w.length = 47 → OccursDigraph (TT 4) w :=
  forall_occurs_of_7 (fun _ _ _ h => checkLeaf4_sound h) (by omega)
    treeOkTT4_000 treeOkTT4_0010 treeOkTT4_0011
    treeOkTT4_0100 treeOkTT4_0101 treeOkTT4_0110 treeOkTT4_0111

/-- Unconditional non-2-avoidability of `TT 4`. -/
theorem tt4_not_avoidable2 : ¬ Avoidable2 (TT 4) :=
  not_avoidable2_of_forall_len 47 tt4_unavoidable_47

/-- Sharpness of `47` for `TT 4`: explicit length-46 avoiding binary word. -/
theorem tt4_sharp_46 : ∃ w : List Bool, w.length = 46 ∧ AvoidsDigraph (TT 4) w :=
  ⟨bitsWord sharpBitsTT4 sharpLenTT4, bitsWord_length _ _,
    avoidsDigraph_TT4_of_checkSharpBit sharpOkTT4⟩

/-! ### Four Adjacent Single-Arc Deletions `TT 5 - e_{i, i+1}` (Length 47, Sharp at 46) -/

theorem tt5Minus_adj_unavoidable_47 (i : Fin 4) :
    ∀ w : List Bool, w.length = 47 → OccursDigraph (tt5Minus i.castSucc i.succ) w :=
  fun w hl => (occursDigraph_tt5Minus_adj_iff i w).mpr (tt4_unavoidable_47 w hl)

theorem tt5Minus_adj_not_avoidable2 (i : Fin 4) :
    ¬ Avoidable2 (tt5Minus i.castSucc i.succ) :=
  not_avoidable2_of_forall_len 47 (tt5Minus_adj_unavoidable_47 i)

theorem tt5Minus_adj_sharp_46 (i : Fin 4) :
    ∃ w : List Bool, w.length = 46 ∧ AvoidsDigraph (tt5Minus i.castSucc i.succ) w := by
  rcases tt4_sharp_46 with ⟨w, hl, hav⟩
  exact ⟨w, hl, (avoidsDigraph_tt5Minus_adj_iff i w).mpr hav⟩

/-! ### Six Non-Adjacent Single-Arc Deletions `TT 5 - e_{ij}` -/

theorem tt5Minus_02_unavoidable_51 :
    ∀ w : List Bool, w.length = 51 → OccursDigraph (tt5Minus 0 2) w :=
  forall_occurs_of_7 (fun _ _ _ h => checkLeaf5Minus_sound 1 (by decide) h) (by omega)
    treeOkTT5M02_000 treeOkTT5M02_0010 treeOkTT5M02_0011
    treeOkTT5M02_0100 treeOkTT5M02_0101 treeOkTT5M02_0110 treeOkTT5M02_0111

theorem tt5Minus_02_sharp_50 :
    ∃ w : List Bool, w.length = 50 ∧ AvoidsDigraph (tt5Minus 0 2) w :=
  ⟨bitsWord sharpBitsTT5M02 sharpLenTT5M02, bitsWord_length _ _,
    avoidsDigraph_TT5Minus_of_checkSharpBit 1 (by decide) sharpOkTT5M02⟩

theorem tt5Minus_03_unavoidable_51 :
    ∀ w : List Bool, w.length = 51 → OccursDigraph (tt5Minus 0 3) w :=
  forall_occurs_of_7 (fun _ _ _ h => checkLeaf5Minus_sound 2 (by decide) h) (by omega)
    treeOkTT5M03_000 treeOkTT5M03_0010 treeOkTT5M03_0011
    treeOkTT5M03_0100 treeOkTT5M03_0101 treeOkTT5M03_0110 treeOkTT5M03_0111

theorem tt5Minus_03_sharp_50 :
    ∃ w : List Bool, w.length = 50 ∧ AvoidsDigraph (tt5Minus 0 3) w :=
  ⟨bitsWord sharpBitsTT5M03 sharpLenTT5M03, bitsWord_length _ _,
    avoidsDigraph_TT5Minus_of_checkSharpBit 2 (by decide) sharpOkTT5M03⟩

theorem tt5Minus_04_unavoidable_75 :
    ∀ w : List Bool, w.length = 75 → OccursDigraph (tt5Minus 0 4) w :=
  forall_occurs_of_13 (fun _ _ _ h => checkLeaf5Minus_sound 3 (by decide) h) (by omega)
    treeOkTT5M04_000
    treeOkTT5M04_00100 treeOkTT5M04_00101 treeOkTT5M04_00110 treeOkTT5M04_00111
    treeOkTT5M04_01000 treeOkTT5M04_01001 treeOkTT5M04_01010 treeOkTT5M04_01011
    treeOkTT5M04_01100 treeOkTT5M04_01101 treeOkTT5M04_01110 treeOkTT5M04_01111

theorem tt5Minus_04_sharp_74 :
    ∃ w : List Bool, w.length = 74 ∧ AvoidsDigraph (tt5Minus 0 4) w :=
  ⟨bitsWord sharpBitsTT5M04 sharpLenTT5M04, bitsWord_length _ _,
    avoidsDigraph_TT5Minus_of_checkSharpBit 3 (by decide) sharpOkTT5M04⟩

theorem tt5Minus_13_unavoidable_50 :
    ∀ w : List Bool, w.length = 50 → OccursDigraph (tt5Minus 1 3) w :=
  forall_occurs_of_7 (fun _ _ _ h => checkLeaf5Minus_sound 5 (by decide) h) (by omega)
    treeOkTT5M13_000 treeOkTT5M13_0010 treeOkTT5M13_0011
    treeOkTT5M13_0100 treeOkTT5M13_0101 treeOkTT5M13_0110 treeOkTT5M13_0111

theorem tt5Minus_13_sharp_49 :
    ∃ w : List Bool, w.length = 49 ∧ AvoidsDigraph (tt5Minus 1 3) w :=
  ⟨bitsWord sharpBitsTT5M13 sharpLenTT5M13, bitsWord_length _ _,
    avoidsDigraph_TT5Minus_of_checkSharpBit 5 (by decide) sharpOkTT5M13⟩

theorem tt5Minus_14_unavoidable_51 :
    ∀ w : List Bool, w.length = 51 → OccursDigraph (tt5Minus 1 4) w :=
  forall_occurs_of_7 (fun _ _ _ h => checkLeaf5Minus_sound 6 (by decide) h) (by omega)
    treeOkTT5M14_000 treeOkTT5M14_0010 treeOkTT5M14_0011
    treeOkTT5M14_0100 treeOkTT5M14_0101 treeOkTT5M14_0110 treeOkTT5M14_0111

theorem tt5Minus_14_sharp_50 :
    ∃ w : List Bool, w.length = 50 ∧ AvoidsDigraph (tt5Minus 1 4) w :=
  ⟨bitsWord sharpBitsTT5M14 sharpLenTT5M14, bitsWord_length _ _,
    avoidsDigraph_TT5Minus_of_checkSharpBit 6 (by decide) sharpOkTT5M14⟩

theorem tt5Minus_24_unavoidable_49 :
    ∀ w : List Bool, w.length = 49 → OccursDigraph (tt5Minus 2 4) w :=
  forall_occurs_of_7 (fun _ _ _ h => checkLeaf5Minus_sound 8 (by decide) h) (by omega)
    treeOkTT5M24_000 treeOkTT5M24_0010 treeOkTT5M24_0011
    treeOkTT5M24_0100 treeOkTT5M24_0101 treeOkTT5M24_0110 treeOkTT5M24_0111

theorem tt5Minus_24_sharp_48 :
    ∃ w : List Bool, w.length = 48 ∧ AvoidsDigraph (tt5Minus 2 4) w :=
  ⟨bitsWord sharpBitsTT5M24 sharpLenTT5M24, bitsWord_length _ _,
    avoidsDigraph_TT5Minus_of_checkSharpBit 8 (by decide) sharpOkTT5M24⟩

/-! ### Complete Fragment-Minimality Summary (`prop_tt4_min_unconditional`) -/

/-- Exact sharp maximum avoiding length for each single-arc deletion `TT 5 - e_{ab}` (`a < b`). -/
def tt5MinusSharpLen (a b : Fin 5) : Nat :=
  match a.val, b.val with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 => 46
  | 2, 4 => 48
  | 1, 3 => 49
  | 0, 2 | 0, 3 | 1, 4 => 50
  | 0, 4 => 74
  | _, _ => 0

/-- Every single-arc deletion `TT 5 - e_{ab}` (`a < b`) is unavoidable on `{0, 1}`,
with exact sharp longest avoiding binary word of length `tt5MinusSharpLen a b ∈ [46, 74]`. -/
theorem tt5Minus_all_unavoidable_sharp (a b : Fin 5) (hab : a.val < b.val) :
    (∀ w : List Bool, w.length = tt5MinusSharpLen a b + 1 → OccursDigraph (tt5Minus a b) w) ∧
    (∃ w : List Bool, w.length = tt5MinusSharpLen a b ∧ AvoidsDigraph (tt5Minus a b) w) ∧
    ¬ Avoidable2 (tt5Minus a b) ∧
    46 ≤ tt5MinusSharpLen a b ∧ tt5MinusSharpLen a b ≤ 74 := by
  fin_cases a <;> fin_cases b
  all_goals try exact absurd hab (by decide)
  · exact ⟨tt5Minus_adj_unavoidable_47 0, tt5Minus_adj_sharp_46 0, tt5Minus_adj_not_avoidable2 0, by decide, by decide⟩
  · exact ⟨tt5Minus_02_unavoidable_51, tt5Minus_02_sharp_50, not_avoidable2_of_forall_len 51 tt5Minus_02_unavoidable_51, by decide, by decide⟩
  · exact ⟨tt5Minus_03_unavoidable_51, tt5Minus_03_sharp_50, not_avoidable2_of_forall_len 51 tt5Minus_03_unavoidable_51, by decide, by decide⟩
  · exact ⟨tt5Minus_04_unavoidable_75, tt5Minus_04_sharp_74, not_avoidable2_of_forall_len 75 tt5Minus_04_unavoidable_75, by decide, by decide⟩
  · exact ⟨tt5Minus_adj_unavoidable_47 1, tt5Minus_adj_sharp_46 1, tt5Minus_adj_not_avoidable2 1, by decide, by decide⟩
  · exact ⟨tt5Minus_13_unavoidable_50, tt5Minus_13_sharp_49, not_avoidable2_of_forall_len 50 tt5Minus_13_unavoidable_50, by decide, by decide⟩
  · exact ⟨tt5Minus_14_unavoidable_51, tt5Minus_14_sharp_50, not_avoidable2_of_forall_len 51 tt5Minus_14_unavoidable_51, by decide, by decide⟩
  · exact ⟨tt5Minus_adj_unavoidable_47 2, tt5Minus_adj_sharp_46 2, tt5Minus_adj_not_avoidable2 2, by decide, by decide⟩
  · exact ⟨tt5Minus_24_unavoidable_49, tt5Minus_24_sharp_48, not_avoidable2_of_forall_len 49 tt5Minus_24_unavoidable_49, by decide, by decide⟩
  · exact ⟨tt5Minus_adj_unavoidable_47 3, tt5Minus_adj_sharp_46 3, tt5Minus_adj_not_avoidable2 3, by decide, by decide⟩

/-- **Unconditional Proposition 4 (`prop_tt4_min_unconditional`)**:
1. Every binary word of length `47` contains `F_{TT4}` (sharp at `46`, so `¬ Avoidable2 (TT 4)`).
2. Every single-arc deletion `TT 5 - e_{ab}` (`0 ≤ a < b ≤ 4`) is unavoidable on `{0, 1}` with
   exact sharp longest avoiding binary word of length `46` to `74`. -/
theorem prop_tt4_min_unconditional :
    (∀ w : List Bool, w.length = 47 → OccursDigraph (TT 4) w) ∧
    (∃ w : List Bool, w.length = 46 ∧ AvoidsDigraph (TT 4) w) ∧
    ¬ Avoidable2 (TT 4) ∧
    ∀ a b : Fin 5, a.val < b.val →
      (∀ w : List Bool, w.length = tt5MinusSharpLen a b + 1 → OccursDigraph (tt5Minus a b) w) ∧
      (∃ w : List Bool, w.length = tt5MinusSharpLen a b ∧ AvoidsDigraph (tt5Minus a b) w) ∧
      ¬ Avoidable2 (tt5Minus a b) ∧
      46 ≤ tt5MinusSharpLen a b ∧ tt5MinusSharpLen a b ≤ 74 :=
  ⟨tt4_unavoidable_47, tt4_sharp_46, tt4_not_avoidable2, tt5Minus_all_unavoidable_sharp⟩

end XYXAvoid
