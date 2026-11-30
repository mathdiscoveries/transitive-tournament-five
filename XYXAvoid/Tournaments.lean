/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.Morphisms

import Mathlib.Tactic

set_option maxRecDepth 2048

/-!
# Sharp Non-2-Avoidability of `TT 3` and `C3` (Length 17) & Transitive Tournament Threshold

This module proves unconditionally (via compact kernel-verified binary decision trees,
ZERO `native_decide`):

1. **`tt3_unavoidable_17`**: Every binary word of length `17` contains an occurrence of
   `F_{TT3}` (132-leaf witness tree for prefix `0`, extended to `1` by bit-flip symmetry).
   Corollary **`tt3_not_avoidable2`**: `¬ Avoidable2 (TT 3)`.
2. **`tt3_sharp_16`**: The explicit length-16 word `0011010110101100` avoids `F_{TT3}`,
   proving `17` is sharp.
3. **`c3_unavoidable_17`**: Every binary word of length `17` contains an occurrence of
   `F_{C3}` (129-leaf witness tree + bit-flip symmetry).
   Corollary **`c3_not_avoidable2`**: `¬ Avoidable2 C3`.
4. **`c3_sharp_16`**: The same length-16 word `0011010110101100` avoids `F_{C3}`,
   proving `17` is sharp.
5. **`tt_k_avoidable2_of_U_avoids_tt5`** and **`tt_k_avoidability_threshold`**:
   Connects `AvoidsDigraphInf (TT 5) U` (R17-1-1) to `∀ k ≥ 5, Avoidable2 (TT k)`, and
   packages the exact threshold `∀ k ≥ 3, Avoidable2 (TT k) ↔ 5 ≤ k` parameterized cleanly
   by `h_tt4_unavoid : ¬ Avoidable2 (TT 4)` and `h_U_avoids_tt5 : AvoidsDigraphInf (TT 5) U`.
-/

@[expose] public section

namespace XYXAvoid

section CertTrees

/-- Compact binary decision tree certifying that every sufficiently long binary word
extending a prefix contains an occurrence of a 3-vertex XYX-formula (`TT 3` or `C3`). -/
inductive CertTree3 where
  | leaf (a b c : List Bool) (p1 p2 p3 : ℕ) : CertTree3
  | branch (l r : CertTree3) : CertTree3

/-- Boolean check that `u` occurs in `w` starting at index `p`. -/
def checkFactorAt (u w : List Bool) (p : ℕ) : Bool :=
  (w.drop p).take u.length == u

theorem isFactor_of_checkFactorAt {u w : List Bool} {p : ℕ}
    (h : checkFactorAt u w p = true) : IsFactor u w :=
  isFactor_of_extract p (beq_iff_eq.mp h)

/-- Recursive verifier for a `TT 3` witness tree (`0→1, 0→2, 1→2`). -/
def checkTT3Tree : CertTree3 → List Bool → ℕ → Bool
  | .leaf a b c p1 p2 p3, pref, _ =>
    !a.isEmpty && !b.isEmpty && !c.isEmpty &&
    checkFactorAt (a ++ b ++ a) pref p1 &&
    checkFactorAt (a ++ c ++ a) pref p2 &&
    checkFactorAt (b ++ c ++ b) pref p3
  | .branch l r, pref, d + 1 =>
    checkTT3Tree l (pref ++ [false]) d && checkTT3Tree r (pref ++ [true]) d
  | .branch _ _, _, 0 => false

/-- Recursive verifier for a `C3` witness tree (`0→1, 1→2, 2→0`). -/
def checkC3Tree : CertTree3 → List Bool → ℕ → Bool
  | .leaf a b c p1 p2 p3, pref, _ =>
    !a.isEmpty && !b.isEmpty && !c.isEmpty &&
    checkFactorAt (a ++ b ++ a) pref p1 &&
    checkFactorAt (b ++ c ++ b) pref p2 &&
    checkFactorAt (c ++ a ++ c) pref p3
  | .branch l r, pref, d + 1 =>
    checkC3Tree l (pref ++ [false]) d && checkC3Tree r (pref ++ [true]) d
  | .branch _ _, _, 0 => false

private theorem prefix_extend_of_lt {pref w : List Bool} (hp : pref <+: w)
    (hlt : pref.length < w.length) :
    pref ++ [w[pref.length]] <+: w := by
  rcases hp with ⟨s, rfl⟩
  cases s with
  | nil => simp at hlt
  | cons b s' =>
    refine ⟨s', ?_⟩
    have hb : (pref ++ b :: s')[pref.length] = b := by
      rw [List.getElem_append_right le_rfl]
      simp
    simp [hb]

/-- Soundness of `checkTT3Tree`: if the verifier accepts `(t, pref, d)`, then every binary
word `w` of length `pref.length + d` extending `pref` contains an occurrence of `TT 3`. -/
theorem checkTT3Tree_sound (t : CertTree3) :
    ∀ (pref : List Bool) (d : ℕ), checkTT3Tree t pref d = true →
      ∀ (w : List Bool), pref <+: w → w.length = pref.length + d →
        OccursDigraph (TT 3) w := by
  induction t with
  | leaf a b c p1 p2 p3 =>
    intro pref d hchk w hp _
    simp only [checkTT3Tree, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩
    apply occursDigraph_of_prefix _ hp
    let h : Fin 3 → List Bool
      | 0 => a
      | 1 => b
      | 2 => c
    refine ⟨h, ?_, ?_⟩
    · intro v; fin_cases v <;> assumption
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals simp only [TT] at huv
      all_goals try exact absurd huv (by decide)
      · exact isFactor_of_checkFactorAt h1
      · exact isFactor_of_checkFactorAt h2
      · exact isFactor_of_checkFactorAt h3
  | branch l r ihl ihr =>
    intro pref d hchk w hp hlen
    cases d with
    | zero => simp [checkTT3Tree] at hchk
    | succ d =>
      simp only [checkTT3Tree, Bool.and_eq_true] at hchk
      have hlt : pref.length < w.length := by omega
      have hext := prefix_extend_of_lt hp hlt
      cases hb : w[pref.length]
      · rw [hb] at hext
        exact ihl (pref ++ [false]) d hchk.1 w hext (by simp; omega)
      · rw [hb] at hext
        exact ihr (pref ++ [true]) d hchk.2 w hext (by simp; omega)

/-- Soundness of `checkC3Tree`: if the verifier accepts `(t, pref, d)`, then every binary
word `w` of length `pref.length + d` extending `pref` contains an occurrence of `C3`. -/
theorem checkC3Tree_sound (t : CertTree3) :
    ∀ (pref : List Bool) (d : ℕ), checkC3Tree t pref d = true →
      ∀ (w : List Bool), pref <+: w → w.length = pref.length + d →
        OccursDigraph C3 w := by
  induction t with
  | leaf a b c p1 p2 p3 =>
    intro pref d hchk w hp _
    simp only [checkC3Tree, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩
    apply occursDigraph_of_prefix _ hp
    let h : Fin 3 → List Bool
      | 0 => a
      | 1 => b
      | 2 => c
    refine ⟨h, ?_, ?_⟩
    · intro v; fin_cases v <;> assumption
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals simp only [C3] at huv
      all_goals try exact absurd huv (by decide)
      · exact isFactor_of_checkFactorAt h1
      · exact isFactor_of_checkFactorAt h2
      · exact isFactor_of_checkFactorAt h3
  | branch l r ihl ihr =>
    intro pref d hchk w hp hlen
    cases d with
    | zero => simp [checkC3Tree] at hchk
    | succ d =>
      simp only [checkC3Tree, Bool.and_eq_true] at hchk
      have hlt : pref.length < w.length := by omega
      have hext := prefix_extend_of_lt hp hlt
      cases hb : w[pref.length]
      · rw [hb] at hext
        exact ihl (pref ++ [false]) d hchk.1 w hext (by simp; omega)
      · rw [hb] at hext
        exact ihr (pref ++ [true]) d hchk.2 w hext (by simp; omega)

local notation "F" => false
local notation "T" => true

/-- Compact 132-leaf witness tree proving every binary word of length 17 starting with `0`
contains an occurrence of `F_{TT3}`. -/
def tt3CertTree : CertTree3 :=
  .branch
    (
    .branch
      (
      .leaf [F] [F] [F] 0 0 0
      )
      (
      .branch
        (
        .branch
          (
          .branch
            (
            .leaf [F] [F] [T] 3 1 1
            )
            (
            .branch
              (
              .branch
                (
                .branch (.leaf [F] [F] [T] 6 1 1) (.leaf [F,F,T] [F,F,T] [F,F,T] 0 0 0)
                )
                (
                .branch (.leaf [F] [T,F] [F,T,F] 1 0 2) (.leaf [F] [T] [F,T] 1 0 5)
                )
              )
              (
              .branch (.leaf [F] [T,F] [F,T] 1 0 2) (.leaf [F] [T] [T] 1 1 5)
              )
            )
          )
          (
          .branch
            (
            .branch
              (
              .branch
                (
                .leaf [F] [T] [F] 1 5 2
                )
                (
                .branch
                  (
                  .branch
                    (
                    .leaf [F] [F,T] [F,T,F] 0 5 1
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .branch
                          (
                          .leaf [F] [T] [F] 1 10 2
                          )
                          (
                          .branch
                            (
                            .branch
                              (
                              .leaf [F] [F,T] [F,T,F] 0 10 1
                              )
                              (
                              .leaf [F,F,T,F,T] [F,F,T,F,T] [F,F,T,F,T] 0 0 0
                              )
                            )
                            (
                            .branch
                              (
                              .leaf [F] [T,F] [F,T] 3 0 9
                              )
                              (
                              .leaf [F] [T] [T] 1 1 12
                              )
                            )
                          )
                        )
                        (
                        .leaf [F] [F,T] [F,T] 0 0 6
                        )
                      )
                      (
                      .leaf [F] [T] [F,T] 1 0 7
                      )
                    )
                  )
                  (
                  .branch (.leaf [F] [T,F] [F,T] 3 0 4) (.leaf [F] [T] [T] 1 1 7)
                  )
                )
              )
              (
              .leaf [F] [F,T] [F,T] 0 0 1
              )
            )
            (
            .leaf [F] [T] [F,T] 1 0 2
            )
          )
        )
        (
        .branch
          (
          .branch
            (
            .branch
              (
              .leaf [F] [F] [F] 4 4 4
              )
              (
              .branch
                (
                .branch
                  (
                  .leaf [F] [F,T] [T,F] 4 5 1
                  )
                  (
                  .branch
                    (
                    .branch (.leaf [F] [F,T] [T,F] 4 7 1) (.leaf [F] [F,T] [F,T] 4 4 5)
                    )
                    (
                    .leaf [F] [T] [F,T] 5 4 6
                    )
                  )
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch
                      (
                      .leaf [F] [F] [F] 8 8 8
                      )
                      (
                      .branch
                        (
                        .leaf [T,F] [F] [F,T] 7 3 8
                        )
                        (
                        .leaf [F,F,T,T] [F,F,T,T] [F,F,T,T] 0 0 0
                        )
                      )
                    )
                    (
                    .leaf [F,T] [T] [T,F] 5 1 6
                    )
                  )
                  (
                  .leaf [T] [T] [T] 6 6 6
                  )
                )
              )
            )
            (
            .branch
              (
              .branch
                (
                .leaf [F] [T] [T,F] 4 4 2
                )
                (
                .branch
                  (
                  .leaf [T] [T,F] [T,F] 2 2 3
                  )
                  (
                  .branch
                    (
                    .branch
                      (
                      .branch (.leaf [F] [T] [F] 4 9 3) (.leaf [T] [F,T] [T,F] 5 2 6)
                      )
                      (
                      .branch
                        (
                        .branch
                          (
                          .leaf [F] [T] [T,F] 4 9 2
                          )
                          (
                          .branch
                            (
                            .leaf [T] [T,F] [T,F] 2 2 8
                            )
                            (
                            .branch
                              (
                              .branch
                                (
                                .branch
                                  (
                                  .leaf [F] [T] [F] 4 14 3
                                  )
                                  (
                                  .leaf [T] [F,T] [T,F] 5 2 11
                                  )
                                )
                                (
                                .leaf [F] [F,T,T,F,T] [F,T,T,F,T] 0 0 1
                                )
                              )
                              (
                              .leaf [F] [T] [T] 4 4 12
                              )
                            )
                          )
                        )
                        (
                        .leaf [F] [T] [F,T,T,F,T] 4 0 5
                        )
                      )
                    )
                    (
                    .leaf [F] [T] [T] 4 4 7
                    )
                  )
                )
              )
              (
              .branch
                (
                .branch
                  (
                  .branch (.leaf [F] [F] [F] 7 7 7) (.leaf [T] [F,T] [T,F] 3 2 4)
                  )
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T] [T,F] 7 7 2) (.leaf [T] [F,T] [T,F,T] 3 2 4)
                    )
                    (
                    .leaf [F] [F,T,T] [F,T,T] 0 0 1
                    )
                  )
                )
                (
                .leaf [T] [F] [F,T,T] 3 3 0
                )
              )
            )
          )
          (
          .leaf [T] [T] [T] 2 2 2
          )
        )
      )
    )
    (
    .branch
      (
      .branch
        (
        .branch
          (
          .leaf [F] [F] [T] 2 0 0
          )
          (
          .branch
            (
            .branch
              (
              .branch
                (
                .leaf [F] [F] [T] 5 0 0
                )
                (
                .branch
                  (
                  .leaf [F] [F,T,F] [F,T,F] 2 2 0
                  )
                  (
                  .branch (.leaf [F] [T,F] [F,T] 0 2 4) (.leaf [F] [T] [T] 0 0 7)
                  )
                )
              )
              (
              .branch
                (
                .branch
                  (
                  .branch
                    (
                    .leaf [F] [T] [F] 0 7 4
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .leaf [F] [T,F] [F,T,F] 0 7 1
                        )
                        (
                        .branch
                          (
                          .branch
                            (
                            .branch
                              (
                              .leaf [F] [T] [F] 0 12 4
                              )
                              (
                              .leaf [F,T] [F,T,F,F,T] [F,T,F,F,T] 3 3 0
                              )
                            )
                            (
                            .leaf [F] [F,T] [F,T] 2 2 8
                            )
                          )
                          (
                          .leaf [F] [T] [F,T] 0 2 9
                          )
                        )
                      )
                      (
                      .branch (.leaf [F] [T,F] [F,T] 0 2 6) (.leaf [F] [T] [T] 0 0 9)
                      )
                    )
                  )
                  (
                  .leaf [F] [F,T] [F,T] 2 2 3
                  )
                )
                (
                .leaf [F] [T] [F,T] 0 2 4
                )
              )
            )
            (
            .branch
              (
              .branch
                (
                .branch (.leaf [F] [F] [T] 6 0 0) (.leaf [F,T] [F] [T,F] 0 3 0)
                )
                (
                .leaf [F] [T] [T,F] 0 0 4
                )
              )
              (
              .leaf [F] [T] [T] 0 0 4
              )
            )
          )
        )
        (
        .branch
          (
          .branch
            (
            .branch
              (
              .leaf [F] [T] [F] 0 4 1
              )
              (
              .branch
                (
                .branch
                  (
                  .leaf [F] [F,T] [F,T,F] 4 4 0
                  )
                  (
                  .branch
                    (
                    .branch
                      (
                      .branch
                        (
                        .leaf [F] [T] [F] 0 9 1
                        )
                        (
                        .branch
                          (
                          .branch
                            (
                            .leaf [F] [T,F] [F,T,F] 2 9 3
                            )
                            (
                            .branch
                              (
                              .leaf [F] [F,T,F,T,F] [F,T,F,T,F] 4 4 0
                              )
                              (
                              .leaf [F] [T] [F,T] 0 4 11
                              )
                            )
                          )
                          (
                          .branch
                            (
                            .leaf [F] [T,F] [F,T] 2 4 8
                            )
                            (
                            .leaf [F] [T] [T] 0 0 11
                            )
                          )
                        )
                      )
                      (
                      .leaf [F] [F,T] [F,T] 4 4 5
                      )
                    )
                    (
                    .leaf [F] [T] [F,T] 0 4 6
                    )
                  )
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T] [F] 0 8 1) (.leaf [F,T] [F] [T,F] 2 5 2)
                    )
                    (
                    .leaf [F] [T] [T,F] 0 2 6
                    )
                  )
                  (
                  .leaf [F] [T] [T] 0 0 6
                  )
                )
              )
            )
            (
            .leaf [F,T] [F,T] [F,T] 0 0 0
            )
          )
          (
          .branch
            (
            .branch
              (
              .branch
                (
                .leaf [F] [T] [F] 0 5 1
                )
                (
                .branch
                  (
                  .leaf [F] [T] [F,T] 0 5 1
                  )
                  (
                  .branch (.leaf [T,F] [T] [F,T] 1 4 1) (.leaf [F] [T] [T] 0 0 7)
                  )
                )
              )
              (
              .branch
                (
                .branch
                  (
                  .leaf [F] [T] [T,F] 0 5 3
                  )
                  (
                  .branch
                    (
                    .leaf [T] [T,F] [T,F] 3 3 4
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .branch
                          (
                          .leaf [F] [T] [F] 0 10 1
                          )
                          (
                          .leaf [T] [F,T] [T,F] 1 3 7
                          )
                        )
                        (
                        .branch
                          (
                          .branch
                            (
                            .leaf [F] [T] [T,F] 0 10 3
                            )
                            (
                            .branch
                              (
                              .leaf [T] [T,F] [T,F] 3 3 9
                              )
                              (
                              .leaf [F,T,F,T,T] [F,T,F,T,T] [F,T,F,T,T] 0 0 0
                              )
                            )
                          )
                          (
                          .leaf [T] [F,T] [T,F,T] 1 8 2
                          )
                        )
                      )
                      (
                      .leaf [F] [T] [T] 0 0 8
                      )
                    )
                  )
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T] [F] 0 8 1) (.leaf [T] [F,T] [T,F] 1 3 5)
                    )
                    (
                    .leaf [T] [T,F,T] [T,F,T] 3 3 1
                    )
                  )
                  (
                  .leaf [F] [T] [T] 0 0 6
                  )
                )
              )
            )
            (
            .leaf [F] [T] [T] 0 0 3
            )
          )
        )
      )
      (
      .branch
        (
        .branch
          (
          .branch
            (
            .leaf [F] [F] [F] 3 3 3
            )
            (
            .branch
              (
              .branch
                (
                .leaf [F] [F,T] [T,F] 3 4 0
                )
                (
                .branch
                  (
                  .branch (.leaf [F] [F,T] [T,F] 3 6 0) (.leaf [F] [F,T] [F,T] 3 3 4)
                  )
                  (
                  .leaf [F] [T] [F,T] 4 3 5
                  )
                )
              )
              (
              .branch
                (
                .branch
                  (
                  .branch
                    (
                    .leaf [F] [F] [F] 7 7 7
                    )
                    (
                    .branch
                      (
                      .leaf [T,F] [F] [F,T] 6 2 7
                      )
                      (
                      .branch
                        (
                        .leaf [F] [F,T,T,F] [F,T,T,F] 3 3 0
                        )
                        (
                        .leaf [T] [T] [T] 9 9 9
                        )
                      )
                    )
                  )
                  (
                  .leaf [F,T] [T] [T,F] 4 0 5
                  )
                )
                (
                .leaf [T] [T] [T] 5 5 5
                )
              )
            )
          )
          (
          .branch
            (
            .branch
              (
              .leaf [F] [T] [T,F] 3 3 1
              )
              (
              .branch
                (
                .leaf [T] [T,F] [T,F] 1 1 2
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T] [F] 3 8 2) (.leaf [T] [F,T] [T,F] 4 1 5)
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .leaf [F] [T] [T,F] 3 8 1
                        )
                        (
                        .branch
                          (
                          .leaf [T] [T,F] [T,F] 1 1 7
                          )
                          (
                          .branch
                            (
                            .branch
                              (
                              .branch
                                (
                                .leaf [F] [T] [F] 3 13 2
                                )
                                (
                                .leaf [T] [F,T] [T,F] 4 1 10
                                )
                              )
                              (
                              .leaf [F,T] [F,T,T,F,T] [F,T,T,F,T] 3 3 0
                              )
                            )
                            (
                            .leaf [F] [T] [T] 3 3 11
                            )
                          )
                        )
                      )
                      (
                      .leaf [T] [T,F] [T,F,T] 1 6 2
                      )
                    )
                  )
                  (
                  .leaf [F] [T] [T] 3 3 6
                  )
                )
              )
            )
            (
            .branch
              (
              .branch
                (
                .branch (.leaf [F] [F] [F] 6 6 6) (.leaf [T] [F,T] [T,F] 2 1 3)
                )
                (
                .branch
                  (
                  .branch (.leaf [F] [T] [T,F] 6 6 1) (.leaf [T] [F,T] [T,F,T] 2 1 3)
                  )
                  (
                  .leaf [F,T,T] [F,T,T] [F,T,T] 0 0 0
                  )
                )
              )
              (
              .leaf [T] [T] [F] 4 2 2
              )
            )
          )
        )
        (
        .leaf [T] [T] [T] 1 1 1
        )
      )
    )

/-- Compact 129-leaf witness tree proving every binary word of length 17 starting with `0`
contains an occurrence of `F_{C3}`. -/
def c3CertTree : CertTree3 :=
  .branch
    (
    .branch
      (
      .leaf [F] [F] [F] 0 0 0
      )
      (
      .branch
        (
        .branch
          (
          .branch
            (
            .leaf [F] [F] [F] 3 3 3
            )
            (
            .branch
              (
              .branch
                (
                .branch (.leaf [F] [F] [F] 6 6 6) (.leaf [F,F,T] [F,F,T] [F,F,T] 0 0 0)
                )
                (
                .branch (.leaf [F] [F,T,F] [F,T] 0 1 1) (.leaf [F] [T] [F,T] 1 5 1)
                )
              )
              (
              .branch (.leaf [F] [T,F] [F,T] 1 2 1) (.leaf [T] [T] [T] 5 5 5)
              )
            )
          )
          (
          .branch
            (
            .branch
              (
              .branch
                (
                .leaf [F] [T] [F] 1 2 5
                )
                (
                .branch
                  (
                  .branch
                    (
                    .leaf [F] [F,T,F] [T,F] 5 1 4
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .branch
                          (
                          .leaf [F] [T] [F] 1 2 10
                          )
                          (
                          .branch
                            (
                            .branch
                              (
                              .leaf [F] [F,T,F] [T,F] 10 1 4
                              )
                              (
                              .leaf [F,F,T,F,T] [F,F,T,F,T] [F,F,T,F,T] 0 0 0
                              )
                            )
                            (
                            .branch
                              (
                              .leaf [F] [T,F] [F,T] 3 9 3
                              )
                              (
                              .leaf [F] [T] [T] 1 12 2
                              )
                            )
                          )
                        )
                        (
                        .leaf [F] [F,T] [F,T] 0 6 3
                        )
                      )
                      (
                      .leaf [F] [T] [F,T] 1 7 3
                      )
                    )
                  )
                  (
                  .branch (.leaf [F] [T,F] [F,T] 3 4 3) (.leaf [F] [T] [T] 1 7 2)
                  )
                )
              )
              (
              .leaf [F,T] [F,T] [F,T] 1 1 1
              )
            )
            (
            .branch
              (
              .branch
                (
                .branch (.leaf [F] [T] [F] 1 2 6) (.leaf [T] [F,T] [T,F] 2 3 2)
                )
                (
                .leaf [F] [F,T] [T] 0 3 2
                )
              )
              (
              .leaf [F] [T] [T] 1 4 2
              )
            )
          )
        )
        (
        .branch
          (
          .branch
            (
            .branch
              (
              .leaf [F] [F] [F] 4 4 4
              )
              (
              .branch
                (
                .leaf [F] [F,T] [T,F] 4 1 3
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch
                      (
                      .leaf [F] [F] [F] 8 8 8
                      )
                      (
                      .branch
                        (
                        .leaf [F] [F,T] [T,F] 8 1 7
                        )
                        (
                        .leaf [F,F,T,T] [F,F,T,T] [F,F,T,T] 0 0 0
                        )
                      )
                    )
                    (
                    .leaf [T] [T,F] [F,T] 6 3 5
                    )
                  )
                  (
                  .leaf [T] [T] [T] 6 6 6
                  )
                )
              )
            )
            (
            .branch
              (
              .branch
                (
                .branch
                  (
                  .leaf [F] [T] [F] 4 3 6
                  )
                  (
                  .branch
                    (
                    .leaf [F] [T] [T,F] 4 2 5
                    )
                    (
                    .branch (.leaf [F] [T,F] [F,T] 4 5 4) (.leaf [F] [T] [T] 4 8 3)
                    )
                  )
                )
                (
                .branch
                  (
                  .leaf [T,F] [T,F] [T,F] 3 3 3
                  )
                  (
                  .branch
                    (
                    .branch
                      (
                      .branch (.leaf [F] [T] [F] 4 3 9) (.leaf [T] [F,T] [T,F] 5 6 5)
                      )
                      (
                      .branch
                        (
                        .branch
                          (
                          .leaf [F] [T,F] [T] 9 5 3
                          )
                          (
                          .branch
                            (
                            .leaf [T] [T,F] [T,F] 2 8 5
                            )
                            (
                            .branch
                              (
                              .branch
                                (
                                .branch
                                  (
                                  .leaf [F] [T] [F] 4 3 14
                                  )
                                  (
                                  .leaf [T] [F,T] [T,F] 5 11 5
                                  )
                                )
                                (
                                .leaf [F,T,T,F,T] [F,T,T,F,T] [F,T,T,F,T] 1 1 1
                                )
                              )
                              (
                              .leaf [F] [T] [T] 4 12 3
                              )
                            )
                          )
                        )
                        (
                        .leaf [T] [T,F,T] [F,T] 7 3 1
                        )
                      )
                    )
                    (
                    .leaf [F] [T] [T] 4 7 3
                    )
                  )
                )
              )
              (
              .branch
                (
                .branch
                  (
                  .branch (.leaf [F] [F] [F] 7 7 7) (.leaf [T] [F,T] [T,F] 3 4 3)
                  )
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T,F] [T] 7 3 3) (.leaf [T] [T,F,T] [T,F] 2 3 3)
                    )
                    (
                    .leaf [F,T,T] [F,T,T] [F,T,T] 1 1 1
                    )
                  )
                )
                (
                .leaf [T] [T] [T] 5 5 5
                )
              )
            )
          )
          (
          .leaf [T] [T] [T] 2 2 2
          )
        )
      )
    )
    (
    .branch
      (
      .branch
        (
        .branch
          (
          .leaf [F] [F] [F] 2 2 2
          )
          (
          .branch
            (
            .branch
              (
              .branch
                (
                .leaf [F] [F] [F] 5 5 5
                )
                (
                .branch
                  (
                  .leaf [F,T,F] [F,T,F] [F,T,F] 0 0 0
                  )
                  (
                  .branch (.leaf [F] [T,F] [F,T] 0 4 0) (.leaf [T] [T] [T] 7 7 7)
                  )
                )
              )
              (
              .branch
                (
                .branch
                  (
                  .branch
                    (
                    .leaf [F] [T] [F] 0 4 7
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .leaf [F] [F,T,F] [F,T] 7 0 0
                        )
                        (
                        .branch
                          (
                          .branch
                            (
                            .branch
                              (
                              .leaf [F] [T] [F] 0 4 12
                              )
                              (
                              .leaf [F,T,F,F,T] [F,T,F,F,T] [F,T,F,F,T] 0 0 0
                              )
                            )
                            (
                            .leaf [F] [F,T] [F,T] 2 8 0
                            )
                          )
                          (
                          .leaf [F] [T] [F,T] 0 9 0
                          )
                        )
                      )
                      (
                      .branch (.leaf [F] [T,F] [F,T] 0 6 0) (.leaf [F] [T] [T] 0 9 4)
                      )
                    )
                  )
                  (
                  .leaf [F] [F,T] [F,T] 2 3 0
                  )
                )
                (
                .leaf [F] [T] [F,T] 0 4 0
                )
              )
            )
            (
            .branch (.leaf [F] [T,F] [F,T] 0 1 0) (.leaf [T] [T] [T] 4 4 4)
            )
          )
        )
        (
        .branch
          (
          .branch
            (
            .branch
              (
              .leaf [F] [T] [F] 0 1 4
              )
              (
              .branch
                (
                .branch
                  (
                  .leaf [F] [F,T,F] [T,F] 4 0 3
                  )
                  (
                  .branch
                    (
                    .branch
                      (
                      .branch
                        (
                        .leaf [F] [T] [F] 0 1 9
                        )
                        (
                        .branch
                          (
                          .branch
                            (
                            .leaf [F] [F,T,F] [T,F] 9 0 3
                            )
                            (
                            .branch
                              (
                              .leaf [F,T,F,T,F] [F,T,F,T,F] [F,T,F,T,F] 0 0 0
                              )
                              (
                              .leaf [F] [T] [F,T] 0 11 2
                              )
                            )
                          )
                          (
                          .branch
                            (
                            .leaf [F] [T,F] [F,T] 2 8 2
                            )
                            (
                            .leaf [F] [T] [T] 0 11 1
                            )
                          )
                        )
                      )
                      (
                      .leaf [F] [F,T] [F,T] 4 5 2
                      )
                    )
                    (
                    .leaf [F] [T] [F,T] 0 6 2
                    )
                  )
                )
                (
                .branch (.leaf [F] [T,F] [F,T] 2 3 2) (.leaf [F] [T] [T] 0 6 1)
                )
              )
            )
            (
            .leaf [F,T] [F,T] [F,T] 0 0 0
            )
          )
          (
          .branch
            (
            .branch
              (
              .branch (.leaf [F] [T] [F] 0 1 5) (.leaf [T] [F,T] [T,F] 1 2 1)
              )
              (
              .branch
                (
                .branch
                  (
                  .leaf [F] [T,F] [T] 5 1 1
                  )
                  (
                  .branch
                    (
                    .leaf [T] [T,F] [T,F] 3 4 1
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .branch
                          (
                          .leaf [F] [T] [F] 0 1 10
                          )
                          (
                          .leaf [T] [F,T] [T,F] 1 7 1
                          )
                        )
                        (
                        .branch
                          (
                          .branch
                            (
                            .leaf [F] [T,F] [T] 10 1 1
                            )
                            (
                            .branch
                              (
                              .leaf [T] [T,F] [T,F] 3 9 1
                              )
                              (
                              .leaf [F,T,F,T,T] [F,T,F,T,T] [F,T,F,T,T] 0 0 0
                              )
                            )
                          )
                          (
                          .leaf [T] [T,F,T] [T,F] 8 1 1
                          )
                        )
                      )
                      (
                      .leaf [F] [T] [T] 0 8 1
                      )
                    )
                  )
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T] [F] 0 1 8) (.leaf [T] [F,T] [T,F] 1 5 1)
                    )
                    (
                    .leaf [T,F,T] [T,F,T] [T,F,T] 1 1 1
                    )
                  )
                  (
                  .leaf [F] [T] [T] 0 6 1
                  )
                )
              )
            )
            (
            .leaf [F] [T] [T] 0 3 1
            )
          )
        )
      )
      (
      .branch
        (
        .branch
          (
          .branch
            (
            .leaf [F] [F] [F] 3 3 3
            )
            (
            .branch
              (
              .leaf [F] [F,T] [T,F] 3 0 2
              )
              (
              .branch
                (
                .branch
                  (
                  .branch
                    (
                    .leaf [F] [F] [F] 7 7 7
                    )
                    (
                    .branch
                      (
                      .leaf [F] [F,T] [T,F] 7 0 6
                      )
                      (
                      .branch
                        (
                        .leaf [F,T,T,F] [F,T,T,F] [F,T,T,F] 0 0 0
                        )
                        (
                        .leaf [T] [T] [T] 9 9 9
                        )
                      )
                    )
                  )
                  (
                  .leaf [T] [T,F] [F,T] 5 2 4
                  )
                )
                (
                .leaf [T] [T] [T] 5 5 5
                )
              )
            )
          )
          (
          .branch
            (
            .branch
              (
              .branch
                (
                .leaf [F] [T] [F] 3 2 5
                )
                (
                .branch
                  (
                  .leaf [F] [T] [T,F] 3 1 4
                  )
                  (
                  .branch (.leaf [F] [T,F] [F,T] 3 4 3) (.leaf [F] [T] [T] 3 7 2)
                  )
                )
              )
              (
              .branch
                (
                .leaf [T,F] [T,F] [T,F] 2 2 2
                )
                (
                .branch
                  (
                  .branch
                    (
                    .branch (.leaf [F] [T] [F] 3 2 8) (.leaf [T] [F,T] [T,F] 4 5 4)
                    )
                    (
                    .branch
                      (
                      .branch
                        (
                        .leaf [F] [T,F] [T] 8 4 2
                        )
                        (
                        .branch
                          (
                          .leaf [T] [T,F] [T,F] 1 7 4
                          )
                          (
                          .branch
                            (
                            .branch
                              (
                              .branch
                                (
                                .leaf [F] [T] [F] 3 2 13
                                )
                                (
                                .leaf [T] [F,T] [T,F] 4 10 4
                                )
                              )
                              (
                              .leaf [F,T,T,F,T] [F,T,T,F,T] [F,T,T,F,T] 0 0 0
                              )
                            )
                            (
                            .leaf [F] [T] [T] 3 11 2
                            )
                          )
                        )
                      )
                      (
                      .leaf [T] [T,F,T] [F,T] 6 2 0
                      )
                    )
                  )
                  (
                  .leaf [F] [T] [T] 3 6 2
                  )
                )
              )
            )
            (
            .branch
              (
              .branch
                (
                .branch (.leaf [F] [F] [F] 6 6 6) (.leaf [T] [F,T] [T,F] 2 3 2)
                )
                (
                .branch
                  (
                  .branch (.leaf [F] [T,F] [T] 6 2 2) (.leaf [T] [T,F,T] [T,F] 1 2 2)
                  )
                  (
                  .leaf [F,T,T] [F,T,T] [F,T,T] 0 0 0
                  )
                )
              )
              (
              .leaf [T] [T] [T] 4 4 4
              )
            )
          )
        )
        (
        .leaf [T] [T] [T] 1 1 1
        )
      )
    )

theorem tt3CertTree_valid : checkTT3Tree tt3CertTree [false] 16 = true := rfl

theorem c3CertTree_valid : checkC3Tree c3CertTree [false] 16 = true := rfl

/-- **Unconditional Length-17 Unavoidability of `TT 3`**:
Every binary word of length `17` contains an occurrence of `F_{TT3}`. -/
theorem tt3_unavoidable_17 (w : List Bool) (hw : w.length = 17) :
    OccursDigraph (TT 3) w := by
  cases w with
  | nil => simp at hw
  | cons b t =>
    cases b with
    | false =>
      exact checkTT3Tree_sound tt3CertTree [false] 16 tt3CertTree_valid (false :: t)
        ⟨t, rfl⟩ (by simpa using hw)
    | true =>
      rw [← occursDigraph_map_not_iff]
      exact checkTT3Tree_sound tt3CertTree [false] 16 tt3CertTree_valid
        ((true :: t).map Bool.not) ⟨t.map Bool.not, rfl⟩ (by simpa using hw)

/-- **Unconditional Non-2-Avoidability of `TT 3`**. -/
theorem tt3_not_avoidable2 : ¬ Avoidable2 (TT 3) :=
  not_avoidable2_of_forall_len 17 tt3_unavoidable_17

/-- **Unconditional Length-17 Unavoidability of `C3`**:
Every binary word of length `17` contains an occurrence of `F_{C3}`. -/
theorem c3_unavoidable_17 (w : List Bool) (hw : w.length = 17) :
    OccursDigraph C3 w := by
  cases w with
  | nil => simp at hw
  | cons b t =>
    cases b with
    | false =>
      exact checkC3Tree_sound c3CertTree [false] 16 c3CertTree_valid (false :: t)
        ⟨t, rfl⟩ (by simpa using hw)
    | true =>
      rw [← occursDigraph_map_not_iff]
      exact checkC3Tree_sound c3CertTree [false] 16 c3CertTree_valid
        ((true :: t).map Bool.not) ⟨t.map Bool.not, rfl⟩ (by simpa using hw)

/-- **Unconditional Non-2-Avoidability of `C3`**. -/
theorem c3_not_avoidable2 : ¬ Avoidable2 C3 :=
  not_avoidable2_of_forall_len 17 c3_unavoidable_17

end CertTrees

section Sharpness16

/-- Enumerate all non-empty pairs `(u, v)` such that `u ++ v ++ u` starts at index `i` of `w`. -/
def xyxPairsAt (w : List Bool) (i : ℕ) : List (List Bool × List Bool) :=
  (List.range ((w.length - i) / 2)).flatMap fun lx0 =>
    let lx := lx0 + 1
    let x := (w.drop i).take lx
    (List.range (w.length - i - 2 * lx)).filterMap fun ly0 =>
      let ly := ly0 + 1
      if (w.drop (i + lx + ly)).take lx == x then
        some (x, (w.drop (i + lx)).take ly)
      else none

/-- Pure-`Bool` deduplication of word pairs (fast in kernel reduction). -/
def dedupPairs : List (List Bool × List Bool) → List (List Bool × List Bool)
  | [] => []
  | x :: xs => if xs.any (· == x) then dedupPairs xs else x :: dedupPairs xs

theorem mem_dedupPairs {x : List Bool × List Bool} {l : List (List Bool × List Bool)} :
    x ∈ dedupPairs l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupPairs]
  | cons a t ih =>
    simp only [dedupPairs]
    by_cases h : t.any (· == a) = true
    · simp only [h, ↓reduceIte, ih]
      have hat : a ∈ t := by
        rcases List.any_eq_true.mp h with ⟨y, hy, hya⟩
        have : y = a := beq_iff_eq.mp hya
        exact this ▸ hy
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact hat
        · exact ht
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-- Complete deduplicated list of all non-empty pairs `(u, v)` with `IsFactor (u ++ v ++ u) w`. -/
def xyxPairs (w : List Bool) : List (List Bool × List Bool) :=
  dedupPairs ((List.range w.length).flatMap (xyxPairsAt w))

private theorem extract_slice_of_factor {u v w : List Bool}
    (h : IsFactor (u ++ v ++ u) w) :
    ∃ i : ℕ, i + (2 * u.length + v.length) ≤ w.length ∧
      (w.drop i).take u.length = u ∧
      (w.drop (i + u.length)).take v.length = v ∧
      (w.drop (i + u.length + v.length)).take u.length = u := by
  rcases h with ⟨p, s, rfl⟩
  refine ⟨p.length, by simp; omega, ?_, ?_, ?_⟩
  · have heq : p ++ (u ++ v ++ u) ++ s = p ++ (u ++ (v ++ u ++ s)) := by
      simp [List.append_assoc]
    rw [heq, List.drop_left, List.take_left]
  · have heq : p ++ (u ++ v ++ u) ++ s = (p ++ u) ++ (v ++ (u ++ s)) := by
      simp [List.append_assoc]
    rw [heq]
    have hlen : p.length + u.length = (p ++ u).length := by simp
    rw [hlen, List.drop_left, List.take_left]
  · have heq : p ++ (u ++ v ++ u) ++ s = (p ++ u ++ v) ++ (u ++ s) := by
      simp [List.append_assoc]
    rw [heq]
    have hlen : p.length + u.length + v.length = (p ++ u ++ v).length := by
      simp [Nat.add_assoc]
    rw [hlen, List.drop_left, List.take_left]

/-- Completeness of `xyxPairs`: every non-empty pair `(u, v)` with `IsFactor (u ++ v ++ u) w`
appears in `xyxPairs w`. -/
theorem mem_xyxPairs_of_isFactor {u v w : List Bool}
    (hu : u ≠ []) (hv : v ≠ []) (hfac : IsFactor (u ++ v ++ u) w) :
    (u, v) ∈ xyxPairs w := by
  rcases extract_slice_of_factor hfac with ⟨i, hle, h1, h2, h3⟩
  have hlu : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlv : 0 < v.length := List.length_pos_of_ne_nil hv
  rw [xyxPairs, mem_dedupPairs, List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  rw [xyxPairsAt, List.mem_flatMap]
  refine ⟨u.length - 1, List.mem_range.mpr (by omega), ?_⟩
  have hlu' : u.length - 1 + 1 = u.length := by omega
  simp only [hlu', h1, List.mem_filterMap]
  refine ⟨v.length - 1, List.mem_range.mpr (by omega), ?_⟩
  have hlv' : v.length - 1 + 1 = v.length := by omega
  simp only [hlv', h3, beq_self_eq_true, ↓reduceIte, h2]

/-- Boolean detector for `TT 3` occurrences in a finite binary word `w`. -/
def hasTT3 (w : List Bool) : Bool :=
  let ps := xyxPairs w
  ps.any fun p1 =>
    ps.any fun p2 =>
      p1.2 == p2.1 && ps.any fun p3 => p3.1 == p1.1 && p3.2 == p2.2

/-- Boolean detector for `C3` occurrences in a finite binary word `w`. -/
def hasC3 (w : List Bool) : Bool :=
  let ps := xyxPairs w
  ps.any fun p1 =>
    ps.any fun p2 =>
      p1.2 == p2.1 && ps.any fun p3 => p3.1 == p2.2 && p3.2 == p1.1

theorem hasTT3_of_occurs {w : List Bool} (hocc : OccursDigraph (TT 3) w) : hasTT3 w = true := by
  rcases hocc with ⟨h, hne, hadj⟩
  have h01 : (h 0, h 1) ∈ xyxPairs w :=
    mem_xyxPairs_of_isFactor (hne 0) (hne 1) (hadj 0 1 (show (0 : Fin 3).val < (1 : Fin 3).val by decide))
  have h02 : (h 0, h 2) ∈ xyxPairs w :=
    mem_xyxPairs_of_isFactor (hne 0) (hne 2) (hadj 0 2 (show (0 : Fin 3).val < (2 : Fin 3).val by decide))
  have h12 : (h 1, h 2) ∈ xyxPairs w :=
    mem_xyxPairs_of_isFactor (hne 1) (hne 2) (hadj 1 2 (show (1 : Fin 3).val < (2 : Fin 3).val by decide))
  simp only [hasTT3, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨(h 0, h 1), h01, (h 1, h 2), h12, rfl, (h 0, h 2), h02, rfl, rfl⟩

theorem hasC3_of_occurs {w : List Bool} (hocc : OccursDigraph C3 w) : hasC3 w = true := by
  rcases hocc with ⟨h, hne, hadj⟩
  have h01 : (h 0, h 1) ∈ xyxPairs w :=
    mem_xyxPairs_of_isFactor (hne 0) (hne 1) (hadj 0 1 (show ((0 : Fin 3).val + 1) % 3 = (1 : Fin 3).val by decide))
  have h12 : (h 1, h 2) ∈ xyxPairs w :=
    mem_xyxPairs_of_isFactor (hne 1) (hne 2) (hadj 1 2 (show ((1 : Fin 3).val + 1) % 3 = (2 : Fin 3).val by decide))
  have h20 : (h 2, h 0) ∈ xyxPairs w :=
    mem_xyxPairs_of_isFactor (hne 2) (hne 0) (hadj 2 0 (show ((2 : Fin 3).val + 1) % 3 = (0 : Fin 3).val by decide))
  simp only [hasC3, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨(h 0, h 1), h01, (h 1, h 2), h12, rfl, (h 2, h 0), h20, rfl, rfl⟩

/-- Explicit length-16 binary word `0011010110101100` avoiding both `TT 3` and `C3`. -/
def w16Sharp : List Bool :=
  bitsOfNat [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0]

theorem w16Sharp_length : w16Sharp.length = 16 := rfl

theorem hasTT3_w16Sharp : hasTT3 w16Sharp = false := rfl

theorem hasC3_w16Sharp : hasC3 w16Sharp = false := rfl

/-- **Sharpness of 17 for `TT 3`**: `0011010110101100` (length 16) avoids `F_{TT3}`. -/
theorem tt3_sharp_16 : ∃ w : List Bool, w.length = 16 ∧ AvoidsDigraph (TT 3) w := by
  refine ⟨w16Sharp, w16Sharp_length, fun hocc => ?_⟩
  have ht := hasTT3_of_occurs hocc
  rw [hasTT3_w16Sharp] at ht
  cases ht

/-- **Sharpness of 17 for `C3`**: `0011010110101100` (length 16) avoids `F_{C3}`. -/
theorem c3_sharp_16 : ∃ w : List Bool, w.length = 16 ∧ AvoidsDigraph C3 w := by
  refine ⟨w16Sharp, w16Sharp_length, fun hocc => ?_⟩
  have ht := hasC3_of_occurs hocc
  rw [hasC3_w16Sharp] at ht
  cases ht

end Sharpness16

section TournamentThreshold

/-- If `U = τ(b5)` avoids `TT 5` (R17-1-1), then `TT k` is 2-avoidable for every `k ≥ 5`. -/
theorem tt_k_avoidable2_of_U_avoids_tt5 (hU : AvoidsDigraphInf (TT 5) U) :
    ∀ k : ℕ, 5 ≤ k → Avoidable2 (TT k) :=
  tt_k_avoidable2_of_tt5 ⟨U, hU⟩

/-- **Exact Transitive Tournament 2-Avoidability Threshold (R17-1-1)**:
For every `k ≥ 3`, `F_{TTk}` is 2-avoidable if and only if `k ≥ 5`
(unconditionally using `tt3_not_avoidable2` for `k = 3`, parameterized explicitly by
the length-47 tree `h_tt4_unavoid : ¬ Avoidable2 (TT 4)` for `k = 4` and the R17-1-1
124,174-state descent certificate `h_U_avoids_tt5 : AvoidsDigraphInf (TT 5) U` for `k ≥ 5`). -/
theorem tt_k_avoidability_threshold
    (h_tt4_unavoid : ¬ Avoidable2 (TT 4))
    (h_U_avoids_tt5 : AvoidsDigraphInf (TT 5) U) :
    ∀ k : ℕ, 3 ≤ k → (Avoidable2 (TT k) ↔ 5 ≤ k) := by
  intro k hk
  constructor
  · intro hav
    by_contra hlt
    have hcases : k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl
    · exact tt3_not_avoidable2 hav
    · exact h_tt4_unavoid hav
  · exact tt_k_avoidable2_of_U_avoids_tt5 h_U_avoids_tt5 k

end TournamentThreshold

end XYXAvoid
