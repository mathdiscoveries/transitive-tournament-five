/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution

/-!
# Sanity checks for the transitive tournament five Challenge surface

Pure-kernel checks of the trusted definitions in `Challenge.lean`, stated
against the library definitions that `Solution.lean` bridges them to (the
names agree):

* hypothesis-satisfiability witnesses: every theorem of `Challenge.lean` with binders has
  its binders (including every hypothesis) met by concrete data, for example
  the morphisms `fB5` and `tau`, the word `b5` and its factor `012`, the
  tournament `TT 5` with the word `U`, and the arc `0 → 4` of `TT 5`;
* definition calibration tests, each with an affirmative and a negative
  statement on small concrete data: `12` is a factor of `0123` and `000` is
  not a factor of `00`; `TT 3` has the arc `0 → 1` and not `1 → 0`; `U`
  avoids `F_{TT 5}` and does not avoid `F_{TT 3}`; `fB5` is a suffix code and
  `tau` is not; `01` is `B_5`-valid and `00` is not; and so on.

This file is not imported by the library root, so it is not part of the
compared library.
-/

@[expose] public section

namespace XYXAvoid

section NonVacuityWitnesses

/-- A factor of `b5` used below: `012` is the first three letters of `b5`. -/
theorem b5_factor_012 : IsFactorInf ([0, 1, 2] : List (Fin 5)) b5 := by
  refine isFactorInf_of_prefix (n := 17) ?_
  rw [b5_prefix_17]
  exact ⟨[], [3, 4, 2, 1, 0, 4, 2, 3, 0, 1, 0, 4, 2, 1], rfl⟩

/-- `thm_threshold_unconditional` has the binders `k` and `3 ≤ k`. -/
theorem thm_threshold_unconditional_nonvacuous :
    ∃ (k : ℕ) (_ : 3 ≤ k), True :=
  ⟨5, by decide, trivial⟩

/-- `tt3_unavoidable_17` has the binders `w` and `w.length = 17`. -/
theorem tt3_unavoidable_17_nonvacuous :
    ∃ (w : List Bool) (_ : w.length = 17), True :=
  ⟨List.replicate 17 false, List.length_replicate .., trivial⟩

/-- `c3_unavoidable_17` has the binders `w` and `w.length = 17`. -/
theorem c3_unavoidable_17_nonvacuous :
    ∃ (w : List Bool) (_ : w.length = 17), True :=
  ⟨List.replicate 17 true, List.length_replicate .., trivial⟩

/-- `tt4_unavoidable_47` has the binders `w` and `w.length = 47`. -/
theorem tt4_unavoidable_47_nonvacuous :
    ∃ (w : List Bool) (_ : w.length = 47), True :=
  ⟨List.replicate 47 false, List.length_replicate .., trivial⟩

/-- `tt5Minus_all_unavoidable_sharp`: the arc `0 → 4` of `TT 5`. -/
theorem tt5Minus_all_unavoidable_sharp_nonvacuous :
    ∃ (a b : Fin 5) (_ : a.val < b.val), True :=
  ⟨0, 4, by decide, trivial⟩

/-- `fB5_strictly_expanding_on_validB5`: the `B_5`-valid word `012`. -/
theorem fB5_strictly_expanding_on_validB5_nonvacuous :
    ∃ (u : List (Fin 5)) (_ : ValidB5 u) (_ : 3 ≤ u.length), True :=
  ⟨[0, 1, 2], validB5_of_isFactorInf_b5 b5_factor_012, by decide, trivial⟩

/-- `iterMorph_fB5_3_length_ge` has only the binder `w`. -/
theorem iterMorph_fB5_3_length_ge_nonvacuous :
    ∃ (w : List (Fin 5)), True :=
  ⟨[0], trivial⟩

/-- `applyMorph_tau_injective_on_b5_factors`: `u = v = 012`. -/
theorem applyMorph_tau_injective_on_b5_factors_nonvacuous :
    ∃ (u v : List (Fin 5)) (_ : IsFactorInf u b5) (_ : IsFactorInf v b5)
      (_ : applyMorph tau u = applyMorph tau v), True :=
  ⟨[0, 1, 2], [0, 1, 2], b5_factor_012, b5_factor_012, rfl, trivial⟩

/-- `validB5_of_isFactorInf_b5`: the factor `012` of `b5`. -/
theorem validB5_of_isFactorInf_b5_nonvacuous :
    ∃ (u : List (Fin 5)) (_ : IsFactorInf u b5), True :=
  ⟨[0, 1, 2], b5_factor_012, trivial⟩

/-- `fB5_isSuffixCode` unfolds to a statement about two distinct letters. -/
theorem fB5_isSuffixCode_nonvacuous :
    ∃ (a b : Fin 5) (_ : a ≠ b), True :=
  ⟨0, 1, by decide, trivial⟩

/-- `applyMorph_fB5_injective`, unfolded: two words with equal images. -/
theorem applyMorph_fB5_injective_nonvacuous :
    ∃ (u v : List (Fin 5)) (_ : applyMorph fB5 u = applyMorph fB5 v), True :=
  ⟨[0], [0], rfl, trivial⟩

/-- `freeze_or_desub_soundness`: `TT 5` and `U`, one state, an empty `Sat`.
The initial hypothesis is `U_avoids_tt5` and the closure hypothesis holds
vacuously. -/
theorem freeze_or_desub_soundness_nonvacuous :
    ∃ (V α State : Type) (_ : Fintype V) (G : LooplessDigraph V) (W : ℕ → α)
      (freeVars : State → ℕ) (Sat : State → ℕ → Prop) (Cert : Set State)
      (s₀ : State) (_ : s₀ ∈ Cert)
      (_ : ∀ h : V → List α, (∀ v, h v ≠ []) →
        (∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) →
        Sat s₀ (occMeasure h))
      (_ : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ →
        (∃ s' ∈ Cert, freeVars s' < freeVars s ∧ ∃ μ' : ℕ, Sat s' μ') ∨
        (∃ s' ∈ Cert, freeVars s' = freeVars s ∧ ∃ μ' < μ, Sat s' μ')), True :=
  ⟨Fin 5, Bool, Unit, inferInstance, TT 5, U, fun _ => 0, fun _ _ => False,
    Set.univ, (), Set.mem_univ _,
    fun h hne hadj => U_avoids_tt5 ⟨h, hne, hadj⟩,
    fun _ _ _ hf => hf.elim, trivial⟩

/-- `avoidable2_of_hom`: the identity-like map `TT 5 → TT 5`. -/
theorem avoidable2_of_hom_nonvacuous :
    ∃ (V₁ V₂ : Type) (H : LooplessDigraph V₁) (G : LooplessDigraph V₂)
      (_ : DigraphHom H G) (_ : Avoidable2 H), True :=
  ⟨Fin 5, Fin 5, TT 5, TT 5, ttHomOfLe le_rfl, tt5_avoidable2, trivial⟩

/-- `b5_squarefree` has the binders `u` and `u ≠ []`. -/
theorem b5_squarefree_nonvacuous :
    ∃ (u : List (Fin 5)) (_ : u ≠ []), True :=
  ⟨[0], List.cons_ne_nil _ _, trivial⟩

/-- `prefixOf_length`: the identity word. -/
theorem prefixOf_length_nonvacuous :
    ∃ (α : Type) (W : ℕ → α) (n : ℕ), True :=
  ⟨ℕ, fun n => n, 0, trivial⟩

/-- `applyMorph_nil`: the morphism `fB5`. -/
theorem applyMorph_nil_nonvacuous :
    ∃ (α β : Type) (f : α → List β), True :=
  ⟨Fin 5, Fin 5, fB5, trivial⟩

/-- `applyMorph_cons`: `fB5`, the letter `0` and the word `1`. -/
theorem applyMorph_cons_nonvacuous :
    ∃ (α β : Type) (f : α → List β) (a : α) (w : List α), True :=
  ⟨Fin 5, Fin 5, fB5, 0, [1], trivial⟩

/-- `applyMorph_singleton`: `fB5` and the letter `0`. -/
theorem applyMorph_singleton_nonvacuous :
    ∃ (α β : Type) (f : α → List β) (a : α), True :=
  ⟨Fin 5, Fin 5, fB5, 0, trivial⟩

/-- `applyMorph_append`: `fB5` and the words `0`, `1`. -/
theorem applyMorph_append_nonvacuous :
    ∃ (α β : Type) (f : α → List β) (u v : List α), True :=
  ⟨Fin 5, Fin 5, fB5, [0], [1], trivial⟩

/-- `applyMorph_ne_nil`: `tau` and the word `0`. -/
theorem applyMorph_ne_nil_nonvacuous :
    ∃ (α β : Type) (f : α → List β) (_ : ∀ a, f a ≠ []) (w : List α)
      (_ : w ≠ []), True :=
  ⟨Fin 5, Bool, tau, tau_nonempty, [0], List.cons_ne_nil _ _, trivial⟩

/-- `applyMorph_length_ge`: `tau` and the word `0`. -/
theorem applyMorph_length_ge_nonvacuous :
    ∃ (α β : Type) (f : α → List β) (_ : ∀ a, f a ≠ []) (w : List α), True :=
  ⟨Fin 5, Bool, tau, tau_nonempty, [0], trivial⟩

/-- `iterMorph_zero`: `fB5` and the word `0`. -/
theorem iterMorph_zero_nonvacuous :
    ∃ (α : Type) (f : α → List α) (w : List α), True :=
  ⟨Fin 5, fB5, [0], trivial⟩

/-- `iterMorph_succ`: `fB5`, `n = 1` and the word `0`. -/
theorem iterMorph_succ_nonvacuous :
    ∃ (α : Type) (f : α → List α) (n : ℕ) (w : List α), True :=
  ⟨Fin 5, fB5, 1, [0], trivial⟩

/-- `iterMorph_append`: `fB5`, `n = 1` and the words `0`, `1`. -/
theorem iterMorph_append_nonvacuous :
    ∃ (α : Type) (f : α → List α) (n : ℕ) (u v : List α), True :=
  ⟨Fin 5, fB5, 1, [0], [1], trivial⟩

/-- `iterMorph_comm`: `fB5`, `n = 1` and the word `0`. -/
theorem iterMorph_comm_nonvacuous :
    ∃ (α : Type) (f : α → List α) (n : ℕ) (w : List α), True :=
  ⟨Fin 5, fB5, 1, [0], trivial⟩

/-- `iterMorph_ne_nil`: `fB5`, `n = 1` and the word `0`. -/
theorem iterMorph_ne_nil_nonvacuous :
    ∃ (α : Type) (f : α → List α) (_ : ∀ a, f a ≠ []) (n : ℕ) (w : List α)
      (_ : w ≠ []), True :=
  ⟨Fin 5, fB5, fB5_nonempty, 1, [0], List.cons_ne_nil _ _, trivial⟩

/-- `iterMorph_length_lt_succ`: `fB5`, prolongable at `0`. -/
theorem iterMorph_length_lt_succ_nonvacuous :
    ∃ (α : Type) (f : α → List α) (a₀ : α) (_ : ∀ a, f a ≠ [])
      (_ : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ), True :=
  ⟨Fin 5, fB5, 0, fB5_nonempty, fB5_prolongable, 1, trivial⟩

/-- `lt_iterMorph_length`: `fB5`, prolongable at `0`. -/
theorem lt_iterMorph_length_nonvacuous :
    ∃ (α : Type) (f : α → List α) (a₀ : α) (_ : ∀ a, f a ≠ [])
      (_ : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ), True :=
  ⟨Fin 5, fB5, 0, fB5_nonempty, fB5_prolongable, 1, trivial⟩

/-- `lt_applyMorph_prefix_length`: `tau` and the word `b5`. -/
theorem lt_applyMorph_prefix_length_nonvacuous :
    ∃ (α β : Type) (τ : α → List β) (_ : ∀ a, τ a ≠ []) (W : ℕ → α) (i : ℕ),
      True :=
  ⟨Fin 5, Bool, tau, tau_nonempty, b5, 0, trivial⟩

/-- `fB5_nonempty` has only the binder `a`. -/
theorem fB5_nonempty_nonvacuous : ∃ (a : Fin 5), True := ⟨0, trivial⟩

/-- `tau_nonempty` has only the binder `a`. -/
theorem tau_nonempty_nonvacuous : ∃ (a : Fin 5), True := ⟨0, trivial⟩

end NonVacuityWitnesses

section DefinitionTests

/-! ### Factors and prefixes -/

theorem isFactor_affirmative : IsFactor ([1, 2] : List ℕ) [0, 1, 2, 3] :=
  ⟨[0], [3], rfl⟩

theorem isFactor_negative : ¬ IsFactor ([0, 0, 0] : List ℕ) [0, 0] :=
  fun h => absurd (isFactor_length_le h) (by decide)

theorem prefixOf_affirmative : prefixOf (fun n : ℕ => n) 3 = [0, 1, 2] := by
  decide

theorem prefixOf_negative : prefixOf (fun n : ℕ => n) 3 ≠ [1, 2, 3] := by
  decide

theorem isFactorInf_affirmative : IsFactorInf ([1, 2] : List ℕ) (fun n => n) :=
  isFactorInf_of_prefix (n := 3) ⟨[0], [], by decide⟩

theorem isFactorInf_negative : ¬ IsFactorInf [true] (fun _ : ℕ => false) := by
  rintro ⟨i, hi⟩
  exact Bool.false_ne_true (hi 0 (by decide))

/-! ### Digraphs and homomorphisms -/

theorem tt_affirmative : (TT 3).adj 0 1 := by
  show (0 : Fin 3).val < (1 : Fin 3).val
  decide

theorem tt_negative : ¬ (TT 3).adj 1 0 := by
  show ¬ (1 : Fin 3).val < (0 : Fin 3).val
  decide

theorem c3_affirmative : C3.adj 2 0 := by
  show ((2 : Fin 3).val + 1) % 3 = (0 : Fin 3).val
  decide

theorem c3_negative : ¬ C3.adj 0 2 := by
  show ¬ ((0 : Fin 3).val + 1) % 3 = (2 : Fin 3).val
  decide

theorem tt5Minus_affirmative : (tt5Minus 0 1).adj 0 2 := by
  show (0 : Fin 5).val < (2 : Fin 5).val ∧ ¬ ((0 : Fin 5) = 0 ∧ (2 : Fin 5) = 1)
  decide

theorem tt5Minus_negative : ¬ (tt5Minus 0 1).adj 0 1 := by
  show ¬ ((0 : Fin 5).val < (1 : Fin 5).val ∧ ¬ ((0 : Fin 5) = 0 ∧ (1 : Fin 5) = 1))
  decide

theorem tt5MinusSharpLen_affirmative : tt5MinusSharpLen 0 4 = 74 := by decide

theorem tt5MinusSharpLen_negative : tt5MinusSharpLen 0 1 ≠ 74 := by decide

theorem digraphHom_affirmative : Nonempty (DigraphHom (TT 3) (TT 5)) :=
  ⟨ttHomOfLe (by decide)⟩

theorem digraphHom_negative : ¬ Nonempty (DigraphHom (TT 2) (TT 1)) := by
  rintro ⟨φ⟩
  have h := φ.map_adj (u := 0) (v := 1)
    (show (0 : Fin 2).val < (1 : Fin 2).val by decide)
  have h0 : φ.toFun 0 = φ.toFun 1 := Subsingleton.elim _ _
  rw [h0] at h
  exact (TT 1).loopless _ h

/-! ### Occurrences and avoidance -/

theorem occursDigraph_affirmative : OccursDigraph C3 (prefixOf U 7) :=
  C3_occurs_U_prefix7

theorem occursDigraph_negative : ¬ OccursDigraph (TT 3) w16Sharp := by
  intro hocc
  have ht := hasTT3_of_occurs hocc
  rw [hasTT3_w16Sharp] at ht
  cases ht

theorem avoidsDigraph_affirmative : AvoidsDigraph (TT 3) w16Sharp :=
  occursDigraph_negative

theorem avoidsDigraph_negative : ¬ AvoidsDigraph C3 (prefixOf U 7) :=
  fun h => h C3_occurs_U_prefix7

theorem occursDigraphInf_affirmative : OccursDigraphInf (TT 3) U :=
  occursDigraphInf_of_prefix TT3_occurs_U_prefix9

theorem occursDigraphInf_negative : ¬ OccursDigraphInf (TT 5) U :=
  U_avoids_tt5

theorem avoidsDigraphInf_affirmative : AvoidsDigraphInf (TT 5) U :=
  U_avoids_tt5

theorem avoidsDigraphInf_negative : ¬ AvoidsDigraphInf (TT 3) U :=
  fun h => h occursDigraphInf_affirmative

theorem avoidable2_affirmative : Avoidable2 (TT 5) := tt5_avoidable2

theorem avoidable2_negative : ¬ Avoidable2 (TT 3) := tt3_not_avoidable2

/-! ### Morphisms and fixed points -/

theorem applyMorph_affirmative : applyMorph fB5 [0, 1] = [0, 1, 2, 3] := by
  decide

theorem applyMorph_negative : applyMorph fB5 [0] ≠ [0] := by decide

theorem iterMorph_affirmative : iterMorph fB5 2 [0] = [0, 1, 2, 3] := by
  decide

theorem iterMorph_negative : iterMorph fB5 2 [0] ≠ [0, 1] := by decide

theorem fixedPoint_affirmative :
    fixedPoint fB5 0 fB5_nonempty fB5_prolongable 3 = 3 := by
  decide

theorem fixedPoint_negative :
    fixedPoint fB5 0 fB5_nonempty fB5_prolongable 3 ≠ 0 := by
  decide

theorem applyMorphInf_affirmative :
    applyMorphInf tau tau_nonempty b5 1 = true := by
  decide

theorem applyMorphInf_negative :
    applyMorphInf tau tau_nonempty b5 0 ≠ true := by
  decide

theorem fB5_affirmative : fB5 1 = [2, 3] := rfl

theorem fB5_negative : fB5 2 ≠ [2] := by decide

theorem b5_affirmative : b5 4 = 4 := by
  have h := congrArg (fun l => l[4]?) b5_prefix_17
  simpa [prefixOf] using h

theorem b5_negative : b5 4 ≠ 0 := by
  rw [b5_affirmative]
  decide

theorem tau_affirmative : tau 3 = [true] := rfl

theorem tau_negative : tau 4 ≠ [true] := by decide

theorem U_affirmative : U 1 = true := by
  have h := congrArg (fun l => l[1]?) U_prefix_7
  simpa [prefixOf] using h

theorem U_negative : U 0 ≠ true := by
  have h := congrArg (fun l => l[0]?) U_prefix_7
  simp [prefixOf] at h
  rw [h]
  decide

/-! ### Bigrams, codes and the occurrence measure -/

theorem b5Bigram_affirmative : b5Bigram 4 2 = true := rfl

theorem b5Bigram_negative : b5Bigram 2 4 ≠ true := by decide

theorem validB5_affirmative : ValidB5 ([0, 1] : List (Fin 5)) := by
  show b5Bigram 0 1 = true ∧ ValidB5 [1]
  exact ⟨rfl, trivial⟩

theorem validB5_negative : ¬ ValidB5 ([0, 0] : List (Fin 5)) := by
  intro h
  have h' : b5Bigram 0 0 = true ∧ ValidB5 [0] := h
  exact absurd h'.1 (by decide)

theorem isSuffixCode_affirmative : IsSuffixCode fB5 := fB5_isSuffixCode

theorem isSuffixCode_negative : ¬ IsSuffixCode tau :=
  fun h => h 3 0 (by decide) ⟨[false], rfl⟩

theorem occMeasure_affirmative : occMeasure (fun _ : Fin 2 => [true]) = 2 := by
  simp [occMeasure]

theorem occMeasure_negative : occMeasure (fun _ : Fin 2 => [true]) ≠ 3 := by
  simp [occMeasure]

end DefinitionTests

end XYXAvoid
