/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Prod.Lex.Basic
public import XYXAvoid.Morphisms

public import Mathlib.Tactic.FinCases

/-!
# Coding, Synchronization, and Well-Founded Morphism Descent Soundness

This module develops the algebraic and combinatorial foundations of the
Cassaigne / Ochem–Rosenfeld descent method and proves morphism properties used for `TT 5`.

1. **General Prefix/Suffix Code Injectivity**:
   - `applyMorph_injective_of_prefixCode` and `applyMorph_injective_of_suffixCode`.
2. **Concrete Morphism Coding & Expansion Properties**:
   - `fB5` (`0→01, 1→23, 2→4, 3→21, 4→0`) is a suffix code, hence `applyMorph fB5` is
     injective on ALL finite words, with `1 ≤ |fB5 a| ≤ 2` and `fB5^3` at least doubling
     word lengths (`2 * |w| ≤ |iterMorph fB5 3 w|`).
   - `fNar`, `alpha` are suffix codes (`applyMorph_fNar_injective`, `applyMorph_alpha_injective`),
     and `gamma` is a prefix code (`applyMorph_gamma_injective`).
   - `tau` (`0→01, 1→1001, 2→0110, 3→1, 4→0`) is injective on letters with `1 ≤ |tau a| ≤ 4`.
3. **Exact 9-Bigram Invariant of `b5` & Unique Decipherability of `τ` on `b5`-Factors**:
   - Every finite factor of `b5` satisfies the closed 9-bigram invariant `ValidB5`
     (`validB5_of_isFactorInf_b5`).
   - Every `b5`-factor `u` of length `≥ 3` strictly expands under `fB5`
     (`fB5_strictly_expanding_on_validB5`).
   - `applyMorph tau` is **uniquely decipherable (injective)** on all `ValidB5` words, hence
     on all finite factors of `b5` (`applyMorph_tau_injective_on_validB5`,
     `applyMorph_tau_injective_on_b5_factors`).
4. **Abstract Well-Founded Morphism Descent Soundness**:
   - `well_founded_descent_soundness`: any certificate closed under strictly measure-decreasing
     transitions rules out all solutions.
   - `xyx_descent_soundness`: specialization to `AvoidsDigraphInf G W`.
   - `freeze_or_desub_soundness`: exact two-move (freeze / desubstitution) lexicographic
     `(freeVars, totalLen)` soundness theorem modeling `tprove3`, `tprove4`, `ccheck`,
     `ccheck5`, and `fdesc`.
-/

@[expose] public section

namespace XYXAvoid

section CodingTheory

variable {α β : Type*}

/-- A map `f : α → List β` is a **prefix code** if for any distinct letters `a` and `b`,
`f a` is never a prefix of `f b`. -/
def IsPrefixCode (f : α → List β) : Prop :=
  ∀ a b : α, a ≠ b → ¬ (f a <+: f b)

/-- A map `f : α → List β` is a **suffix code** if for any distinct letters `a` and `b`,
`f a` is never a suffix of `f b`. -/
def IsSuffixCode (f : α → List β) : Prop :=
  ∀ a b : α, a ≠ b → ¬ (f a <:+ f b)

private theorem prefix_or_prefix_of_append_eq {u₁ v₁ u₂ v₂ : List β}
    (h : u₁ ++ v₁ = u₂ ++ v₂) : u₁ <+: u₂ ∨ u₂ <+: u₁ := by
  induction u₁ generalizing u₂ with
  | nil => exact Or.inl (List.nil_prefix)
  | cons x xs ih =>
    cases u₂ with
    | nil => exact Or.inr (List.nil_prefix)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨t, by simp [ht]⟩
      · exact Or.inr ⟨t, by simp [ht]⟩

/-- Every non-erasing prefix code induces an injective morphism on all finite words. -/
theorem applyMorph_injective_of_prefixCode {f : α → List β} (hf : IsPrefixCode f)
    (hne : ∀ a, f a ≠ []) : Function.Injective (applyMorph f) := by
  intro u v huv
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [applyMorph_nil, applyMorph_cons] at huv
      have hnil : f b = [] := (List.append_eq_nil_iff.mp huv.symm).1
      exact (hne b hnil).elim
  | cons a us ih =>
    cases v with
    | nil =>
      simp only [applyMorph_nil, applyMorph_cons] at huv
      have hnil : f a = [] := (List.append_eq_nil_iff.mp huv).1
      exact (hne a hnil).elim
    | cons b vs =>
      simp only [applyMorph_cons] at huv
      have hab : a = b := by
        by_contra hne_ab
        rcases prefix_or_prefix_of_append_eq huv with hp | hp
        · exact hf a b hne_ab hp
        · exact hf b a (Ne.symm hne_ab) hp
      subst hab
      have htail : applyMorph f us = applyMorph f vs := List.append_cancel_left huv
      rw [ih htail]

private theorem applyMorph_reverse (f : α → List β) (w : List α) :
    (applyMorph f w).reverse = applyMorph (fun a => (f a).reverse) w.reverse := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    simp only [applyMorph_cons, List.reverse_append, List.reverse_cons,
      applyMorph_append, applyMorph_nil, List.append_nil, ih]

/-- Every non-erasing suffix code induces an injective morphism on all finite words. -/
theorem applyMorph_injective_of_suffixCode {f : α → List β} (hf : IsSuffixCode f)
    (hne : ∀ a, f a ≠ []) : Function.Injective (applyMorph f) := by
  have hpref : IsPrefixCode (fun a => (f a).reverse) := by
    intro a b hab hp
    apply hf a b hab
    exact List.reverse_prefix.mp (by simpa using hp)
  have hne' : ∀ a, (f a).reverse ≠ [] := fun a h => hne a (List.reverse_eq_nil_iff.mp h)
  have hinj := applyMorph_injective_of_prefixCode hpref hne'
  intro u v huv
  have hrev : (applyMorph f u).reverse = (applyMorph f v).reverse := congrArg List.reverse huv
  rw [applyMorph_reverse, applyMorph_reverse] at hrev
  exact List.reverse_injective (hinj hrev)

end CodingTheory

section ConcreteCoding

theorem fB5_isSuffixCode : IsSuffixCode fB5 := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd rfl hab | decide

/-- `applyMorph fB5` is injective on all finite words over `Fin 5`. -/
theorem applyMorph_fB5_injective : Function.Injective (applyMorph fB5) :=
  applyMorph_injective_of_suffixCode fB5_isSuffixCode fB5_nonempty

theorem fB5_image_length_bounds : ∀ a : Fin 5, 1 ≤ (fB5 a).length ∧ (fB5 a).length ≤ 2 := by
  intro a; fin_cases a <;> decide

theorem fB5_iter3_expanding : ∀ a : Fin 5, 2 ≤ (iterMorph fB5 3 [a]).length := by
  intro a; fin_cases a <;> decide

/-- `fB5^3` at least doubles the length of every finite word. -/
theorem iterMorph_fB5_3_length_ge (w : List (Fin 5)) :
    2 * w.length ≤ (iterMorph fB5 3 w).length := by
  induction w with
  | nil => simp [iterMorph]
  | cons a t ih =>
    have hcons : a :: t = [a] ++ t := rfl
    rw [hcons, iterMorph_append, List.length_append, List.length_append, List.length_singleton]
    have ha := fB5_iter3_expanding a
    omega

theorem fNar_isSuffixCode : IsSuffixCode fNar := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd rfl hab | decide

/-- `applyMorph fNar` is injective on all finite words over `Fin 3`. -/
theorem applyMorph_fNar_injective : Function.Injective (applyMorph fNar) :=
  applyMorph_injective_of_suffixCode fNar_isSuffixCode fNar_nonempty

theorem alpha_isSuffixCode : IsSuffixCode alpha := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd rfl hab | decide

/-- `applyMorph alpha` is injective on all finite words over `Fin 3`. -/
theorem applyMorph_alpha_injective : Function.Injective (applyMorph alpha) :=
  applyMorph_injective_of_suffixCode alpha_isSuffixCode alpha_nonempty

theorem gamma_isPrefixCode : IsPrefixCode gamma := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd rfl hab | decide

/-- `applyMorph gamma` is injective on all finite words over `Fin 3`. -/
theorem applyMorph_gamma_injective : Function.Injective (applyMorph gamma) :=
  applyMorph_injective_of_prefixCode gamma_isPrefixCode gamma_nonempty

theorem tau_image_length_bounds : ∀ a : Fin 5, 1 ≤ (tau a).length ∧ (tau a).length ≤ 4 := by
  intro a; fin_cases a <;> decide

theorem tau_injective_letters : Function.Injective tau := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (simp [tau] at hab)

end ConcreteCoding

section B5BigramInvariant

/-- The exact 9 length-2 factors occurring in `b5`:
`(0,1), (0,4), (1,0), (1,2), (2,1), (2,3), (3,0), (3,4), (4,2)`. -/
def b5Bigram (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 1 => true
  | 0, 4 => true
  | 1, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | 2, 3 => true
  | 3, 0 => true
  | 3, 4 => true
  | 4, 2 => true
  | _, _ => false

/-- `ValidB5 w` means every adjacent pair of letters in `w` belongs to the 9-bigram set `b5Bigram`. -/
def ValidB5 : List (Fin 5) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b5Bigram a b = true ∧ ValidB5 (b :: t)

theorem validB5_tail {a : Fin 5} {t : List (Fin 5)} (h : ValidB5 (a :: t)) : ValidB5 t := by
  cases t with
  | nil => trivial
  | cons b s => exact h.2

theorem validB5_of_append_left {u v : List (Fin 5)} (h : ValidB5 (u ++ v)) : ValidB5 u := by
  induction u with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b s =>
      simp only [List.cons_append] at h
      exact ⟨h.1, ih h.2⟩

theorem validB5_of_append_right {u v : List (Fin 5)} (h : ValidB5 (u ++ v)) : ValidB5 v := by
  induction u with
  | nil => exact h
  | cons a t ih =>
    simp only [List.cons_append] at h
    exact ih (validB5_tail h)

/-- Every contiguous factor of a `ValidB5` word is `ValidB5`. -/
theorem validB5_of_isFactor {u w : List (Fin 5)} (hw : ValidB5 w) (hfac : IsFactor u w) :
    ValidB5 u := by
  rcases hfac with ⟨p, s, rfl⟩
  exact validB5_of_append_right (validB5_of_append_left hw)

private theorem validB5_fB5_single (a : Fin 5) : ValidB5 (fB5 a) := by
  fin_cases a <;> simp [fB5, ValidB5, b5Bigram]

private theorem validB5_append_boundary {u v : List (Fin 5)}
    (hu : ValidB5 u) (hv : ValidB5 v)
    (hbd : ∀ a b, u.getLast? = some a → v.head? = some b → b5Bigram a b = true) :
    ValidB5 (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => trivial
      | cons y ys => exact ⟨hbd x y rfl rfl, hv⟩
    | cons x₂ xs' =>
      simp only [List.cons_append]
      refine ⟨hu.1, ih hu.2 ?_⟩
      intro a b hlast hhead
      exact hbd a b (by simpa using hlast) hhead

private theorem fB5_boundary_bigram :
    ∀ a b x y : Fin 5, b5Bigram a b = true →
      (fB5 a).getLast? = some x → (fB5 b).head? = some y → b5Bigram x y = true := by
  decide

private theorem fB5_head_eq_applyMorph_head {a : Fin 5} {t : List (Fin 5)} :
    (applyMorph fB5 (a :: t)).head? = (fB5 a).head? := by
  simp only [applyMorph_cons]
  cases h : fB5 a with
  | nil => exact (fB5_nonempty a h).elim
  | cons x xs => rfl

/-- The 9-bigram invariant `ValidB5` is closed under the morphism `fB5`. -/
theorem validB5_applyMorph_fB5 {w : List (Fin 5)} (hw : ValidB5 w) :
    ValidB5 (applyMorph fB5 w) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => simpa [applyMorph_singleton] using validB5_fB5_single a
    | cons b s =>
      simp only [applyMorph_cons]
      apply validB5_append_boundary (validB5_fB5_single a) (ih hw.2)
      intro x y hx hy
      rw [fB5_head_eq_applyMorph_head] at hy
      exact fB5_boundary_bigram a b x y hw.1 hx hy

theorem validB5_iterMorph_fB5 (n : ℕ) : ValidB5 (iterMorph fB5 n [0]) := by
  induction n with
  | zero => trivial
  | succ n ih => exact validB5_applyMorph_fB5 ih

/-- Every finite factor of the infinite word `b5` satisfies the 9-bigram invariant `ValidB5`. -/
theorem validB5_of_isFactorInf_b5 {u : List (Fin 5)} (h : IsFactorInf u b5) : ValidB5 u := by
  rcases isFactorInf_iff_exists_prefix.mp h with ⟨n, hn⟩
  have hlt : n ≤ (iterMorph fB5 n [0]).length :=
    Nat.le_of_lt (lt_iterMorph_length fB5 0 fB5_nonempty fB5_prolongable n)
  have hpref : prefixOf b5 n <+: iterMorph fB5 n [0] := by
    unfold b5
    rw [fixedPoint_prefix_take fB5 0 fB5_nonempty fB5_prolongable n n hlt]
    exact List.take_prefix n (iterMorph fB5 n [0])
  exact validB5_of_isFactor (validB5_iterMorph_fB5 n) (isFactor_of_prefix hn hpref)

private theorem b5_triple_has_len2 :
    ∀ a b c : Fin 5, b5Bigram a b = true → b5Bigram b c = true →
      (fB5 a).length + (fB5 b).length + (fB5 c).length ≥ 4 := by
  decide

/-- **Strict Expansion of `fB5` on `b5`-Factors of Length `≥ 3`**:
Every `ValidB5` word (hence every factor of `b5`) of length `≥ 3` strictly grows under `fB5`. -/
theorem fB5_strictly_expanding_on_validB5 {u : List (Fin 5)} (hu : ValidB5 u)
    (hlen : 3 ≤ u.length) : u.length < (applyMorph fB5 u).length := by
  match u with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: c :: rest =>
    have h4 := b5_triple_has_len2 a b c hu.1 hu.2.1
    have hrest := applyMorph_length_ge fB5 fB5_nonempty rest
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    omega

/-! ### Unique Decipherability of `τ` on `b5`-Factors -/

/-- Uniquely recovers the leading letter `a : Fin 5` of any `ValidB5` word `a :: u`
by inspecting at most the first 5 bits of `applyMorph tau (a :: u)`. -/
def tauHeadTag : List Bool → Option (Fin 5)
  | [false] => some 4
  | false :: false :: _ => some 4
  | [false, true] => some 0
  | false :: true :: false :: _ => some 0
  | false :: true :: true :: false :: false :: _ => some 0
  | [false, true, true, false] => some 2
  | false :: true :: true :: false :: true :: _ => some 2
  | [true, false, false, true] => some 1
  | true :: false :: false :: true :: false :: _ => some 1
  | [true] => some 3
  | [true, false] => some 3
  | true :: false :: true :: _ => some 3
  | true :: false :: false :: true :: true :: _ => some 3
  | _ => none

private theorem tauHeadTag_of_len2 (a a₁ : Fin 5) (h : b5Bigram a a₁ = true) :
    tauHeadTag (tau a ++ tau a₁) = some a := by
  revert a a₁ h; decide

private theorem tauHeadTag_of_len3_prefix (a a₁ a₂ : Fin 5)
    (h1 : b5Bigram a a₁ = true) (h2 : b5Bigram a₁ a₂ = true) :
    ∀ s : List Bool, tauHeadTag (tau a ++ tau a₁ ++ tau a₂ ++ s) = some a := by
  intro s
  have h5 : ∀ (p : List Bool), p.length ≥ 5 → tauHeadTag (p ++ s) = tauHeadTag (p.take 5) := by
    intro p hp
    match p with
    | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at hp
  by_cases hlen : (tau a ++ tau a₁ ++ tau a₂).length ≥ 5
  · have htag : tauHeadTag ((tau a ++ tau a₁ ++ tau a₂).take 5) = some a := by
      revert a a₁ a₂ h1 h2 hlen; decide
    rw [h5 _ hlen, htag]
  · have hspec : a = 3 ∧ tau a ++ tau a₁ ++ tau a₂ = [true, false, true, false] := by
      revert a a₁ a₂ h1 h2 hlen; decide
    rcases hspec with ⟨rfl, hp⟩
    rw [hp]
    rfl

private theorem tauHeadTag_applyMorph (a : Fin 5) (u : List (Fin 5)) (hu : ValidB5 (a :: u)) :
    tauHeadTag (applyMorph tau (a :: u)) = some a := by
  cases u with
  | nil =>
    simp only [applyMorph_cons, applyMorph_nil, List.append_nil]
    fin_cases a <;> rfl
  | cons a₁ u₁ =>
    cases u₁ with
    | nil =>
      simp only [applyMorph_cons, applyMorph_nil, List.append_nil]
      exact tauHeadTag_of_len2 a a₁ hu.1
    | cons a₂ u₂ =>
      simp only [applyMorph_cons, ← List.append_assoc]
      exact tauHeadTag_of_len3_prefix a a₁ a₂ hu.1 hu.2.1 (applyMorph tau u₂)

private theorem tau_head_unique_of_validB5 {a b : Fin 5} {u v : List (Fin 5)}
    (hu : ValidB5 (a :: u)) (hv : ValidB5 (b :: v))
    (heq : applyMorph tau (a :: u) = applyMorph tau (b :: v)) : a = b := by
  have h1 := tauHeadTag_applyMorph a u hu
  have h2 := tauHeadTag_applyMorph b v hv
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- **Unique Decipherability of `τ` on `ValidB5` Words**:
Any two `ValidB5` words with equal `τ`-images are equal. -/
theorem applyMorph_tau_injective_on_validB5 {u v : List (Fin 5)}
    (hu : ValidB5 u) (hv : ValidB5 v) (heq : applyMorph tau u = applyMorph tau v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [applyMorph_nil, applyMorph_cons] at heq
      exact (tau_nonempty b (List.append_eq_nil_iff.mp heq.symm).1).elim
  | cons a us ih =>
    cases v with
    | nil =>
      simp only [applyMorph_nil, applyMorph_cons] at heq
      exact (tau_nonempty a (List.append_eq_nil_iff.mp heq).1).elim
    | cons b vs =>
      have hab : a = b := tau_head_unique_of_validB5 hu hv heq
      subst hab
      simp only [applyMorph_cons] at heq
      have htail : applyMorph tau us = applyMorph tau vs := List.append_cancel_left heq
      rw [ih (validB5_tail hu) (validB5_tail hv) htail]

/-- **Corollary**: `applyMorph tau` is uniquely decipherable on all finite factors of `b5`. -/
theorem applyMorph_tau_injective_on_b5_factors {u v : List (Fin 5)}
    (hu : IsFactorInf u b5) (hv : IsFactorInf v b5)
    (heq : applyMorph tau u = applyMorph tau v) : u = v :=
  applyMorph_tau_injective_on_validB5
    (validB5_of_isFactorInf_b5 hu) (validB5_of_isFactorInf_b5 hv) heq

end B5BigramInvariant

section DescentSoundness

/-- Total word-length measure of an assignment `h : V → List α`. -/
def occMeasure {V α : Type*} [Fintype V] (h : V → List α) : ℕ :=
  ∑ v : V, (h v).length

/-- **General Well-Founded Descent Soundness Theorem**:
If `Cert : Set State` is closed under a strictly measure-decreasing step relation on
satisfiable states, then NO state in `Cert` is satisfiable at any measure `μ : ℕ`. -/
theorem well_founded_descent_soundness {State : Type*} (Sat : State → ℕ → Prop)
    (Cert : Set State)
    (hclosed : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ → ∃ s' ∈ Cert, ∃ μ' < μ, Sat s' μ') :
    ∀ s ∈ Cert, ∀ μ : ℕ, ¬ Sat s μ := by
  intro s hs μ
  induction μ using Nat.strong_induction_on generalizing s with
  | h μ ih =>
    intro hsat
    rcases hclosed s hs μ hsat with ⟨s', hs', μ', hlt, hsat'⟩
    exact ih μ' hlt s' hs' hsat'

/-- **XYX-Formula Descent Soundness Theorem**:
If every occurrence `h` of `G` in `W` satisfies the initial state `s₀ ∈ Cert` at measure
`occMeasure h`, and `Cert` is closed under strictly measure-decreasing steps, then
`W` avoids the XYX-formula of `G`. -/
theorem xyx_descent_soundness {V α State : Type*} [Fintype V]
    (G : LooplessDigraph V) (W : ℕ → α)
    (Sat : State → ℕ → Prop) (Cert : Set State) (s₀ : State)
    (hstart : s₀ ∈ Cert)
    (hinit : ∀ h : V → List α, (∀ v, h v ≠ []) →
      (∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) →
      Sat s₀ (occMeasure h))
    (hclosed : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ → ∃ s' ∈ Cert, ∃ μ' < μ, Sat s' μ') :
    AvoidsDigraphInf G W := by
  rintro ⟨h, hne, hadj⟩
  exact well_founded_descent_soundness Sat Cert hclosed s₀ hstart (occMeasure h) (hinit h hne hadj)

/-- **Two-Move (Freeze or Desubstitute) Lexicographic Descent Soundness Theorem**:
Directly models the Cassaigne / `tprove3` / `tprove4` / `ccheck5` / `fdesc` certificate
checker architecture. Each state `s : State` carries a free-variable count `freeVars s : ℕ`.
If `s₀ ∈ Cert` covers every occurrence of `G` in `W`, and for every `s ∈ Cert` and satisfiable
`(s, μ)` either:
- (Freeze) there is `s' ∈ Cert` with `freeVars s' < freeVars s` and some `μ'` with `Sat s' μ'`, or
- (Desubstitute) there is `s' ∈ Cert` with `freeVars s' = freeVars s` and `μ' < μ` with `Sat s' μ'`,
then `AvoidsDigraphInf G W` holds by well-foundedness of `Prod.Lex (· < ·) (· < ·)` on `ℕ × ℕ`. -/
theorem freeze_or_desub_soundness {V α State : Type*} [Fintype V]
    (G : LooplessDigraph V) (W : ℕ → α)
    (freeVars : State → ℕ) (Sat : State → ℕ → Prop) (Cert : Set State) (s₀ : State)
    (hstart : s₀ ∈ Cert)
    (hinit : ∀ h : V → List α, (∀ v, h v ≠ []) →
      (∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) →
      Sat s₀ (occMeasure h))
    (hclosed : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ →
      (∃ s' ∈ Cert, freeVars s' < freeVars s ∧ ∃ μ' : ℕ, Sat s' μ') ∨
      (∃ s' ∈ Cert, freeVars s' = freeVars s ∧ ∃ μ' < μ, Sat s' μ')) :
    AvoidsDigraphInf G W := by
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  have hno : ∀ p : ℕ × ℕ, ∀ s ∈ Cert, freeVars s = p.1 → ¬ Sat s p.2 := by
    intro p
    induction p using hwf.induction with
    | h p ih =>
      intro s hs hfv hsat
      rcases hclosed s hs p.2 hsat with ⟨s', hs', hlt, μ', hsat'⟩ | ⟨s', hs', heq, μ', hlt, hsat'⟩
      · have hlex : Prod.Lex (· < ·) (· < ·) (freeVars s', μ') p :=
          Prod.Lex.left _ _ (hfv ▸ hlt)
        exact ih (freeVars s', μ') hlex s' hs' rfl hsat'
      · have hlex : Prod.Lex (· < ·) (· < ·) (freeVars s', μ') p := by
          have : freeVars s' = p.1 := heq.trans hfv
          rw [this]
          exact Prod.Lex.right _ hlt
        exact ih (freeVars s', μ') hlex s' hs' rfl hsat'
  rintro ⟨h, hne, hadj⟩
  exact hno (freeVars s₀, occMeasure h) s₀ hstart rfl (hinit h hne hadj)

end DescentSoundness

end XYXAvoid
