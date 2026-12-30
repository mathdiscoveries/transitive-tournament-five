/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.Basic

public import Mathlib.Tactic.FinCases

/-!
# Prolongable Fixed Points & Morphic Words (`b5`, `U = τ(b5)`, `nar`, `α(nar)`, `β(nar)`, `γ(nar)`)

This module builds a general framework for non-erasing morphisms and prolongable fixed
points, then instantiates all concrete infinite words of the formalization:

- **`b5` as used by Ochem and Rosenfeld** (`fB5 : 0→01, 1→23, 2→4, 3→21, 4→0`), with exact prefix
  lengths `1, 2, 4, 7, 11, 17, 27, 44, 72` and exact 17-letter prefix `01234210423010421`.
- **The witness `U = τ(b5)`** (`tau : 0→01, 1→1001, 2→0110, 3→1, 4→0`), matching
  the exact 100-letter prefix from `tau_b5.out`.
- **Narayana word `nar`** (`fNar : 0→01, 1→2, 2→0`), with exact Narayana-cows prefix
  lengths `1, 2, 3, 4, 6, 9, 13, 19, 28` and 13-letter prefix `0120010120120`.
- **Narayana binary images** `W_alpha = α(nar)` (`0→0, 1→11, 2→01`),
  `W_beta = β(nar)` (`0→01, 1→0, 2→0110`), and `W_gamma = γ(nar)` (`0→001, 1→1001, 2→101`).
- **Explicit occurrences in prefixes of `U`** (from `tt_hand.out`):
  - `C3` in `U[0..7]` (`0110010`, witness `A=0, B=01, C=10`),
  - `TT 3` in `U[0..9]` (`011001011`, witness `A=0, B=1, C=01`),
  - `TT 4` in `U[0..13]` (`0110010110100`, witness `A=0, B=1, C=01, D=10`).
-/

@[expose] public section

namespace XYXAvoid

section MorphismFramework

variable {α β : Type*}

/-- Apply a letter-to-word morphism `f : α → List β` to a finite word `w : List α`. -/
def applyMorph (f : α → List β) (w : List α) : List β :=
  w.flatMap f

@[simp]
theorem applyMorph_nil (f : α → List β) : applyMorph f [] = [] := rfl

@[simp]
theorem applyMorph_cons (f : α → List β) (a : α) (w : List α) :
    applyMorph f (a :: w) = f a ++ applyMorph f w := rfl

@[simp]
theorem applyMorph_singleton (f : α → List β) (a : α) :
    applyMorph f [a] = f a := by
  simp [applyMorph]

theorem applyMorph_append (f : α → List β) (u v : List α) :
    applyMorph f (u ++ v) = applyMorph f u ++ applyMorph f v := by
  simp [applyMorph, List.flatMap_append]

theorem applyMorph_ne_nil (f : α → List β) (hne : ∀ a, f a ≠ []) {w : List α} (hw : w ≠ []) :
    applyMorph f w ≠ [] :=
  List.rec (motive := fun w => w ≠ [] → applyMorph f w ≠ [])
    (fun h => False.elim (h rfl))
    (fun a _ _ _ h => hne a (List.append_eq_nil_iff.mp h).1)
    w hw

theorem applyMorph_length_ge (f : α → List β) (hne : ∀ a, f a ≠ []) (w : List α) :
    w.length ≤ (applyMorph f w).length :=
  List.rec (motive := fun w => w.length ≤ (applyMorph f w).length)
    (Nat.le_refl 0)
    (fun a t ih =>
      Nat.le_trans
        (Nat.add_le_add ih (List.length_pos_of_ne_nil (hne a)))
        (Nat.le_of_eq ((Nat.add_comm _ _).trans (List.length_append (as := f a) (bs := applyMorph f t)).symm)))
    w

theorem applyMorph_prefix_of_prefix (f : α → List β) {u v : List α} (hp : u <+: v) :
    applyMorph f u <+: applyMorph f v := by
  rcases hp with ⟨t, rfl⟩
  exact ⟨applyMorph f t, (applyMorph_append f u t).symm⟩

theorem applyMorph_isFactor (f : α → List β) {u w : List α} (h : IsFactor u w) :
    IsFactor (applyMorph f u) (applyMorph f w) := by
  rcases h with ⟨p, s, rfl⟩
  exact ⟨applyMorph f p, applyMorph f s, by simp [applyMorph_append]⟩

/-- `iterMorph f n w` applies the endomorphism `f : α → List α` `n` times to `w`. -/
def iterMorph (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

@[simp]
theorem iterMorph_zero (f : α → List α) (w : List α) : iterMorph f 0 w = w := rfl

@[simp]
theorem iterMorph_succ (f : α → List α) (n : ℕ) (w : List α) :
    iterMorph f (n + 1) w = applyMorph f (iterMorph f n w) := rfl

theorem iterMorph_append (f : α → List α) (n : ℕ) (u v : List α) :
    iterMorph f n (u ++ v) = iterMorph f n u ++ iterMorph f n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterMorph_succ, ih, applyMorph_append]

theorem iterMorph_comm (f : α → List α) (n : ℕ) (w : List α) :
    iterMorph f (n + 1) w = iterMorph f n (applyMorph f w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterMorph_succ, ih, ← iterMorph_succ]

theorem iterMorph_ne_nil (f : α → List α) (hne : ∀ a, f a ≠ []) (n : ℕ)
    {w : List α} (hw : w ≠ []) : iterMorph f n w ≠ [] := by
  induction n with
  | zero => exact hw
  | succ n ih => exact applyMorph_ne_nil f hne ih

/-- If `f a₀ = a₀ :: t` with `t ≠ []`, each iterate of `[a₀]` is a prefix of the next.
For non-erasing `f`, `iterMorph_length_lt_succ` makes this strict. -/
theorem iterMorph_prefix_step (f : α → List α) (a₀ : α)
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ) :
    iterMorph f n [a₀] <+: iterMorph f (n + 1) [a₀] := by
  rcases hprol with ⟨t, ht, _⟩
  refine ⟨iterMorph f n t, ?_⟩
  rw [iterMorph_comm, applyMorph_singleton, ht]
  change iterMorph f n [a₀] ++ iterMorph f n t = iterMorph f n ([a₀] ++ t)
  rw [iterMorph_append]

theorem iterMorph_prefix_le (f : α → List α) (a₀ : α)
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) {m n : ℕ} (hmn : m ≤ n) :
    iterMorph f m [a₀] <+: iterMorph f n [a₀] := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (iterMorph_prefix_step f a₀ hprol k)

theorem iterMorph_length_lt_succ (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ) :
    (iterMorph f n [a₀]).length < (iterMorph f (n + 1) [a₀]).length :=
  Exists.elim hprol fun t hp =>
    have hstep : iterMorph f (n + 1) [a₀] = iterMorph f n [a₀] ++ iterMorph f n t :=
      (iterMorph_comm f n [a₀]).trans
        ((congrArg (iterMorph f n) ((applyMorph_singleton f a₀).trans hp.1)).trans
          (iterMorph_append f n [a₀] t))
    hstep.symm ▸ (List.length_append (as := iterMorph f n [a₀]) (bs := iterMorph f n t)).symm ▸
      Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (iterMorph_ne_nil f hne n hp.2))

theorem lt_iterMorph_length (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ) :
    n < (iterMorph f n [a₀]).length :=
  Nat.rec (motive := fun n => n < (iterMorph f n [a₀]).length)
    Nat.zero_lt_one
    (fun k ih => Nat.lt_of_le_of_lt ih (iterMorph_length_lt_succ f a₀ hne hprol k))
    n

theorem getElem_eq_of_prefix {u v : List α} (hp : u <+: v) {i : ℕ}
    (hu : i < u.length) (hv : i < v.length) : u[i] = v[i] := by
  rcases hp with ⟨t, rfl⟩
  rw [List.getElem_append_left hu]

/-- Canonical infinite fixed point `f^ω(a₀) : ℕ → α` of a prolongable non-erasing morphism `f`. -/
def fixedPoint (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (i : ℕ) : α :=
  (iterMorph f i [a₀])[i]'(lt_iterMorph_length f a₀ hne hprol i)

theorem fixedPoint_eq_iterMorph_getElem (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n i : ℕ)
    (hi : i < (iterMorph f n [a₀]).length) :
    fixedPoint f a₀ hne hprol i = (iterMorph f n [a₀])[i] := by
  unfold fixedPoint
  by_cases h : i ≤ n
  · exact getElem_eq_of_prefix (iterMorph_prefix_le f a₀ hprol h)
      (lt_iterMorph_length f a₀ hne hprol i) hi
  · exact (getElem_eq_of_prefix (iterMorph_prefix_le f a₀ hprol (Nat.le_of_not_le h))
      hi (lt_iterMorph_length f a₀ hne hprol i)).symm

theorem fixedPoint_prefix_eq (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n : ℕ) :
    prefixOf (fixedPoint f a₀ hne hprol) (iterMorph f n [a₀]).length = iterMorph f n [a₀] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [prefixOf_getElem]
    exact fixedPoint_eq_iterMorph_getElem f a₀ hne hprol n i hi2

theorem fixedPoint_prefix_take (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (n k : ℕ)
    (hk : k ≤ (iterMorph f n [a₀]).length) :
    prefixOf (fixedPoint f a₀ hne hprol) k = (iterMorph f n [a₀]).take k := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [prefixOf_getElem, List.getElem_take]
    exact fixedPoint_eq_iterMorph_getElem f a₀ hne hprol n i (by simp at hi1; omega)

theorem fixedPoint_isFactorInf_of_iter (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) {u : List α} {n : ℕ}
    (h : IsFactor u (iterMorph f n [a₀])) :
    IsFactorInf u (fixedPoint f a₀ hne hprol) := by
  apply isFactorInf_of_prefix (n := (iterMorph f n [a₀]).length)
  rwa [fixedPoint_prefix_eq]

/-! ### Applying a non-erasing morphism to an infinite word -/

theorem lt_applyMorph_prefix_length (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α) (i : ℕ) :
    i < (applyMorph τ (prefixOf W (i + 1))).length :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
    (Nat.le_trans (Nat.le_of_eq (prefixOf_length W (i + 1)).symm)
      (applyMorph_length_ge τ hτ (prefixOf W (i + 1))))

/-- Apply a non-erasing morphism `τ : α → List β` to an infinite word `W : ℕ → α`. -/
def applyMorphInf (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α) (i : ℕ) : β :=
  (applyMorph τ (prefixOf W (i + 1)))[i]'(lt_applyMorph_prefix_length τ hτ W i)

theorem applyMorphInf_eq_getElem (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α)
    (n i : ℕ) (hi : i < (applyMorph τ (prefixOf W n)).length) :
    applyMorphInf τ hτ W i = (applyMorph τ (prefixOf W n))[i] := by
  unfold applyMorphInf
  by_cases h : i + 1 ≤ n
  · exact getElem_eq_of_prefix
      (applyMorph_prefix_of_prefix τ (prefixOf_prefix_of_le W h))
      (lt_applyMorph_prefix_length τ hτ W i) hi
  · exact (getElem_eq_of_prefix
      (applyMorph_prefix_of_prefix τ (prefixOf_prefix_of_le W (Nat.le_of_not_le h)))
      hi (lt_applyMorph_prefix_length τ hτ W i)).symm

theorem applyMorphInf_prefix_eq (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α) (n : ℕ) :
    prefixOf (applyMorphInf τ hτ W) (applyMorph τ (prefixOf W n)).length =
      applyMorph τ (prefixOf W n) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [prefixOf_getElem]
    exact applyMorphInf_eq_getElem τ hτ W n i hi2

theorem applyMorphInf_prefix_take (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α)
    (n k : ℕ) (hk : k ≤ (applyMorph τ (prefixOf W n)).length) :
    prefixOf (applyMorphInf τ hτ W) k = (applyMorph τ (prefixOf W n)).take k := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [prefixOf_getElem, List.getElem_take]
    exact applyMorphInf_eq_getElem τ hτ W n i (by simp at hi1; omega)

theorem applyMorphInf_isFactorInf_of_prefix (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α)
    {u : List β} {n : ℕ} (h : IsFactor u (applyMorph τ (prefixOf W n))) :
    IsFactorInf u (applyMorphInf τ hτ W) := by
  apply isFactorInf_of_prefix (n := (applyMorph τ (prefixOf W n)).length)
  rwa [applyMorphInf_prefix_eq]

theorem applyMorph_isFactorInf (τ : α → List β) (hτ : ∀ a, τ a ≠ []) {u : List α} {W : ℕ → α}
    (h : IsFactorInf u W) : IsFactorInf (applyMorph τ u) (applyMorphInf τ hτ W) := by
  rcases isFactorInf_iff_exists_prefix.mp h with ⟨n, hn⟩
  exact applyMorphInf_isFactorInf_of_prefix τ hτ W (applyMorph_isFactor τ hn)

end MorphismFramework

/-! ### The word `b5` used by Ochem and Rosenfeld and the witness `U = τ(b5)` -/

/-- The previously studied endomorphism used by Ochem and Rosenfeld, `f : Fin 5 → List (Fin 5)`:
`0 ↦ 01`, `1 ↦ 23`, `2 ↦ 4`, `3 ↦ 21`, `4 ↦ 0`. -/
def fB5 : Fin 5 → List (Fin 5)
  | 0 => [0, 1]
  | 1 => [2, 3]
  | 2 => [4]
  | 3 => [2, 1]
  | 4 => [0]

theorem fB5_nonempty : ∀ a : Fin 5, fB5 a ≠ [] := by
  intro a; fin_cases a <;> decide

theorem fB5_prolongable : ∃ t : List (Fin 5), fB5 0 = 0 :: t ∧ t ≠ [] :=
  ⟨[1], rfl, by decide⟩

/-- The previously studied infinite 5-letter word `b5 = fB5^ω(0) = 01234210423010421...`, used by Ochem and Rosenfeld. -/
def b5 : ℕ → Fin 5 :=
  fixedPoint fB5 0 fB5_nonempty fB5_prolongable

/-- Exact iterate lengths of `b5` for `k = 0, ..., 8`: `1, 2, 4, 7, 11, 17, 27, 44, 72`. -/
theorem b5_iter_lengths :
    (List.range 9).map (fun n => (iterMorph fB5 n [0]).length) =
      [1, 2, 4, 7, 11, 17, 27, 44, 72] := by
  decide

/-- Exact 17-letter prefix of `b5` (`iterMorph fB5 5 [0] = 01234210423010421`). -/
theorem b5_prefix_17 :
    prefixOf b5 17 = [0, 1, 2, 3, 4, 2, 1, 0, 4, 2, 3, 0, 1, 0, 4, 2, 1] := by
  have h := fixedPoint_prefix_eq fB5 0 fB5_nonempty fB5_prolongable 5
  have hlen : (iterMorph fB5 5 [0]).length = 17 := by decide
  rw [hlen] at h
  exact h.trans (by decide)

/-- The binary morphism `τ : Fin 5 → List Bool`:
`0 ↦ 01`, `1 ↦ 1001`, `2 ↦ 0110`, `3 ↦ 1`, `4 ↦ 0`. -/
def tau : Fin 5 → List Bool
  | 0 => [false, true]
  | 1 => [true, false, false, true]
  | 2 => [false, true, true, false]
  | 3 => [true]
  | 4 => [false]

theorem tau_nonempty : ∀ a : Fin 5, tau a ≠ [] := by
  intro a; fin_cases a <;> decide

/-- The infinite binary word `U = τ(b5)`. -/
def U : ℕ → Bool :=
  applyMorphInf tau tau_nonempty b5

/-- Helper: convert a list of `0`/`1` natural numbers to `List Bool`. -/
def bitsOfNat (xs : List ℕ) : List Bool :=
  xs.map (· != 0)

/-- Exact 100-letter prefix of `U = τ(b5)` from `tau_b5.out`:
`0110010110100110100101001101011001010011010010110010110101100101001101011001011010011010010110010110`. -/
theorem U_prefix_100 :
    prefixOf U 100 = bitsOfNat
      [ 0,1,1,0,0,1,0,1,1,0,
        1,0,0,1,1,0,1,0,0,1,
        0,1,0,0,1,1,0,1,0,1,
        1,0,0,1,0,1,0,0,1,1,
        0,1,0,0,1,0,1,1,0,0,
        1,0,1,1,0,1,0,1,1,0,
        0,1,0,1,0,0,1,1,0,1,
        0,1,1,0,0,1,0,1,1,0,
        1,0,0,1,1,0,1,0,0,1,
        0,1,1,0,0,1,0,1,1,0 ] := by
  have hb5 : prefixOf b5 44 = iterMorph fB5 7 [0] := by
    have h := fixedPoint_prefix_eq fB5 0 fB5_nonempty fB5_prolongable 7
    have hlen : (iterMorph fB5 7 [0]).length = 44 := rfl
    rwa [hlen] at h
  have hle : 100 ≤ (applyMorph tau (prefixOf b5 44)).length := by
    rw [hb5]; decide
  have hU := applyMorphInf_prefix_take tau tau_nonempty b5 44 100 hle
  rw [hb5] at hU
  exact hU.trans rfl

/-! ### Narayana Word `nar` and the Morphisms `α`, `β`, `γ` -/

/-- The Narayana endomorphism `fNar : Fin 3 → List (Fin 3)`:
`0 ↦ 01`, `1 ↦ 2`, `2 ↦ 0`. -/
def fNar : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [2]
  | 2 => [0]

theorem fNar_nonempty : ∀ a : Fin 3, fNar a ≠ [] := by
  intro a; fin_cases a <;> decide

theorem fNar_prolongable : ∃ t : List (Fin 3), fNar 0 = 0 :: t ∧ t ≠ [] :=
  ⟨[1], rfl, by decide⟩

/-- The infinite Narayana word `nar = fNar^ω(0) = 0120010120120...` (OEIS A105083). -/
def nar : ℕ → Fin 3 :=
  fixedPoint fNar 0 fNar_nonempty fNar_prolongable

/-- Exact Narayana's cows prefix lengths for `k = 0, ..., 8`: `1, 2, 3, 4, 6, 9, 13, 19, 28`. -/
theorem nar_iter_lengths :
    (List.range 9).map (fun n => (iterMorph fNar n [0]).length) =
      [1, 2, 3, 4, 6, 9, 13, 19, 28] := by
  decide

/-- Exact 13-letter prefix of `nar` (`0120010120120`). -/
theorem nar_prefix_13 :
    prefixOf nar 13 = [0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0] := by
  have h := fixedPoint_prefix_eq fNar 0 fNar_nonempty fNar_prolongable 6
  have hlen : (iterMorph fNar 6 [0]).length = 13 := by decide
  rw [hlen] at h
  exact h.trans (by decide)

/-- The morphism `α : Fin 3 → List Bool` (`0 ↦ 0, 1 ↦ 11, 2 ↦ 01`). -/
def alpha : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true, true]
  | 2 => [false, true]

theorem alpha_nonempty : ∀ a : Fin 3, alpha a ≠ [] := by
  intro a; fin_cases a <;> decide

/-- The morphism `β : Fin 3 → List Bool` (`0 ↦ 01, 1 ↦ 0, 2 ↦ 0110`). -/
def beta : Fin 3 → List Bool
  | 0 => [false, true]
  | 1 => [false]
  | 2 => [false, true, true, false]

theorem beta_nonempty : ∀ a : Fin 3, beta a ≠ [] := by
  intro a; fin_cases a <;> decide

/-- The morphism `γ : Fin 3 → List Bool` (`0 ↦ 001, 1 ↦ 1001, 2 ↦ 101`). -/
def gamma : Fin 3 → List Bool
  | 0 => [false, false, true]
  | 1 => [true, false, false, true]
  | 2 => [true, false, true]

theorem gamma_nonempty : ∀ a : Fin 3, gamma a ≠ [] := by
  intro a; fin_cases a <;> decide

/-- The binary image `W_alpha = α(nar)`. -/
def W_alpha : ℕ → Bool :=
  applyMorphInf alpha alpha_nonempty nar

/-- The binary image `W_beta = β(nar)`. -/
def W_beta : ℕ → Bool :=
  applyMorphInf beta beta_nonempty nar

/-- The binary image `W_gamma = γ(nar)`. -/
def W_gamma : ℕ → Bool :=
  applyMorphInf gamma gamma_nonempty nar

/-- Exact 19-letter prefix of `W_alpha = α(nar)` (`0110100110110101101`). -/
theorem W_alpha_prefix_19 :
    prefixOf W_alpha 19 = bitsOfNat [0,1,1,0,1,0,0,1,1,0,1,1,0,1,0,1,1,0,1] := by
  have hle : 19 ≤ (applyMorph alpha (prefixOf nar 13)).length := by
    rw [nar_prefix_13]; decide
  have hW := applyMorphInf_prefix_take alpha alpha_nonempty nar 13 19 hle
  rw [nar_prefix_13] at hW
  exact hW.trans (by decide)

/-- Exact 19-letter prefix of `W_beta = β(nar)` (`0100110010100100110`). -/
theorem W_beta_prefix_19 :
    prefixOf W_beta 19 = bitsOfNat [0,1,0,0,1,1,0,0,1,0,1,0,0,1,0,0,1,1,0] := by
  have hle : 19 ≤ (applyMorph beta (prefixOf nar 13)).length := by
    rw [nar_prefix_13]; decide
  have hW := applyMorphInf_prefix_take beta beta_nonempty nar 13 19 hle
  rw [nar_prefix_13] at hW
  exact hW.trans (by decide)

/-! ### Explicit Occurrences in Prefixes of `U = τ(b5)` (from `tt_hand.out`) -/

theorem U_prefix_7 :
    prefixOf U 7 = [false, true, true, false, false, true, false] := by
  have hb5 : prefixOf b5 17 = [0, 1, 2, 3, 4, 2, 1, 0, 4, 2, 3, 0, 1, 0, 4, 2, 1] := b5_prefix_17
  have hle : 7 ≤ (applyMorph tau (prefixOf b5 17)).length := by rw [hb5]; decide
  have hU := applyMorphInf_prefix_take tau tau_nonempty b5 17 7 hle
  rw [hb5] at hU; exact hU.trans (by decide)

theorem U_prefix_9 :
    prefixOf U 9 = [false, true, true, false, false, true, false, true, true] := by
  have hb5 : prefixOf b5 17 = [0, 1, 2, 3, 4, 2, 1, 0, 4, 2, 3, 0, 1, 0, 4, 2, 1] := b5_prefix_17
  have hle : 9 ≤ (applyMorph tau (prefixOf b5 17)).length := by rw [hb5]; decide
  have hU := applyMorphInf_prefix_take tau tau_nonempty b5 17 9 hle
  rw [hb5] at hU; exact hU.trans (by decide)

theorem U_prefix_13 :
    prefixOf U 13 =
      [false, true, true, false, false, true, false, true, true, false, true, false, false] := by
  have hb5 : prefixOf b5 17 = [0, 1, 2, 3, 4, 2, 1, 0, 4, 2, 3, 0, 1, 0, 4, 2, 1] := b5_prefix_17
  have hle : 13 ≤ (applyMorph tau (prefixOf b5 17)).length := by rw [hb5]; decide
  have hU := applyMorphInf_prefix_take tau tau_nonempty b5 17 13 hle
  rw [hb5] at hU; exact hU.trans (by decide)

/-- `C3` occurs in `U[0..7]` (`0110010`) with witness `A = 0, B = 01, C = 10`. -/
theorem C3_occurs_U_prefix7 : OccursDigraph C3 (prefixOf U 7) := by
  rw [U_prefix_7]
  let h : Fin 3 → List Bool
    | 0 => [false]
    | 1 => [false, true]
    | 2 => [true, false]
  refine ⟨h, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals simp only [C3] at huv
    all_goals try exact absurd huv (by decide)
    · exact isFactor_of_extract 3 (by decide)  -- ABA = 0010 at index 3
    · exact isFactor_of_extract 0 (by decide)  -- BCB = 011001 at index 0
    · exact isFactor_of_extract 2 (by decide)  -- CAC = 10010 at index 2

theorem C3_occurs_U : OccursDigraphInf C3 U :=
  occursDigraphInf_of_prefix C3_occurs_U_prefix7

/-- `TT 3` occurs in `U[0..9]` (`011001011`) with witness `A = 0, B = 1, C = 01`. -/
theorem TT3_occurs_U_prefix9 : OccursDigraph (TT 3) (prefixOf U 9) := by
  rw [U_prefix_9]
  let h : Fin 3 → List Bool
    | 0 => [false]
    | 1 => [true]
    | 2 => [false, true]
  refine ⟨h, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals simp only [TT] at huv
    all_goals try exact absurd huv (by decide)
    · exact isFactor_of_extract 4 (by decide)  -- ABA = 010 at index 4
    · exact isFactor_of_extract 3 (by decide)  -- ACA = 0010 at index 3
    · exact isFactor_of_extract 5 (by decide)  -- BCB = 1011 at index 5

theorem TT3_occurs_U : OccursDigraphInf (TT 3) U :=
  occursDigraphInf_of_prefix TT3_occurs_U_prefix9

/-- `TT 4` occurs in `U[0..13]` (`0110010110100`) with witness `A = 0, B = 1, C = 01, D = 10`. -/
theorem TT4_occurs_U_prefix13 : OccursDigraph (TT 4) (prefixOf U 13) := by
  rw [U_prefix_13]
  let h : Fin 4 → List Bool
    | 0 => [false]
    | 1 => [true]
    | 2 => [false, true]
    | 3 => [true, false]
  refine ⟨h, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals simp only [TT] at huv
    all_goals try exact absurd huv (by decide)
    · exact isFactor_of_extract 4 (by decide)  -- ABA = 010 at index 4
    · exact isFactor_of_extract 3 (by decide)  -- ACA = 0010 at index 3
    · exact isFactor_of_extract 9 (by decide)  -- ADA = 0100 at index 9
    · exact isFactor_of_extract 5 (by decide)  -- BCB = 1011 at index 5
    · exact isFactor_of_extract 7 (by decide)  -- BDB = 1101 at index 7
    · exact isFactor_of_extract 0 (by decide)  -- CDC = 011001 at index 0

theorem TT4_occurs_U : OccursDigraphInf (TT 4) U :=
  occursDigraphInf_of_prefix TT4_occurs_U_prefix13

end XYXAvoid
