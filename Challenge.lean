/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace XYXAvoid

section Words
variable {α β : Type*}
def IsFactor (u w : List α) : Prop :=
  ∃ p s : List α, w = p ++ u ++ s
def prefixOf (W : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => W i.val

@[simp]
theorem prefixOf_length (W : ℕ → α) (n : ℕ) : (prefixOf W n).length = n := by
  simp [prefixOf]
def IsFactorInf (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

end Words

section Digraphs
structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v
structure DigraphHom {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toFun : V₁ → V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toFun u) (toFun v)
def OccursDigraph {V α : Type*} (G : LooplessDigraph V) (w : List α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactor (h u ++ h v ++ h u) w

def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

def AvoidsDigraph {V α : Type*} (G : LooplessDigraph V) (w : List α) : Prop :=
  ¬ OccursDigraph G w

def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

def Avoidable2 {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf G W

def TT (k : ℕ) : LooplessDigraph (Fin k) where
  adj i j := i.val < j.val
  loopless v := Nat.lt_irrefl v.val

def C3 : LooplessDigraph (Fin 3) where
  adj i j := (i.val + 1) % 3 = j.val
  loopless
    | ⟨0, _⟩ => fun h => Nat.succ_ne_zero 0 ((Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ 1))).symm.trans h)
    | ⟨1, _⟩ => fun h => Nat.succ_ne_zero 0 (Nat.succ.inj ((Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))).symm.trans h))
    | ⟨2, _⟩ => fun h => (Nat.succ_ne_zero 1).symm ((Nat.mod_self 3).symm.trans h)

def tt5Minus (a b : Fin 5) : LooplessDigraph (Fin 5) where
  adj i j := i.val < j.val ∧ ¬ (i = a ∧ j = b)
  loopless v h := Nat.lt_irrefl v.val h.1

def tt5MinusSharpLen (a b : Fin 5) : Nat :=
  match a.val, b.val with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 => 46
  | 2, 4 => 48
  | 1, 3 => 49
  | 0, 2 | 0, 3 | 1, 4 => 50
  | 0, 4 => 74
  | _, _ => 0

end Digraphs

section Morphisms
variable {α β : Type*}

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

def fixedPoint (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (i : ℕ) : α :=
  (iterMorph f i [a₀])[i]'(lt_iterMorph_length f a₀ hne hprol i)

theorem lt_applyMorph_prefix_length (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α) (i : ℕ) :
    i < (applyMorph τ (prefixOf W (i + 1))).length :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
    (Nat.le_trans (Nat.le_of_eq (prefixOf_length W (i + 1)).symm)
      (applyMorph_length_ge τ hτ (prefixOf W (i + 1))))

def applyMorphInf (τ : α → List β) (hτ : ∀ a, τ a ≠ []) (W : ℕ → α) (i : ℕ) : β :=
  (applyMorph τ (prefixOf W (i + 1)))[i]'(lt_applyMorph_prefix_length τ hτ W i)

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

def b5 : ℕ → Fin 5 :=
  fixedPoint fB5 0 fB5_nonempty fB5_prolongable

def tau : Fin 5 → List Bool
  | 0 => [false, true]
  | 1 => [true, false, false, true]
  | 2 => [false, true, true, false]
  | 3 => [true]
  | 4 => [false]

theorem tau_nonempty : ∀ a : Fin 5, tau a ≠ [] := by
  intro a; fin_cases a <;> decide

def U : ℕ → Bool :=
  applyMorphInf tau tau_nonempty b5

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

def ValidB5 : List (Fin 5) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b5Bigram a b = true ∧ ValidB5 (b :: t)

def IsSuffixCode (f : α → List β) : Prop :=
  ∀ a b : α, a ≠ b → ¬ (f a <:+ f b)

end Morphisms

def occMeasure {V α : Type*} [Fintype V] (h : V → List α) : ℕ :=
  ∑ v : V, (h v).length

-- Headline and core compared theorems
theorem thm_tt5_avoid_unconditional : AvoidsDigraphInf (TT 5) U ∧ Avoidable2 (TT 5) := by sorry
theorem U_avoids_tt5 : AvoidsDigraphInf (TT 5) U := by sorry
theorem tt5_avoidable2 : Avoidable2 (TT 5) := by sorry
theorem thm_threshold_unconditional : ∀ k : ℕ, 3 ≤ k → (Avoidable2 (TT k) ↔ 5 ≤ k) := by sorry
theorem tt3_unavoidable_17 (w : List Bool) (hw : w.length = 17) : OccursDigraph (TT 3) w := by sorry
theorem tt3_not_avoidable2 : ¬ Avoidable2 (TT 3) := by sorry
theorem tt3_sharp_16 : ∃ w : List Bool, w.length = 16 ∧ AvoidsDigraph (TT 3) w := by sorry
theorem c3_unavoidable_17 (w : List Bool) (hw : w.length = 17) : OccursDigraph C3 w := by sorry
theorem c3_sharp_16 : ∃ w : List Bool, w.length = 16 ∧ AvoidsDigraph C3 w := by sorry
theorem tt4_unavoidable_47 : ∀ w : List Bool, w.length = 47 → OccursDigraph (TT 4) w := by sorry
theorem tt4_not_avoidable2 : ¬ Avoidable2 (TT 4) := by sorry
theorem tt4_sharp_46 : ∃ w : List Bool, w.length = 46 ∧ AvoidsDigraph (TT 4) w := by sorry
theorem tt5Minus_all_unavoidable_sharp (a b : Fin 5) (hab : a.val < b.val) :
    (∀ w : List Bool, w.length = tt5MinusSharpLen a b + 1 → OccursDigraph (tt5Minus a b) w) ∧
    (∃ w : List Bool, w.length = tt5MinusSharpLen a b ∧ AvoidsDigraph (tt5Minus a b) w) ∧
    ¬ Avoidable2 (tt5Minus a b) ∧
    46 ≤ tt5MinusSharpLen a b ∧ tt5MinusSharpLen a b ≤ 74 := by sorry
theorem prop_tt4_min_unconditional :
    (∀ w : List Bool, w.length = 47 → OccursDigraph (TT 4) w) ∧
    (∃ w : List Bool, w.length = 46 ∧ AvoidsDigraph (TT 4) w) ∧
    ¬ Avoidable2 (TT 4) ∧
    ∀ a b : Fin 5, a.val < b.val →
      (∀ w : List Bool, w.length = tt5MinusSharpLen a b + 1 → OccursDigraph (tt5Minus a b) w) ∧
      (∃ w : List Bool, w.length = tt5MinusSharpLen a b ∧ AvoidsDigraph (tt5Minus a b) w) ∧
      ¬ Avoidable2 (tt5Minus a b) ∧
      46 ≤ tt5MinusSharpLen a b ∧ tt5MinusSharpLen a b ≤ 74 := by sorry
theorem fB5_strictly_expanding_on_validB5 {u : List (Fin 5)} (hu : ValidB5 u)
    (hlen : 3 ≤ u.length) : u.length < (applyMorph fB5 u).length := by sorry
theorem iterMorph_fB5_3_length_ge (w : List (Fin 5)) :
    2 * w.length ≤ (iterMorph fB5 3 w).length := by sorry
theorem applyMorph_tau_injective_on_b5_factors {u v : List (Fin 5)}
    (hu : IsFactorInf u b5) (hv : IsFactorInf v b5)
    (heq : applyMorph tau u = applyMorph tau v) : u = v := by sorry
theorem validB5_of_isFactorInf_b5 {u : List (Fin 5)} (h : IsFactorInf u b5) : ValidB5 u := by sorry
theorem fB5_isSuffixCode : IsSuffixCode fB5 := by sorry
theorem applyMorph_fB5_injective : Function.Injective (applyMorph fB5) := by sorry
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
    AvoidsDigraphInf G W := by sorry
theorem avoidable2_of_hom {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (φ : DigraphHom H G) (hH : Avoidable2 H) : Avoidable2 G := by sorry
theorem b5_squarefree {u : List (Fin 5)} (hu : u ≠ []) : ¬ IsFactorInf (u ++ u) b5 := by sorry
theorem b5_iter_lengths :
    (List.range 9).map (fun n => (iterMorph fB5 n [0]).length) =
      [1, 2, 4, 7, 11, 17, 27, 44, 72] := by sorry
theorem b5_prefix_17 :
    prefixOf b5 17 = [0, 1, 2, 3, 4, 2, 1, 0, 4, 2, 3, 0, 1, 0, 4, 2, 1] := by sorry
theorem C3_occurs_U_prefix7 : OccursDigraph C3 (prefixOf U 7) := by sorry
theorem TT3_occurs_U_prefix9 : OccursDigraph (TT 3) (prefixOf U 9) := by sorry
theorem TT4_occurs_U_prefix13 : OccursDigraph (TT 4) (prefixOf U 13) := by sorry

end XYXAvoid
