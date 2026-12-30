/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Dedup
public import XYXAvoid.Basic

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option maxRecDepth 4096

/-!
# Complete 4-Variable Loopless Digraph Census (`4096 → 217` Classes, Exact `12 / 205` Split)

This module formalizes the finite combinatorial census underlying the minimum-arc
corollary and the 4-variable classification. The census facts in the first four items
below are proved with no hypotheses. The two bridges to `Avoidable2` are conditional:
`four_var_classification` assumes `h_min7` (each of the 7 digraphs `min7Graph i` is
2-avoidable) and `h_max5` (none of the 5 digraphs `max5Graph j` is 2-avoidable), and
`four_var_le8_unavoidable` assumes `h_max5`. This module does not prove `h_min7` or
`h_max5`, and no other module of this package uses these two theorems, so the
classification question of Ochem & Rosenfeld 2021 (Section 7) is not settled here. Contents:

- Faithful 12-bit representation `Mask4 := Fin 4096` of all `2^12 = 4096` loopless digraphs
  on `Fin 4`, bridged via exact isomorphism to `LooplessDigraph (Fin 4)`.
- Full `S_4` group action `permMask` (all 24 vertex permutations) and canonical orbit
  representative `canon4`.
- **Exact orbit-partition census** (proved via kernel reduction, ZERO `native_decide`):
  - `card_all_classes_4`: `218` isomorphism classes (including the empty digraph).
  - `card_classes_4`: **`217`** non-empty isomorphism classes.
- **The 7 classes of `h_min7`** (`S1, G2, G3, G4, G5, G6, S10`), two 10-arc
  supergraphs (`G7` containing `G2`, `G8` containing `G3`), and the **5 classes of
  `h_max5`** (`M1, M2, M3, M4, M5`):
  - `min7_antichain` and `max5_antichain`: pairwise non-isomorphic & incomparable antichains.
  - `no_min7_embeds_max5`: complete disjointness between upward closure of `min7` and
    downward closure of `max5`.
  - `card_avoidable_classes`: the upward closure of `min7` has exactly **`12`** classes.
  - `card_unavoidable_classes`: its complement has exactly **`205`** classes.
  - `all_le8_arcs_unavoidable` places every nonempty class with at most `8` arcs among the `205` classes.
  - `card_avoidable_9_arcs`: **exactly 6 classes** with `9` arcs lie in the `12` (`S1, G2..G6`),
    so `9` is the least arc count among the `12`.
- **4-Variable Classification Theorem (`four_var_classification`)**, conditional on
  `h_min7` and `h_max5`: a loopless digraph on `Fin 4` is 2-avoidable if and only if one
  of the 7 digraphs `min7Graph i` embeds into it.
- **Minimum-Arc Corollary (`four_var_le8_unavoidable`)**, conditional on `h_max5`: no
  loopless digraph on `Fin 4` with at most `8` arcs is 2-avoidable.
-/

@[expose] public section

namespace XYXAvoid

section SortedHelpers

/-- Linear strict-monotonicity check on `List ℕ` (avoids quadratic `Nodup` proof terms). -/
def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlySorted (b :: t)

theorem mem_gt_of_isStrictlySorted {a : ℕ} {t : List ℕ}
    (hs : isStrictlySorted (a :: t) = true) : ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; cases hx
  | cons b l ih =>
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hl
    · exact hs.1
    · exact Nat.lt_trans hs.1 (ih hs.2 x hl)

theorem nodup_of_isStrictlySorted {l : List ℕ} (hs : isStrictlySorted l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => Nat.lt_irrefl a (mem_gt_of_isStrictlySorted hs a hmem), ?_⟩
    cases t with
    | nil => exact List.nodup_nil
    | cons b l =>
      simp only [isStrictlySorted, Bool.and_eq_true] at hs
      exact ih hs.2

/-- Linear merge check verifying that a sorted list `all` is the disjoint union of
sorted lists `xs` and `ys`. -/
def mergeCheck : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | a :: as, x :: xs, ys =>
    if a == x then mergeCheck as xs ys
    else match ys with
      | y :: ys' => (a == y) && mergeCheck as (x :: xs) ys'
      | [] => false
  | a :: as, [], y :: ys => (a == y) && mergeCheck as [] ys
  | _, _, _ => false

theorem mergeCheck_sound {all xs ys : List ℕ} (h : mergeCheck all xs ys = true) :
    (∀ c ∈ all, c ∈ xs ∨ c ∈ ys) ∧ (∀ c ∈ xs, c ∈ all) ∧ (∀ c ∈ ys, c ∈ all) := by
  induction all generalizing xs ys with
  | nil =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp
      | cons y ys => simp [mergeCheck] at h
    | cons x xs => simp [mergeCheck] at h
  | cons a as ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [mergeCheck] at h
      | cons y ys =>
        simp only [mergeCheck, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, hrec⟩
        rcases ih hrec with ⟨h1, _, h3⟩
        refine ⟨?_, by simp, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcas
          · exact Or.inr List.mem_cons_self
          · rcases h1 c hcas with hnil | hys
            · cases hnil
            · exact Or.inr (List.mem_cons_of_mem a hys)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcys
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (h3 c hcys)
    | cons x xs =>
      simp only [mergeCheck] at h
      by_cases hax : a == x
      · simp only [hax, ↓reduceIte] at h
        have heq : a = x := beq_iff_eq.mp hax
        subst heq
        rcases ih h with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcas
          · exact Or.inl List.mem_cons_self
          · rcases h1 c hcas with hxs | hys
            · exact Or.inl (List.mem_cons_of_mem a hxs)
            · exact Or.inr hys
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hcxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (h2 c hcxs)
        · intro c hc
          exact List.mem_cons_of_mem a (h3 c hc)
      · simp only [hax, Bool.false_eq_true, ↓reduceIte] at h
        cases ys with
        | nil => simp at h
        | cons y ys =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, hrec⟩
          rcases ih hrec with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hcas
            · exact Or.inr List.mem_cons_self
            · rcases h1 c hcas with hxs | hys
              · exact Or.inl hxs
              · exact Or.inr (List.mem_cons_of_mem a hys)
          · intro c hc
            exact List.mem_cons_of_mem a (h2 c hc)
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hcys
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (h3 c hcys)

end SortedHelpers

section BitEncoding

/-- 12-bit mask representing a loopless digraph on `Fin 4`. -/
abbrev Mask4 := Fin 4096

/-- Powers of 2 for the 12 arc positions. -/
def pow2 (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | _ => 2048

theorem pow2_eq (i : Fin 12) : pow2 i = 2 ^ i.val := by
  fin_cases i <;> rfl

/-- Bit `i` of a natural number `m` (uses kernel-primitive `Nat.div` and `Nat.mod`). -/
def hasBit (m : ℕ) (i : Fin 12) : Bool :=
  (m / pow2 i) % 2 == 1

/-- Pack 12 booleans into a 12-bit natural number. -/
def packBits (b : Fin 12 → Bool) : ℕ :=
  (if b 0 then 1 else 0) +
  (if b 1 then 2 else 0) +
  (if b 2 then 4 else 0) +
  (if b 3 then 8 else 0) +
  (if b 4 then 16 else 0) +
  (if b 5 then 32 else 0) +
  (if b 6 then 64 else 0) +
  (if b 7 then 128 else 0) +
  (if b 8 then 256 else 0) +
  (if b 9 then 512 else 0) +
  (if b 10 then 1024 else 0) +
  (if b 11 then 2048 else 0)

private def packHi (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packHi f n + if f n then 2 ^ n else 0

private theorem packHi_lt (f : ℕ → Bool) (n : ℕ) : packHi f n < 2 ^ n := by
  induction n with
  | zero => simp [packHi]
  | succ n ih =>
    simp only [packHi, Nat.pow_succ]
    cases f n <;> simp <;> omega

private theorem packHi_bit (f : ℕ → Bool) (n j : ℕ) (hj : j < n) :
    (packHi f n / 2 ^ j) % 2 = if f j then 1 else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [packHi]
    by_cases hjn : j = n
    · subst hjn
      have hlt : packHi f j < 2 ^ j := packHi_lt f j
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      cases hf : f j
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hdiv : (packHi f j + 2 ^ j) / 2 ^ j = 1 := by
          rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
        rw [hdiv]
    · have hlt : j < n := by omega
      cases hf : f n
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hlt
      · simp only [↓reduceIte]
        have hk : ∃ k, n = j + (k + 1) := ⟨n - j - 1, by omega⟩
        rcases hk with ⟨k, rfl⟩
        have hpow : 2 ^ (j + (k + 1)) = 2 ^ j * (2 * 2 ^ k) := by
          rw [Nat.pow_add, Nat.pow_succ']
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
        have hmod : (packHi f (j + (k + 1)) / 2 ^ j + 2 * 2 ^ k) % 2 =
            (packHi f (j + (k + 1)) / 2 ^ j) % 2 := by
          omega
        rw [hmod]
        exact ih hlt

private theorem packHi_of_nat (m n : ℕ) :
    packHi (fun i => (m / 2 ^ i) % 2 == 1) n = m % 2 ^ n := by
  induction n with
  | zero => simp [packHi, Nat.mod_one]
  | succ n ih =>
    simp only [packHi, ih]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hmod2 : m % (2 ^ (n + 1)) = m % 2 ^ n + 2 ^ n * ((m / 2 ^ n) % 2) := by
      have h1 := Nat.div_add_mod m (2 ^ n)
      have h2 := Nat.div_add_mod (m / 2 ^ n) 2
      have hlt1 : m % 2 ^ n < 2 ^ n := Nat.mod_lt m hpos
      have hlt2 : (m / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      rw [hpow]
      have hdecomp : m = (m % 2 ^ n + 2 ^ n * ((m / 2 ^ n) % 2)) +
          (2 ^ n * 2) * (m / 2 ^ n / 2) := by
        calc m = 2 ^ n * (m / 2 ^ n) + m % 2 ^ n := h1.symm
          _ = 2 ^ n * (2 * (m / 2 ^ n / 2) + (m / 2 ^ n) % 2) + m % 2 ^ n := by rw [h2]
          _ = (m % 2 ^ n + 2 ^ n * ((m / 2 ^ n) % 2)) + (2 ^ n * 2) * (m / 2 ^ n / 2) := by ring
      have hbound : m % 2 ^ n + 2 ^ n * ((m / 2 ^ n) % 2) < 2 ^ n * 2 := by
        have : (m / 2 ^ n) % 2 ≤ 1 := by omega
        nlinarith
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
    rw [hmod2]
    have hlt2 : (m / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with h0 | h1
    · have hz : (m / 2 ^ n) % 2 = 0 := by omega
      simp [hz]
    · simp [h1]

private theorem packBits_eq_packHi (b : Fin 12 → Bool) :
    packBits b = packHi (fun i => if h : i < 12 then b ⟨i, h⟩ else false) 12 := by
  simp only [packBits, packHi]
  simp only [show (0 : ℕ) < 12 by omega, show (1 : ℕ) < 12 by omega,
    show (2 : ℕ) < 12 by omega, show (3 : ℕ) < 12 by omega,
    show (4 : ℕ) < 12 by omega, show (5 : ℕ) < 12 by omega,
    show (6 : ℕ) < 12 by omega, show (7 : ℕ) < 12 by omega,
    show (8 : ℕ) < 12 by omega, show (9 : ℕ) < 12 by omega,
    show (10 : ℕ) < 12 by omega, show (11 : ℕ) < 12 by omega, ↓reduceDIte]
  norm_num

theorem packBits_lt (b : Fin 12 → Bool) : packBits b < 4096 := by
  rw [packBits_eq_packHi]
  exact packHi_lt _ 12

theorem hasBit_packBits (b : Fin 12 → Bool) (i : Fin 12) :
    hasBit (packBits b) i = b i := by
  rw [hasBit, pow2_eq, packBits_eq_packHi, packHi_bit _ 12 i.val i.isLt]
  simp only [i.isLt, ↓reduceDIte]
  cases b i <;> rfl

theorem packBits_hasBit {m : ℕ} (hm : m < 4096) :
    packBits (fun i => hasBit m i) = m := by
  rw [packBits_eq_packHi]
  have heq : packHi (fun i => if h : i < 12 then hasBit m ⟨i, h⟩ else false) 12 =
      packHi (fun i => (m / 2 ^ i) % 2 == 1) 12 := by
    have hgen : ∀ (f g : ℕ → Bool) (n : ℕ), (∀ k < n, f k = g k) → packHi f n = packHi g n := by
      intro f g n hfg
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [packHi]
        rw [ih (fun k hk => hfg k (by omega)), hfg n (by omega)]
    apply hgen
    intro k hk
    simp only [hk, ↓reduceDIte, hasBit, pow2_eq]
  rw [heq, packHi_of_nat]
  exact Nat.mod_eq_of_lt hm

theorem mask_eq_of_hasBit {m₁ m₂ : Mask4} (h : ∀ i : Fin 12, hasBit m₁.val i = hasBit m₂.val i) :
    m₁ = m₂ := by
  apply Fin.ext
  have h1 := packBits_hasBit m₁.isLt
  have h2 := packBits_hasBit m₂.isLt
  have hfun : (fun i => hasBit m₁.val i) = (fun i => hasBit m₂.val i) := funext h
  rw [← h1, ← h2, hfun]

end BitEncoding

section ArcBridge

/-- Enumeration of the 12 ordered pairs `(u, v)` of distinct vertices in `Fin 4`. -/
def arcOfIdx (i : Fin 12) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 0)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (2, 0)
  | 7 => (2, 1)
  | 8 => (2, 3)
  | 9 => (3, 0)
  | 10 => (3, 1)
  | _ => (3, 2)

/-- Arc index `Fin 12` for an ordered pair `(u, v)` of vertices (meaningful when `u ≠ v`). -/
def idxOfArc (u v : Fin 4) : Fin 12 :=
  match u.val, v.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 0 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 2, 0 => 6
  | 2, 1 => 7
  | 2, 3 => 8
  | 3, 0 => 9
  | 3, 1 => 10
  | 3, 2 => 11
  | _, _ => 0

theorem arcOfIdx_ne (i : Fin 12) : (arcOfIdx i).1 ≠ (arcOfIdx i).2 := by
  fin_cases i <;> decide

theorem idxOfArc_arcOfIdx (i : Fin 12) : idxOfArc (arcOfIdx i).1 (arcOfIdx i).2 = i := by
  fin_cases i <;> decide

theorem arcOfIdx_idxOfArc {u v : Fin 4} (h : u ≠ v) :
    arcOfIdx (idxOfArc u v) = (u, v) := by
  fin_cases u <;> fin_cases v
  all_goals first | exact absurd rfl h | decide

/-- Convert a 12-bit mask `m : Mask4` into a `LooplessDigraph (Fin 4)`. -/
def maskToDigraph (m : Mask4) : LooplessDigraph (Fin 4) where
  adj u v := u ≠ v ∧ hasBit m.val (idxOfArc u v) = true
  loopless _ h := h.1 rfl

/-- Convert any decidable `LooplessDigraph (Fin 4)` into its exact 12-bit mask. -/
def digraphToMask (G : LooplessDigraph (Fin 4)) [DecidableRel G.adj] : Mask4 :=
  ⟨packBits (fun i => decide (G.adj (arcOfIdx i).1 (arcOfIdx i).2)), packBits_lt _⟩

theorem maskToDigraph_digraphToMask_adj (G : LooplessDigraph (Fin 4)) [DecidableRel G.adj]
    (u v : Fin 4) : (maskToDigraph (digraphToMask G)).adj u v ↔ G.adj u v := by
  simp only [maskToDigraph, digraphToMask, hasBit_packBits, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, hadj⟩
    have hpair := arcOfIdx_idxOfArc hne
    simpa [hpair] using hadj
  · intro hadj
    have hne : u ≠ v := fun heq => G.loopless u (heq ▸ hadj)
    refine ⟨hne, ?_⟩
    have hpair := arcOfIdx_idxOfArc hne
    simpa [hpair] using hadj

/-- Every `LooplessDigraph (Fin 4)` is isomorphic (via identity on vertices) to `maskToDigraph m`
for some `m : Mask4`. -/
theorem exists_mask_iso (G : LooplessDigraph (Fin 4)) :
    ∃ m : Mask4, Nonempty (DigraphIso (maskToDigraph m) G) := by
  classical
  refine ⟨digraphToMask G, ⟨⟨Equiv.refl (Fin 4), ?_⟩⟩⟩
  intro u v
  exact (maskToDigraph_digraphToMask_adj G u v).symm

/-- Number of arcs (popcount) of a 12-bit mask. -/
def arcCount (m : ℕ) : ℕ :=
  (List.finRange 12).countP (fun i => hasBit m i)

end ArcBridge

section S4Action

/-- Helper to build a function `Fin 4 → Fin 4` without vector notation overhead. -/
def mkPerm4 (a b c d : Fin 4) (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Explicit enumeration of all 24 permutations of `Fin 4` in lexicographic order. -/
def perm4Fun (k : Fin 24) : Fin 4 → Fin 4 :=
  match k.val with
  | 0  => mkPerm4 0 1 2 3
  | 1  => mkPerm4 0 1 3 2
  | 2  => mkPerm4 0 2 1 3
  | 3  => mkPerm4 0 2 3 1
  | 4  => mkPerm4 0 3 1 2
  | 5  => mkPerm4 0 3 2 1
  | 6  => mkPerm4 1 0 2 3
  | 7  => mkPerm4 1 0 3 2
  | 8  => mkPerm4 1 2 0 3
  | 9  => mkPerm4 1 2 3 0
  | 10 => mkPerm4 1 3 0 2
  | 11 => mkPerm4 1 3 2 0
  | 12 => mkPerm4 2 0 1 3
  | 13 => mkPerm4 2 0 3 1
  | 14 => mkPerm4 2 1 0 3
  | 15 => mkPerm4 2 1 3 0
  | 16 => mkPerm4 2 3 0 1
  | 17 => mkPerm4 2 3 1 0
  | 18 => mkPerm4 3 0 1 2
  | 19 => mkPerm4 3 0 2 1
  | 20 => mkPerm4 3 1 0 2
  | 21 => mkPerm4 3 1 2 0
  | 22 => mkPerm4 3 2 0 1
  | _  => mkPerm4 3 2 1 0

/-- Inverse index of each of the 24 permutations in `S_4`. -/
def perm4InvIdx (k : Fin 24) : Fin 24 :=
  match k.val with
  | 0  => 0
  | 1  => 1
  | 2  => 2
  | 3  => 4
  | 4  => 3
  | 5  => 5
  | 6  => 6
  | 7  => 7
  | 8  => 12
  | 9  => 18
  | 10 => 13
  | 11 => 19
  | 12 => 8
  | 13 => 10
  | 14 => 14
  | 15 => 20
  | 16 => 16
  | 17 => 22
  | 18 => 9
  | 19 => 11
  | 20 => 15
  | 21 => 21
  | 22 => 17
  | _  => 23

theorem perm4_left_inv : ∀ (k : Fin 24) (x : Fin 4),
    perm4Fun (perm4InvIdx k) (perm4Fun k x) = x := by
  decide

theorem perm4_right_inv : ∀ (k : Fin 24) (x : Fin 4),
    perm4Fun k (perm4Fun (perm4InvIdx k) x) = x := by
  decide

/-- The `k`-th permutation of `Fin 4` as a Mathlib `Equiv.Perm (Fin 4)`. -/
def perm4Equiv (k : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := perm4Fun k
  invFun := perm4Fun (perm4InvIdx k)
  left_inv := perm4_left_inv k
  right_inv := perm4_right_inv k

private theorem perm4Fun_eq_imp_eq : ∀ (k₁ k₂ : Fin 24),
    (∀ x : Fin 4, perm4Fun k₁ x = perm4Fun k₂ x) → k₁ = k₂ := by
  decide

theorem perm4Equiv_injective : Function.Injective perm4Equiv := by
  intro k₁ k₂ h
  exact perm4Fun_eq_imp_eq k₁ k₂ (fun x => congrArg (fun e => e x) h)

/-- Every `σ : Equiv.Perm (Fin 4)` appears in our 24-element enumeration `perm4Equiv`. -/
theorem perm4_surj (σ : Equiv.Perm (Fin 4)) : ∃ k : Fin 24, perm4Equiv k = σ := by
  have himg : Finset.image perm4Equiv Finset.univ = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ perm4Equiv_injective]
    simp [Fintype.card_perm]
    decide
  have hmem : σ ∈ Finset.image perm4Equiv Finset.univ := by
    rw [himg]; exact Finset.mem_univ σ
  rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- Action of permutation `k` on arc index `i`: maps `(u, v)` to `(σ u, σ v)`. -/
def permArc (k : Fin 24) (i : Fin 12) : Fin 12 :=
  let p := arcOfIdx i
  idxOfArc (perm4Fun k p.1) (perm4Fun k p.2)

/-- Inverse action of permutation `k` on arc index `j`: maps `(x, y)` to `(σ⁻¹ x, σ⁻¹ y)`. -/
def permArcInv (k : Fin 24) (j : Fin 12) : Fin 12 :=
  permArc (perm4InvIdx k) j

theorem permArcInv_permArc : ∀ (k : Fin 24) (i : Fin 12), permArcInv k (permArc k i) = i := by
  decide

theorem permArc_permArcInv : ∀ (k : Fin 24) (j : Fin 12), permArc k (permArcInv k j) = j := by
  decide

/-- Action of permutation `k ∈ S_4` on a 12-bit digraph mask (as a `Nat`). -/
def permMaskNat (k : Fin 24) (m : ℕ) : ℕ :=
  packBits (fun j => hasBit m (permArcInv k j))

/-- Action of permutation `k ∈ S_4` on `Mask4`. -/
def permMask (k : Fin 24) (m : Mask4) : Mask4 :=
  ⟨permMaskNat k m.val, packBits_lt _⟩

theorem hasBit_permMask (k : Fin 24) (m : Mask4) (j : Fin 12) :
    hasBit (permMask k m).val j = hasBit m.val (permArcInv k j) := by
  exact hasBit_packBits (fun i => hasBit m.val (permArcInv k i)) j

theorem hasBit_permMask_permArc (k : Fin 24) (m : Mask4) (i : Fin 12) :
    hasBit (permMask k m).val (permArc k i) = hasBit m.val i := by
  rw [hasBit_permMask, permArcInv_permArc]

theorem permArc_idxOfArc (k : Fin 24) {u v : Fin 4} (h : u ≠ v) :
    permArc k (idxOfArc u v) = idxOfArc (perm4Fun k u) (perm4Fun k v) := by
  simp only [permArc, arcOfIdx_idxOfArc h]

/-- `permMask k m` is isomorphic to `maskToDigraph m` via `perm4Equiv k`. -/
def maskToDigraph_permMask_iso (k : Fin 24) (m : Mask4) :
    DigraphIso (maskToDigraph m) (maskToDigraph (permMask k m)) where
  toEquiv := perm4Equiv k
  map_adj_iff {u v} := by
    simp only [maskToDigraph, perm4Equiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, hbit⟩
      have huv : u ≠ v := fun heq => hne (congrArg (perm4Fun k) heq)
      refine ⟨huv, ?_⟩
      rw [← permArc_idxOfArc k huv, hasBit_permMask_permArc] at hbit
      exact hbit
    · rintro ⟨huv, hbit⟩
      have hne : perm4Fun k u ≠ perm4Fun k v := (perm4Equiv k).injective.ne huv
      refine ⟨hne, ?_⟩
      rw [← permArc_idxOfArc k huv, hasBit_permMask_permArc]
      exact hbit

private theorem permArcInv_zero : ∀ i : Fin 12, permArcInv 0 i = i := by
  decide

theorem permMask_id (m : Mask4) : permMask 0 m = m := by
  apply mask_eq_of_hasBit
  intro i
  rw [hasBit_permMask, permArcInv_zero]

private theorem permArcInv_inv : ∀ (k : Fin 24) (i : Fin 12),
    permArcInv k (permArcInv (perm4InvIdx k) i) = i := by
  decide

theorem permMask_inv (k : Fin 24) (m : Mask4) :
    permMask (perm4InvIdx k) (permMask k m) = m := by
  apply mask_eq_of_hasBit
  intro i
  rw [hasBit_permMask, hasBit_permMask, permArcInv_inv]

theorem permMask_comp (k₁ k₂ : Fin 24) :
    ∃ k₃ : Fin 24, ∀ m : Mask4, permMask k₁ (permMask k₂ m) = permMask k₃ m := by
  rcases perm4_surj ((perm4Equiv k₂).trans (perm4Equiv k₁)) with ⟨k₃, hk₃⟩
  refine ⟨k₃, fun m => ?_⟩
  apply mask_eq_of_hasBit
  intro j
  rw [hasBit_permMask, hasBit_permMask, hasBit_permMask]
  have hinv : perm4Equiv (perm4InvIdx k₃) =
      (perm4Equiv (perm4InvIdx k₁)).trans (perm4Equiv (perm4InvIdx k₂)) := by
    refine Equiv.ext fun x => ?_
    apply (perm4Equiv k₃).injective
    have h1 : perm4Equiv k₃ (perm4Equiv (perm4InvIdx k₃) x) = x := perm4_right_inv k₃ x
    rw [h1, hk₃]
    simp only [Equiv.trans_apply]
    change x = perm4Fun k₁ (perm4Fun k₂ (perm4Fun (perm4InvIdx k₂) (perm4Fun (perm4InvIdx k₁) x)))
    rw [perm4_right_inv, perm4_right_inv]
  have harc : permArcInv k₂ (permArcInv k₁ j) = permArcInv k₃ j := by
    have hne1 : (arcOfIdx j).1 ≠ (arcOfIdx j).2 := arcOfIdx_ne j
    have hne2 : perm4Fun (perm4InvIdx k₁) (arcOfIdx j).1 ≠
        perm4Fun (perm4InvIdx k₁) (arcOfIdx j).2 :=
      (perm4Equiv (perm4InvIdx k₁)).injective.ne hne1
    simp only [permArcInv, permArc]
    rw [arcOfIdx_idxOfArc hne2]
    have h1 := congrArg (fun e => e (arcOfIdx j).1) hinv
    have h2 := congrArg (fun e => e (arcOfIdx j).2) hinv
    simp only [perm4Equiv, Equiv.coe_fn_mk, Equiv.trans_apply] at h1 h2
    rw [h1, h2]
  rw [harc]

end S4Action

section CanonicalCensus

/-- Canonical `S_4`-orbit representative of `m : Mask4`: the minimum mask over all 24 permutations. -/
def canon4Val (m : Mask4) : ℕ :=
  (List.finRange 24).foldl (fun acc k => Nat.min acc (permMaskNat k m.val)) m.val

private theorem foldl_min_le_init (l : List (Fin 24)) (f : Fin 24 → ℕ) (init : ℕ) :
    l.foldl (fun acc k => Nat.min acc (f k)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (Nat.min_le_left _ _)

private theorem foldl_min_le_mem (l : List (Fin 24)) (f : Fin 24 → ℕ) (init : ℕ)
    {k : Fin 24} (hk : k ∈ l) :
    l.foldl (fun acc k => Nat.min acc (f k)) init ≤ f k := by
  induction l generalizing init with
  | nil => cases hk
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with rfl | ht
    · exact (foldl_min_le_init t f _).trans (Nat.min_le_right _ _)
    · exact ih _ ht

private theorem foldl_min_mem (l : List (Fin 24)) (f : Fin 24 → ℕ) (init : ℕ) :
    l.foldl (fun acc k => Nat.min acc (f k)) init = init ∨
      ∃ k ∈ l, l.foldl (fun acc k => Nat.min acc (f k)) init = f k := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.min init (f a)) with h | ⟨k, hk, hfk⟩
    · by_cases hle : init ≤ f a
      · exact Or.inl (h.trans (Nat.min_eq_left hle))
      · exact Or.inr ⟨a, List.mem_cons_self, h.trans (Nat.min_eq_right (Nat.le_of_not_le hle))⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem a hk, hfk⟩

theorem canon4Val_lt (m : Mask4) : canon4Val m < 4096 :=
  lt_of_le_of_lt (foldl_min_le_init _ _ _) m.isLt

/-- Canonical representative `canon4 : Mask4 → Mask4`. -/
def canon4 (m : Mask4) : Mask4 :=
  ⟨canon4Val m, canon4Val_lt m⟩

theorem canon4_le_permMask (m : Mask4) (k : Fin 24) :
    (canon4 m).val ≤ (permMask k m).val :=
  foldl_min_le_mem (List.finRange 24) (fun k => permMaskNat k m.val) m.val (List.mem_finRange k)

theorem exists_permMask_eq_canon4 (m : Mask4) :
    ∃ k : Fin 24, permMask k m = canon4 m := by
  rcases foldl_min_mem (List.finRange 24) (fun k => permMaskNat k m.val) m.val with h | ⟨k, _, hk⟩
  · refine ⟨0, ?_⟩
    rw [permMask_id]
    exact Fin.ext h.symm
  · exact ⟨k, Fin.ext hk.symm⟩

theorem canon4_eq_self_of_le (m : Mask4) (hle : ∀ k : Fin 24, m.val ≤ (permMask k m).val) :
    canon4 m = m := by
  apply Fin.ext
  apply le_antisymm
  · exact foldl_min_le_init _ _ _
  · rcases exists_permMask_eq_canon4 m with ⟨k, hk⟩
    rw [← hk]
    exact hle k

/-- `canon4` is invariant under the `S_4` action. -/
theorem canon4_permMask (k : Fin 24) (m : Mask4) : canon4 (permMask k m) = canon4 m := by
  apply Fin.ext
  apply le_antisymm
  · rcases exists_permMask_eq_canon4 m with ⟨k₁, hk₁⟩
    rcases permMask_comp k₁ (perm4InvIdx k) with ⟨k₂, hk₂⟩
    have hle := canon4_le_permMask (permMask k m) k₂
    rw [← hk₂, permMask_inv, hk₁] at hle
    exact hle
  · rcases exists_permMask_eq_canon4 (permMask k m) with ⟨k₁, hk₁⟩
    rcases permMask_comp k₁ k with ⟨k₂, hk₂⟩
    have hle := canon4_le_permMask m k₂
    rw [← hk₂, hk₁] at hle
    exact hle

/-- The exact sorted list of all 218 canonical `S_4`-orbit representatives on `Fin 4`
(mask `0` followed by the `217` non-empty canonical loopless digraph masks). -/
def canon218Nat : List ℕ :=
  [ 0, 1, 3, 7, 9, 10, 11, 14, 15, 18, 19, 20, 21, 22,
    23, 27, 29, 30, 31, 54, 55, 63, 73, 75, 76, 77, 79, 81,
    83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 98, 99, 100,
    101, 102, 103, 106, 107, 108, 109, 110, 111, 115, 116, 117, 118, 119,
    122, 123, 124, 125, 126, 127, 219, 220, 221, 223, 228, 229, 230, 231,
    237, 238, 239, 246, 247, 255, 292, 293, 295, 301, 302, 303, 310, 311,
    319, 365, 367, 373, 375, 382, 383, 511, 585, 587, 591, 593, 594, 595,
    596, 597, 598, 599, 601, 602, 603, 604, 605, 606, 607, 625, 626, 627,
    630, 631, 633, 634, 635, 638, 639, 659, 660, 661, 663, 666, 667, 669,
    670, 671, 674, 675, 678, 679, 683, 686, 687, 694, 695, 703, 729, 731,
    732, 733, 735, 737, 739, 741, 742, 743, 745, 746, 747, 748, 749, 750,
    751, 753, 755, 756, 757, 758, 759, 761, 762, 763, 764, 765, 766, 767,
    819, 822, 823, 826, 827, 830, 831, 875, 876, 877, 879, 883, 885, 886,
    887, 891, 892, 893, 894, 895, 947, 949, 951, 955, 957, 958, 959, 1019,
    1020, 1021, 1023, 1755, 1757, 1758, 1759, 1782, 1783, 1791, 1883, 1887, 1907, 1911,
    1917, 1918, 1919, 2029, 2031, 2039, 2047, 4095 ]

/-- Pure-`Bool` deduplication of `List ℕ` (fast in kernel reduction). -/
def dedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => if xs.any (· == x) then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat {x : ℕ} {l : List ℕ} : x ∈ dedupNat l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons a t ih =>
    simp only [dedupNat]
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

theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [dedupNat]
    by_cases h : t.any (· == a) = true
    · simp only [h, ↓reduceIte]
      exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => h ?_, ih⟩
      have hat : a ∈ t := mem_dedupNat.mp hmem
      exact List.any_eq_true.mpr ⟨a, hat, beq_self_eq_true a⟩

/-- Pure-`Nat` bit-level permutation action on 12-bit masks (zero `Fin` overhead in kernel reduction). -/
def permMaskFast (k m : ℕ) : ℕ :=
  let b0 := m % 2; let m1 := m / 2
  let b1 := m1 % 2; let m2 := m1 / 2
  let b2 := m2 % 2; let m3 := m2 / 2
  let b3 := m3 % 2; let m4 := m3 / 2
  let b4 := m4 % 2; let m5 := m4 / 2
  let b5 := m5 % 2; let m6 := m5 / 2
  let b6 := m6 % 2; let m7 := m6 / 2
  let b7 := m7 % 2; let m8 := m7 / 2
  let b8 := m8 % 2; let m9 := m8 / 2
  let b9 := m9 % 2; let m10 := m9 / 2
  let b10 := m10 % 2; let b11 := m10 / 2 % 2
  match k with
  |  0 => b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128 + b8 * 256 + b9 * 512 + b10 * 1024 + b11 * 2048
  |  1 => b0 + b2 * 2 + b1 * 4 + b3 * 8 + b5 * 16 + b4 * 32 + b9 * 64 + b10 * 128 + b11 * 256 + b6 * 512 + b7 * 1024 + b8 * 2048
  |  2 => b1 + b0 * 2 + b2 * 4 + b6 * 8 + b7 * 16 + b8 * 32 + b3 * 64 + b4 * 128 + b5 * 256 + b9 * 512 + b11 * 1024 + b10 * 2048
  |  3 => b2 + b0 * 2 + b1 * 4 + b9 * 8 + b10 * 16 + b11 * 32 + b3 * 64 + b5 * 128 + b4 * 256 + b6 * 512 + b8 * 1024 + b7 * 2048
  |  4 => b1 + b2 * 2 + b0 * 4 + b6 * 8 + b8 * 16 + b7 * 32 + b9 * 64 + b11 * 128 + b10 * 256 + b3 * 512 + b4 * 1024 + b5 * 2048
  |  5 => b2 + b1 * 2 + b0 * 4 + b9 * 8 + b11 * 16 + b10 * 32 + b6 * 64 + b8 * 128 + b7 * 256 + b3 * 512 + b5 * 1024 + b4 * 2048
  |  6 => b3 + b4 * 2 + b5 * 4 + b0 * 8 + b1 * 16 + b2 * 32 + b7 * 64 + b6 * 128 + b8 * 256 + b10 * 512 + b9 * 1024 + b11 * 2048
  |  7 => b3 + b5 * 2 + b4 * 4 + b0 * 8 + b2 * 16 + b1 * 32 + b10 * 64 + b9 * 128 + b11 * 256 + b7 * 512 + b6 * 1024 + b8 * 2048
  |  8 => b6 + b7 * 2 + b8 * 4 + b1 * 8 + b0 * 16 + b2 * 32 + b4 * 64 + b3 * 128 + b5 * 256 + b11 * 512 + b9 * 1024 + b10 * 2048
  |  9 => b9 + b10 * 2 + b11 * 4 + b2 * 8 + b0 * 16 + b1 * 32 + b5 * 64 + b3 * 128 + b4 * 256 + b8 * 512 + b6 * 1024 + b7 * 2048
  | 10 => b6 + b8 * 2 + b7 * 4 + b1 * 8 + b2 * 16 + b0 * 32 + b11 * 64 + b9 * 128 + b10 * 256 + b4 * 512 + b3 * 1024 + b5 * 2048
  | 11 => b9 + b11 * 2 + b10 * 4 + b2 * 8 + b1 * 16 + b0 * 32 + b8 * 64 + b6 * 128 + b7 * 256 + b5 * 512 + b3 * 1024 + b4 * 2048
  | 12 => b4 + b3 * 2 + b5 * 4 + b7 * 8 + b6 * 16 + b8 * 32 + b0 * 64 + b1 * 128 + b2 * 256 + b10 * 512 + b11 * 1024 + b9 * 2048
  | 13 => b5 + b3 * 2 + b4 * 4 + b10 * 8 + b9 * 16 + b11 * 32 + b0 * 64 + b2 * 128 + b1 * 256 + b7 * 512 + b8 * 1024 + b6 * 2048
  | 14 => b7 + b6 * 2 + b8 * 4 + b4 * 8 + b3 * 16 + b5 * 32 + b1 * 64 + b0 * 128 + b2 * 256 + b11 * 512 + b10 * 1024 + b9 * 2048
  | 15 => b10 + b9 * 2 + b11 * 4 + b5 * 8 + b3 * 16 + b4 * 32 + b2 * 64 + b0 * 128 + b1 * 256 + b8 * 512 + b7 * 1024 + b6 * 2048
  | 16 => b8 + b6 * 2 + b7 * 4 + b11 * 8 + b9 * 16 + b10 * 32 + b1 * 64 + b2 * 128 + b0 * 256 + b4 * 512 + b5 * 1024 + b3 * 2048
  | 17 => b11 + b9 * 2 + b10 * 4 + b8 * 8 + b6 * 16 + b7 * 32 + b2 * 64 + b1 * 128 + b0 * 256 + b5 * 512 + b4 * 1024 + b3 * 2048
  | 18 => b4 + b5 * 2 + b3 * 4 + b7 * 8 + b8 * 16 + b6 * 32 + b10 * 64 + b11 * 128 + b9 * 256 + b0 * 512 + b1 * 1024 + b2 * 2048
  | 19 => b5 + b4 * 2 + b3 * 4 + b10 * 8 + b11 * 16 + b9 * 32 + b7 * 64 + b8 * 128 + b6 * 256 + b0 * 512 + b2 * 1024 + b1 * 2048
  | 20 => b7 + b8 * 2 + b6 * 4 + b4 * 8 + b5 * 16 + b3 * 32 + b11 * 64 + b10 * 128 + b9 * 256 + b1 * 512 + b0 * 1024 + b2 * 2048
  | 21 => b10 + b11 * 2 + b9 * 4 + b5 * 8 + b4 * 16 + b3 * 32 + b8 * 64 + b7 * 128 + b6 * 256 + b2 * 512 + b0 * 1024 + b1 * 2048
  | 22 => b8 + b7 * 2 + b6 * 4 + b11 * 8 + b10 * 16 + b9 * 32 + b4 * 64 + b5 * 128 + b3 * 256 + b1 * 512 + b2 * 1024 + b0 * 2048
  |  _ => b11 + b10 * 2 + b9 * 4 + b8 * 8 + b7 * 16 + b6 * 32 + b5 * 64 + b4 * 128 + b3 * 256 + b2 * 512 + b1 * 1024 + b0 * 2048

private theorem bit_ite_eq (m d : ℕ) (w : ℕ) :
    (if (m / d) % 2 == 1 then w else 0) = ((m / d) % 2) * w := by
  have hlt : (m / d) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (m / d) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    simp

private theorem permMaskFast_eq_aux (k : Fin 24) (f : Fin 12 → Bool) :
    let b := fun i : Fin 12 => if f i then 1 else 0
    (match k.val with
      |  0 => b 0 + b 1 * 2 + b 2 * 4 + b 3 * 8 + b 4 * 16 + b 5 * 32 + b 6 * 64 + b 7 * 128 + b 8 * 256 + b 9 * 512 + b 10 * 1024 + b 11 * 2048
      |  1 => b 0 + b 2 * 2 + b 1 * 4 + b 3 * 8 + b 5 * 16 + b 4 * 32 + b 9 * 64 + b 10 * 128 + b 11 * 256 + b 6 * 512 + b 7 * 1024 + b 8 * 2048
      |  2 => b 1 + b 0 * 2 + b 2 * 4 + b 6 * 8 + b 7 * 16 + b 8 * 32 + b 3 * 64 + b 4 * 128 + b 5 * 256 + b 9 * 512 + b 11 * 1024 + b 10 * 2048
      |  3 => b 2 + b 0 * 2 + b 1 * 4 + b 9 * 8 + b 10 * 16 + b 11 * 32 + b 3 * 64 + b 5 * 128 + b 4 * 256 + b 6 * 512 + b 8 * 1024 + b 7 * 2048
      |  4 => b 1 + b 2 * 2 + b 0 * 4 + b 6 * 8 + b 8 * 16 + b 7 * 32 + b 9 * 64 + b 11 * 128 + b 10 * 256 + b 3 * 512 + b 4 * 1024 + b 5 * 2048
      |  5 => b 2 + b 1 * 2 + b 0 * 4 + b 9 * 8 + b 11 * 16 + b 10 * 32 + b 6 * 64 + b 8 * 128 + b 7 * 256 + b 3 * 512 + b 5 * 1024 + b 4 * 2048
      |  6 => b 3 + b 4 * 2 + b 5 * 4 + b 0 * 8 + b 1 * 16 + b 2 * 32 + b 7 * 64 + b 6 * 128 + b 8 * 256 + b 10 * 512 + b 9 * 1024 + b 11 * 2048
      |  7 => b 3 + b 5 * 2 + b 4 * 4 + b 0 * 8 + b 2 * 16 + b 1 * 32 + b 10 * 64 + b 9 * 128 + b 11 * 256 + b 7 * 512 + b 6 * 1024 + b 8 * 2048
      |  8 => b 6 + b 7 * 2 + b 8 * 4 + b 1 * 8 + b 0 * 16 + b 2 * 32 + b 4 * 64 + b 3 * 128 + b 5 * 256 + b 11 * 512 + b 9 * 1024 + b 10 * 2048
      |  9 => b 9 + b 10 * 2 + b 11 * 4 + b 2 * 8 + b 0 * 16 + b 1 * 32 + b 5 * 64 + b 3 * 128 + b 4 * 256 + b 8 * 512 + b 6 * 1024 + b 7 * 2048
      | 10 => b 6 + b 8 * 2 + b 7 * 4 + b 1 * 8 + b 2 * 16 + b 0 * 32 + b 11 * 64 + b 9 * 128 + b 10 * 256 + b 4 * 512 + b 3 * 1024 + b 5 * 2048
      | 11 => b 9 + b 11 * 2 + b 10 * 4 + b 2 * 8 + b 1 * 16 + b 0 * 32 + b 8 * 64 + b 6 * 128 + b 7 * 256 + b 5 * 512 + b 3 * 1024 + b 4 * 2048
      | 12 => b 4 + b 3 * 2 + b 5 * 4 + b 7 * 8 + b 6 * 16 + b 8 * 32 + b 0 * 64 + b 1 * 128 + b 2 * 256 + b 10 * 512 + b 11 * 1024 + b 9 * 2048
      | 13 => b 5 + b 3 * 2 + b 4 * 4 + b 10 * 8 + b 9 * 16 + b 11 * 32 + b 0 * 64 + b 2 * 128 + b 1 * 256 + b 7 * 512 + b 8 * 1024 + b 6 * 2048
      | 14 => b 7 + b 6 * 2 + b 8 * 4 + b 4 * 8 + b 3 * 16 + b 5 * 32 + b 1 * 64 + b 0 * 128 + b 2 * 256 + b 11 * 512 + b 10 * 1024 + b 9 * 2048
      | 15 => b 10 + b 9 * 2 + b 11 * 4 + b 5 * 8 + b 3 * 16 + b 4 * 32 + b 2 * 64 + b 0 * 128 + b 1 * 256 + b 8 * 512 + b 7 * 1024 + b 6 * 2048
      | 16 => b 8 + b 6 * 2 + b 7 * 4 + b 11 * 8 + b 9 * 16 + b 10 * 32 + b 1 * 64 + b 2 * 128 + b 0 * 256 + b 4 * 512 + b 5 * 1024 + b 3 * 2048
      | 17 => b 11 + b 9 * 2 + b 10 * 4 + b 8 * 8 + b 6 * 16 + b 7 * 32 + b 2 * 64 + b 1 * 128 + b 0 * 256 + b 5 * 512 + b 4 * 1024 + b 3 * 2048
      | 18 => b 4 + b 5 * 2 + b 3 * 4 + b 7 * 8 + b 8 * 16 + b 6 * 32 + b 10 * 64 + b 11 * 128 + b 9 * 256 + b 0 * 512 + b 1 * 1024 + b 2 * 2048
      | 19 => b 5 + b 4 * 2 + b 3 * 4 + b 10 * 8 + b 11 * 16 + b 9 * 32 + b 7 * 64 + b 8 * 128 + b 6 * 256 + b 0 * 512 + b 2 * 1024 + b 1 * 2048
      | 20 => b 7 + b 8 * 2 + b 6 * 4 + b 4 * 8 + b 5 * 16 + b 3 * 32 + b 11 * 64 + b 10 * 128 + b 9 * 256 + b 1 * 512 + b 0 * 1024 + b 2 * 2048
      | 21 => b 10 + b 11 * 2 + b 9 * 4 + b 5 * 8 + b 4 * 16 + b 3 * 32 + b 8 * 64 + b 7 * 128 + b 6 * 256 + b 2 * 512 + b 0 * 1024 + b 1 * 2048
      | 22 => b 8 + b 7 * 2 + b 6 * 4 + b 11 * 8 + b 10 * 16 + b 9 * 32 + b 4 * 64 + b 5 * 128 + b 3 * 256 + b 1 * 512 + b 2 * 1024 + b 0 * 2048
      |  _ => b 11 + b 10 * 2 + b 9 * 4 + b 8 * 8 + b 7 * 16 + b 6 * 32 + b 5 * 64 + b 4 * 128 + b 3 * 256 + b 2 * 512 + b 1 * 1024 + b 0 * 2048) =
    packBits (fun j => f (permArcInv k j)) := by
  have hite : ∀ (x : Bool) (w : ℕ), (if x then 1 else 0) * w = if x then w else 0 := by
    intro x w; cases x <;> simp
  fin_cases k <;> simp only [packBits, hite] <;> rfl

private theorem div_mod_eq_hasBit (m : ℕ) (i : Fin 12) :
    (m / pow2 i) % 2 = if hasBit m i then 1 else 0 := by
  have h := bit_ite_eq m (pow2 i) 1
  simp only [Nat.mul_one] at h
  exact h.symm

private theorem permMaskFast_eq (k : Fin 24) (m : ℕ) :
    permMaskFast k.val m = permMaskNat k m := by
  have h0 : m % 2 = if hasBit m 0 then 1 else 0 := by
    simpa [pow2] using div_mod_eq_hasBit m 0
  have h1 : m / 2 % 2 = if hasBit m 1 then 1 else 0 := div_mod_eq_hasBit m 1
  have h2 : m / 2 / 2 % 2 = if hasBit m 2 then 1 else 0 := by
    rw [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 2
  have h3 : m / 2 / 2 / 2 % 2 = if hasBit m 3 then 1 else 0 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 3
  have h4 : m / 2 / 2 / 2 / 2 % 2 = if hasBit m 4 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 4
  have h5 : m / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 5 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 5
  have h6 : m / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 6 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 6
  have h7 : m / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 7 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 7
  have h8 : m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 8 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 8
  have h9 : m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 9 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 9
  have h10 : m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 10 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 10
  have h11 : m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 = if hasBit m 11 then 1 else 0 := by
    simp only [Nat.div_div_eq_div_mul]; exact div_mod_eq_hasBit m 11
  have hmain := permMaskFast_eq_aux k (fun i => hasBit m i)
  simpa only [permMaskFast, permMaskNat, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] using hmain

/-- Fast orbit enumeration using `permMaskFast` and `dedupNat`. -/
def orbitListNat (c : ℕ) : List ℕ :=
  dedupNat ((List.range 24).map (fun k => permMaskFast k c))

/-- Orbit of `m : Mask4` as a `Finset Mask4`. -/
def orbitFinset (m : Mask4) : Finset Mask4 :=
  Finset.image (fun k : Fin 24 => permMask k m) Finset.univ

theorem canon218Nat_length : canon218Nat.length = 218 := rfl

theorem canon218Nat_lt : ∀ c ∈ canon218Nat, c < 4096 := by
  have hall : canon218Nat.all (fun c => Nat.ble c 4095) = true := rfl
  intro c hc
  have hle : c ≤ 4095 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hall c hc)
  omega

theorem canon218Nat_nodup : canon218Nat.Nodup :=
  nodup_of_isStrictlySorted (by rfl)

/-- All 218 entries of `canon218Nat` are genuinely minimal in their `S_4`-orbit (`218 × 24` checks). -/
theorem canon218Nat_canonical :
    canon218Nat.all (fun c => (List.range 24).all (fun k => Nat.ble c (permMaskFast k c))) =
      true := rfl

/-- The sum of the `S_4`-orbit sizes of the 218 canonical masks equals `2^12 = 4096`. -/
theorem canon218Nat_orbit_sum :
    (canon218Nat.map (fun c => (orbitListNat c).length)).sum = 4096 := rfl

/-- Convert `canon218Nat` to `List Mask4`. -/
def canon218List : List Mask4 :=
  canon218Nat.attach.map (fun ⟨c, hc⟩ => ⟨c, canon218Nat_lt c hc⟩)

theorem canon218List_map_val : canon218List.map Fin.val = canon218Nat := by
  simp [canon218List]

theorem canon218List_nodup : canon218List.Nodup := by
  have h := canon218Nat_nodup
  rw [← canon218List_map_val] at h
  exact List.Nodup.of_map Fin.val h

/-- The `Finset` of all 218 canonical isomorphism class representatives. -/
def canon218Finset : Finset Mask4 :=
  canon218List.toFinset

theorem canon218Finset_card : canon218Finset.card = 218 := by
  rw [canon218Finset, List.toFinset_card_of_nodup canon218List_nodup]
  have h : canon218List.length = canon218Nat.length := by
    rw [← canon218List_map_val, List.length_map]
  exact h.trans canon218Nat_length

theorem canon4_eq_self_of_mem_canon218 {c : Mask4} (hc : c ∈ canon218Finset) :
    canon4 c = c := by
  apply canon4_eq_self_of_le
  intro k
  have hmem : c.val ∈ canon218Nat := by
    rw [← canon218List_map_val]
    exact List.mem_map.mpr ⟨c, List.mem_toFinset.mp hc, rfl⟩
  have hall := List.all_eq_true.mp canon218Nat_canonical c hmem
  have hk := List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt)
  have hle := Nat.le_of_ble_eq_true hk
  rw [permMaskFast_eq k c.val] at hle
  exact hle

theorem orbitFinset_card_eq_orbitListNat (c : Mask4) :
    (orbitFinset c).card = (orbitListNat c.val).length := by
  have hmap : (orbitFinset c).image Fin.val = (orbitListNat c.val).toFinset := by
    ext x
    simp only [Finset.mem_image, orbitFinset, Finset.mem_univ, true_and,
      List.mem_toFinset, orbitListNat, mem_dedupNat, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k.val, k.isLt, permMaskFast_eq k c.val⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨permMask ⟨k, hk⟩ c, ⟨⟨k, hk⟩, rfl⟩, (permMaskFast_eq ⟨k, hk⟩ c.val).symm⟩
  have h1 : ((orbitFinset c).image Fin.val).card = (orbitFinset c).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have h2 : (orbitListNat c.val).Nodup := nodup_dedupNat _
  rw [← h1, hmap, List.toFinset_card_of_nodup h2]

theorem orbitFinset_disjoint {c₁ c₂ : Mask4}
    (hc₁ : c₁ ∈ canon218Finset) (hc₂ : c₂ ∈ canon218Finset) (hne : c₁ ≠ c₂) :
    Disjoint (orbitFinset c₁) (orbitFinset c₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hm₁ hm₂
  rcases hm₁ with ⟨k₁, rfl⟩
  rcases hm₂ with ⟨k₂, hk₂⟩
  have h1 : canon4 (permMask k₁ c₁) = c₁ := by
    rw [canon4_permMask, canon4_eq_self_of_mem_canon218 hc₁]
  have h2 : canon4 (permMask k₁ c₁) = c₂ := by
    rw [← hk₂, canon4_permMask, canon4_eq_self_of_mem_canon218 hc₂]
  exact hne (h1.symm.trans h2)

/-- **Orbit Partition Theorem (`4096 = ∑_{c ∈ canon218} |Orb(c)|`)**:
Every 12-bit mask `m : Mask4` lies in the `S_4`-orbit of a unique canonical mask in `canon218Finset`. -/
theorem biUnion_orbitFinset_eq_univ :
    canon218Finset.biUnion orbitFinset = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => orbitFinset_disjoint hc₁ hc₂ hne)]
  have hsum : ∑ c ∈ canon218Finset, (orbitFinset c).card = 4096 := by
    simp only [orbitFinset_card_eq_orbitListNat]
    rw [canon218Finset, List.sum_toFinset _ canon218List_nodup]
    have hmap : canon218List.map (fun c => (orbitListNat c.val).length) =
        canon218Nat.map (fun c => (orbitListNat c).length) := by
      rw [← canon218List_map_val, List.map_map]
      rfl
    change (canon218List.map (fun c => (orbitListNat c.val).length)).sum = 4096
    rw [hmap]
    exact canon218Nat_orbit_sum
  rw [hsum, Finset.card_univ, Fintype.card_fin]

/-- Every `m : Mask4` has its canonical representative in `canon218Finset`. -/
theorem canon4_mem_canon218 (m : Mask4) : canon4 m ∈ canon218Finset := by
  have hm : m ∈ canon218Finset.biUnion orbitFinset := by
    rw [biUnion_orbitFinset_eq_univ]; exact Finset.mem_univ m
  rcases Finset.mem_biUnion.mp hm with ⟨c, hc, hmc⟩
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hmc
  rcases hmc with ⟨k, rfl⟩
  rw [canon4_permMask, canon4_eq_self_of_mem_canon218 hc]
  exact hc

/-- Exact characterization of the set of all isomorphism classes of loopless digraphs on `Fin 4`. -/
theorem image_canon4_eq_canon218 :
    Finset.image canon4 Finset.univ = canon218Finset := by
  ext c
  constructor
  · rintro hc
    rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
    exact canon4_mem_canon218 m
  · intro hc
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, canon4_eq_self_of_mem_canon218 hc⟩

/-- All isomorphism classes of loopless digraphs on `Fin 4` (including the empty digraph): **218**. -/
def allClasses4 : Finset Mask4 :=
  Finset.image canon4 Finset.univ

/-- All non-empty isomorphism classes of loopless digraphs on `Fin 4`: **217**. -/
def nonemptyClasses4 : Finset Mask4 :=
  allClasses4.filter (fun m => m.val ≠ 0)

theorem card_all_classes_4 : allClasses4.card = 218 := by
  rw [allClasses4, image_canon4_eq_canon218, canon218Finset_card]

theorem card_classes_4 : nonemptyClasses4.card = 217 := by
  have hall : allClasses4 = canon218Finset := image_canon4_eq_canon218
  have hzero : (⟨0, by omega⟩ : Mask4) ∈ canon218Finset := by
    rw [canon218Finset, List.mem_toFinset]
    have hmem : (0 : ℕ) ∈ canon218List.map Fin.val := by
      rw [canon218List_map_val]; exact List.mem_cons_self
    rcases List.mem_map.mp hmem with ⟨x, hx, hxv⟩
    have : x = ⟨0, by omega⟩ := Fin.ext hxv
    rwa [this] at hx
  have herase : nonemptyClasses4 = canon218Finset.erase ⟨0, by omega⟩ := by
    ext x
    simp only [nonemptyClasses4, hall, Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [herase, Finset.card_erase_of_mem hzero, canon218Finset_card]

end CanonicalCensus

section Classification12_205

/-- Boolean subgraph inclusion on 12-bit masks: every arc of `m₁` is present in `m₂`. -/
def subMask (m₁ m₂ : ℕ) : Bool :=
  (List.finRange 12).all (fun i => !hasBit m₁ i || hasBit m₂ i)

/-- Fast pure-`Nat` subgraph check on 12-bit masks. -/
def subMaskFast (m₁ m₂ : ℕ) : Bool :=
  let rec go : ℕ → ℕ → ℕ → Bool
    | 0, _, _ => true
    | n + 1, a, b => (!(a % 2 == 1) || (b % 2 == 1)) && go n (a / 2) (b / 2)
  go 12 m₁ m₂

private theorem subMaskFast_go_eq (n a b : ℕ) :
    subMaskFast.go n a b = true ↔
      ∀ j < n, (a / 2 ^ j) % 2 = 1 → (b / 2 ^ j) % 2 = 1 := by
  induction n generalizing a b with
  | zero => simp [subMaskFast.go]
  | succ n ih =>
    simp only [subMaskFast.go, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, ih]
    constructor
    · rintro ⟨h0, hrec⟩ j hj ha
      cases j with
      | zero =>
        simp only [pow_zero, Nat.div_one] at ha ⊢
        rcases h0 with hne | heq
        · exact absurd ha hne
        · exact heq
      | succ j =>
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at ha ⊢
        exact hrec j (by omega) ha
    · intro h
      refine ⟨?_, ?_⟩
      · by_cases ha0 : a % 2 = 1
        · exact Or.inr (by simpa using h 0 (by omega) (by simpa using ha0))
        · exact Or.inl ha0
      · intro j hj ha
        have h' := h (j + 1) (by omega)
        simp only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at h'
        exact h' ha

theorem subMaskFast_eq_subMask (m₁ m₂ : ℕ) : subMaskFast m₁ m₂ = subMask m₁ m₂ := by
  apply Bool.eq_iff_iff.mpr
  rw [subMaskFast, subMaskFast_go_eq]
  simp only [subMask, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', hasBit, pow2_eq, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro h i
    by_cases ha : (m₁ / 2 ^ i.val) % 2 = 1
    · exact Or.inr (h i.val i.isLt ha)
    · exact Or.inl ha
  · intro h j hj ha
    rcases h ⟨j, hj⟩ with hne | heq
    · exact absurd ha hne
    · exact heq

/-- `embedsMask m₁ m₂` means `m₁` embeds as a subgraph of `m₂` up to an `S_4` vertex relabelling. -/
def embedsMask (m₁ m₂ : Mask4) : Prop :=
  ∃ k : Fin 24, subMask (permMaskNat k m₁.val) m₂.val = true

/-- Fast boolean decider for `embedsMask`. -/
def embedsMaskBool (m₁ m₂ : ℕ) : Bool :=
  (List.range 24).any (fun k => subMaskFast (permMaskFast k m₁) m₂)

theorem embedsMask_iff_bool (m₁ m₂ : Mask4) :
    embedsMask m₁ m₂ ↔ embedsMaskBool m₁.val m₂.val = true := by
  simp only [embedsMask, embedsMaskBool, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.val, k.isLt, ?_⟩
    rw [subMaskFast_eq_subMask, permMaskFast_eq]
    exact hk
  · rintro ⟨k, hk, hsub⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [subMaskFast_eq_subMask, permMaskFast_eq ⟨k, hk⟩] at hsub
    exact hsub

instance instDecidableEmbedsMask (m₁ m₂ : Mask4) : Decidable (embedsMask m₁ m₂) :=
  decidable_of_iff (embedsMaskBool m₁.val m₂.val = true) (embedsMask_iff_bool m₁ m₂).symm

theorem embedsMask_refl (m : Mask4) : embedsMask m m := by
  refine ⟨0, ?_⟩
  have h0 : permMaskNat 0 m.val = m.val := congrArg Fin.val (permMask_id m)
  rw [h0, subMask, List.all_eq_true]
  intro i _
  cases hasBit m.val i <;> rfl

theorem subMask_iff_hasBit {m₁ m₂ : ℕ} :
    subMask m₁ m₂ = true ↔ ∀ i : Fin 12, hasBit m₁ i = true → hasBit m₂ i = true := by
  simp only [subMask, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h i hi
    rcases h i with hf | ht
    · rw [hi] at hf; cases hf
    · exact ht
  · intro h i
    cases hb : hasBit m₁ i
    · exact Or.inl rfl
    · exact Or.inr (h i hb)

theorem embedsMask_trans {m₁ m₂ m₃ : Mask4}
    (h12 : embedsMask m₁ m₂) (h23 : embedsMask m₂ m₃) : embedsMask m₁ m₃ := by
  rcases h12 with ⟨k₁, hk₁⟩
  rcases h23 with ⟨k₂, hk₂⟩
  rcases permMask_comp k₂ k₁ with ⟨k₃, hk₃⟩
  refine ⟨k₃, subMask_iff_hasBit.mpr ?_⟩
  intro i hi
  have h1 := subMask_iff_hasBit.mp hk₁
  have h2 := subMask_iff_hasBit.mp hk₂
  have h3 : hasBit (permMask k₂ (permMask k₁ m₁)).val i = true := by
    change hasBit (permMask k₃ m₁).val i = true at hi
    rw [hk₃ m₁]
    exact hi
  rw [hasBit_permMask] at h3
  have h4 := h1 (permArcInv k₂ i) h3
  have h5 : hasBit (permMask k₂ m₂).val i = true := by
    rw [hasBit_permMask]; exact h4
  exact h2 i h5

theorem embedsMask_of_perm_left {m₁ m₂ : Mask4} (k : Fin 24)
    (h : embedsMask (permMask k m₁) m₂) : embedsMask m₁ m₂ := by
  rcases h with ⟨k₁, hk₁⟩
  rcases permMask_comp k₁ k with ⟨k₂, hk₂⟩
  refine ⟨k₂, ?_⟩
  have heq : permMaskNat k₂ m₁.val = permMaskNat k₁ (permMask k m₁).val :=
    (congrArg Fin.val (hk₂ m₁)).symm
  rw [heq]
  exact hk₁

theorem embedsMask_of_perm_right {m₁ m₂ : Mask4} (k : Fin 24)
    (h : embedsMask m₁ (permMask k m₂)) : embedsMask m₁ m₂ := by
  apply embedsMask_trans h
  refine ⟨perm4InvIdx k, ?_⟩
  have hinv : permMaskNat (perm4InvIdx k) (permMask k m₂).val = m₂.val :=
    congrArg Fin.val (permMask_inv k m₂)
  rw [hinv]
  exact subMask_iff_hasBit.mpr (fun _ hi => hi)

/-- Bridge between `embedsMask m₁ m₂` and `Nonempty (DigraphEmb (maskToDigraph m₁) (maskToDigraph m₂))`. -/
theorem embedsMask_iff_nonempty_emb (m₁ m₂ : Mask4) :
    embedsMask m₁ m₂ ↔ Nonempty (DigraphEmb (maskToDigraph m₁) (maskToDigraph m₂)) := by
  constructor
  · rintro ⟨k, hk⟩
    have hsub := subMask_iff_hasBit.mp hk
    refine ⟨⟨perm4Equiv k, ?_⟩⟩
    intro u v ⟨hne, hbit⟩
    have hne' : perm4Equiv k u ≠ perm4Equiv k v := (perm4Equiv k).injective.ne hne
    refine ⟨hne', ?_⟩
    apply hsub (idxOfArc (perm4Equiv k u) (perm4Equiv k v))
    change hasBit (permMask k m₁).val (idxOfArc (perm4Fun k u) (perm4Fun k v)) = true
    rw [← permArc_idxOfArc k hne, hasBit_permMask_permArc]
    exact hbit
  · rintro ⟨e⟩
    rcases perm4_surj e.toEquiv with ⟨k, hk⟩
    refine ⟨k, subMask_iff_hasBit.mpr ?_⟩
    intro j hj
    change hasBit (permMask k m₁).val j = true at hj
    rw [hasBit_permMask] at hj
    let p := arcOfIdx (permArcInv k j)
    have hpne : p.1 ≠ p.2 := arcOfIdx_ne (permArcInv k j)
    have hidx : idxOfArc p.1 p.2 = permArcInv k j := idxOfArc_arcOfIdx (permArcInv k j)
    have hadj₁ : (maskToDigraph m₁).adj p.1 p.2 := ⟨hpne, by simpa [hidx] using hj⟩
    have hadj₂ := e.map_adj hadj₁
    rw [← hk] at hadj₂
    have hpair : idxOfArc (perm4Fun k p.1) (perm4Fun k p.2) = j := by
      rw [← permArc_idxOfArc k hpne, hidx, permArc_permArcInv]
    simpa [maskToDigraph, perm4Equiv, hpair] using hadj₂.2

/-! ### The 7 Minimal 2-Avoidable Digraphs, `G7`, `G8`, and the 5 Maximal Unavoidable Digraphs -/

def S1_mask  : Mask4 := ⟨511, by omega⟩   -- 01 02 03 10 12 13 20 21 23 (9 arcs)
def G2_mask  : Mask4 := ⟨2303, by omega⟩  -- 01 02 03 10 12 13 20 21 32 (9 arcs)
def G3_mask  : Mask4 := ⟨895, by omega⟩   -- 01 02 03 10 12 13 20 23 30 (9 arcs)
def G4_mask  : Mask4 := ⟨3295, by omega⟩  -- 01 02 03 10 12 20 21 31 32 (9 arcs)
def G5_mask  : Mask4 := ⟨1887, by omega⟩  -- 01 02 03 10 12 20 23 30 31 (9 arcs)
def G6_mask  : Mask4 := ⟨3511, by omega⟩  -- 01 02 03 12 13 21 23 31 32 (9 arcs)
def S10_mask : Mask4 := ⟨3455, by omega⟩  -- 01 02 03 10 12 13 20 23 31 32 (10 arcs)

def G7_mask  : Mask4 := ⟨2815, by omega⟩  -- 01 02 03 10 12 13 20 21 30 32 (10 arcs)
def G8_mask  : Mask4 := ⟨2943, by omega⟩  -- 01 02 03 10 12 13 20 23 30 32 (10 arcs)

def M1_mask  : Mask4 := ⟨1791, by omega⟩  -- 01 02 03 10 12 13 20 21 30 31 (10 arcs, max len 81)
def M2_mask  : Mask4 := ⟨1407, by omega⟩  -- 01 02 03 10 12 13 20 23 31 (9 arcs, max len 88)
def M3_mask  : Mask4 := ⟨2431, by omega⟩  -- 01 02 03 10 12 13 20 23 32 (9 arcs, max len 101)
def M4_mask  : Mask4 := ⟨3423, by omega⟩  -- 01 02 03 10 12 20 23 31 32 (9 arcs, max len 164)
def M5_mask  : Mask4 := ⟨3487, by omega⟩  -- 01 02 03 10 12 21 23 31 32 (9 arcs, max len 163)

/-- The 7 minimal 2-avoidable 4-vertex loopless digraph masks: `S1, G2, G3, G4, G5, G6, S10`. -/
def min7Masks (i : Fin 7) : Mask4 :=
  match i.val with
  | 0 => S1_mask
  | 1 => G2_mask
  | 2 => G3_mask
  | 3 => G4_mask
  | 4 => G5_mask
  | 5 => G6_mask
  | _ => S10_mask

/-- The 5 maximal unavoidable 4-vertex loopless digraph masks: `M1, M2, M3, M4, M5`. -/
def max5Masks (j : Fin 5) : Mask4 :=
  match j.val with
  | 0 => M1_mask
  | 1 => M2_mask
  | 2 => M3_mask
  | 3 => M4_mask
  | _ => M5_mask

def S1_graph  : LooplessDigraph (Fin 4) := maskToDigraph S1_mask
def G2_graph  : LooplessDigraph (Fin 4) := maskToDigraph G2_mask
def G3_graph  : LooplessDigraph (Fin 4) := maskToDigraph G3_mask
def G4_graph  : LooplessDigraph (Fin 4) := maskToDigraph G4_mask
def G5_graph  : LooplessDigraph (Fin 4) := maskToDigraph G5_mask
def G6_graph  : LooplessDigraph (Fin 4) := maskToDigraph G6_mask
def S10_graph : LooplessDigraph (Fin 4) := maskToDigraph S10_mask
def G7_graph  : LooplessDigraph (Fin 4) := maskToDigraph G7_mask
def G8_graph  : LooplessDigraph (Fin 4) := maskToDigraph G8_mask

def min7Graph (i : Fin 7) : LooplessDigraph (Fin 4) := maskToDigraph (min7Masks i)
def max5Graph (j : Fin 5) : LooplessDigraph (Fin 4) := maskToDigraph (max5Masks j)

theorem G2_embeds_G7 : Nonempty (DigraphEmb G2_graph G7_graph) :=
  (embedsMask_iff_nonempty_emb G2_mask G7_mask).mp ⟨0, rfl⟩

theorem G3_embeds_G8 : Nonempty (DigraphEmb G3_graph G8_graph) :=
  (embedsMask_iff_nonempty_emb G3_mask G8_mask).mp ⟨0, rfl⟩

/-- The 7 minimal 2-avoidable digraphs form a strict antichain under subgraph isomorphism. -/
theorem min7_antichain : ∀ i j : Fin 7, i ≠ j → ¬ embedsMask (min7Masks i) (min7Masks j) := by
  decide

/-- The 5 maximal unavoidable digraphs form a strict antichain under subgraph isomorphism. -/
theorem max5_antichain : ∀ i j : Fin 5, i ≠ j → ¬ embedsMask (max5Masks i) (max5Masks j) := by
  decide

/-- None of the 7 minimal digraphs embeds into any of the 5 maximal unavoidable digraphs. -/
theorem no_min7_embeds_max5 : ∀ (i : Fin 7) (j : Fin 5), ¬ embedsMask (min7Masks i) (max5Masks j) := by
  decide

/-- Witness list `(c, minIdx, permIdx)` for the exact 12 avoidable canonical classes. -/
def avoidWits12 : List (ℕ × Fin 7 × Fin 24) :=
  [ (511, 0, 0), (895, 2, 0), (1019, 1, 8), (1023, 0, 0),
    (1887, 4, 0), (1917, 3, 7), (1919, 1, 1), (2029, 5, 12),
    (2031, 2, 2), (2039, 6, 3), (2047, 0, 0), (4095, 0, 0) ]

/-- Witness list `(c, maxIdx, permIdx)` for the exact 205 non-empty unavoidable canonical classes. -/
def unavoidWits205 : List (ℕ × Fin 5 × Fin 24) :=
  [ (1,0,0), (3,0,0), (7,0,0), (9,0,0), (10,0,0), (11,0,0), (14,0,0),
    (15,0,0), (18,0,0), (19,0,0), (20,0,0), (21,0,0), (22,0,0), (23,0,0),
    (27,0,0), (29,0,0), (30,0,0), (31,0,0), (54,0,0), (55,0,0), (63,0,0),
    (73,0,0), (75,0,0), (76,0,0), (77,0,0), (79,0,0), (81,0,0), (83,0,0),
    (84,0,0), (85,0,0), (86,0,0), (87,0,0), (90,0,0), (91,0,0), (92,0,0),
    (93,0,0), (94,0,0), (95,0,0), (98,0,0), (99,0,0), (100,0,0), (101,0,0),
    (102,0,0), (103,0,0), (106,0,0), (107,0,0), (108,0,0), (109,0,0), (110,0,0),
    (111,0,0), (115,0,0), (116,0,0), (117,0,0), (118,0,0), (119,0,0), (122,0,0),
    (123,0,0), (124,0,0), (125,0,0), (126,0,0), (127,0,0), (219,0,0), (220,0,0),
    (221,0,0), (223,0,0), (228,0,0), (229,0,0), (230,0,0), (231,0,0), (237,0,0),
    (238,0,0), (239,0,0), (246,0,0), (247,0,0), (255,0,0), (292,0,3), (293,0,3),
    (295,0,3), (301,0,3), (302,0,3), (303,0,3), (310,0,16), (311,1,0), (319,1,0),
    (365,0,3), (367,0,3), (373,1,0), (375,1,0), (382,1,0), (383,1,0), (585,0,0),
    (587,0,0), (591,0,0), (593,0,0), (594,0,0), (595,0,0), (596,0,0), (597,0,0),
    (598,0,0), (599,0,0), (601,0,0), (602,0,0), (603,0,0), (604,0,0), (605,0,0),
    (606,0,0), (607,0,0), (625,0,0), (626,0,0), (627,0,0), (630,0,0), (631,0,0),
    (633,0,0), (634,0,0), (635,0,0), (638,0,0), (639,0,0), (659,0,0), (660,0,0),
    (661,0,0), (663,0,0), (666,0,0), (667,0,0), (669,0,0), (670,0,0), (671,0,0),
    (674,0,0), (675,0,0), (678,0,0), (679,0,0), (683,0,0), (686,0,0), (687,0,0),
    (694,0,0), (695,0,0), (703,0,0), (729,0,0), (731,0,0), (732,0,0), (733,0,0),
    (735,0,0), (737,0,0), (739,0,0), (741,0,0), (742,0,0), (743,0,0), (745,0,0),
    (746,0,0), (747,0,0), (748,0,0), (749,0,0), (750,0,0), (751,0,0), (753,0,0),
    (755,0,0), (756,0,0), (757,0,0), (758,0,0), (759,0,0), (761,0,0), (762,0,0),
    (763,0,0), (764,0,0), (765,0,0), (766,0,0), (767,0,0), (819,1,6), (822,0,16),
    (823,1,6), (826,1,6), (827,1,6), (830,1,6), (831,1,6), (875,0,3), (876,0,3),
    (877,0,3), (879,0,3), (883,1,8), (885,1,8), (886,0,16), (887,1,8), (891,3,13),
    (892,2,12), (893,2,12), (894,2,14), (947,1,6), (949,0,13), (951,1,6), (955,1,6),
    (957,0,13), (958,1,6), (959,1,6), (1020,2,12), (1021,2,12), (1755,0,0), (1757,0,0),
    (1758,0,0), (1759,0,0), (1782,0,0), (1783,0,0), (1791,0,0), (1883,3,13), (1907,3,4),
    (1911,3,4), (1918,4,13) ]

theorem avoidWits12_valid :
    avoidWits12.all (fun ⟨c, mi, pi⟩ => subMaskFast (permMaskFast pi.val (min7Masks mi).val) c) = true := rfl

theorem unavoidWits205_valid :
    unavoidWits205.all (fun ⟨c, xi, pi⟩ => subMaskFast (permMaskFast pi.val c) (max5Masks xi).val) = true := rfl

def avoid12Nat : List ℕ := avoidWits12.map Prod.fst
def unavoid205Nat : List ℕ := unavoidWits205.map Prod.fst

theorem avoid12_nodup : avoid12Nat.Nodup := nodup_of_isStrictlySorted (by rfl)
theorem unavoid205_nodup : unavoid205Nat.Nodup := nodup_of_isStrictlySorted (by rfl)
theorem avoid12_length : avoid12Nat.length = 12 := rfl
theorem unavoid205_length : unavoid205Nat.length = 205 := rfl

private theorem canon217_merge_ok :
    mergeCheck canon218Nat.tail avoid12Nat unavoid205Nat = true := rfl

/-- Every non-empty canonical mask in `canon218Nat` belongs to `avoid12Nat` or `unavoid205Nat`. -/
theorem canon217_covered :
    ∀ c ∈ canon218Nat.tail, c ∈ avoid12Nat ∨ c ∈ unavoid205Nat :=
  (mergeCheck_sound canon217_merge_ok).1

theorem avoid12_subset_canon217 : ∀ c ∈ avoid12Nat, c ∈ canon218Nat.tail :=
  (mergeCheck_sound canon217_merge_ok).2.1

theorem unavoid205_subset_canon217 : ∀ c ∈ unavoid205Nat, c ∈ canon218Nat.tail :=
  (mergeCheck_sound canon217_merge_ok).2.2

/-- Upward-closure predicate: `c` contains at least one of the 7 minimal digraphs. -/
def isAboveMin7 (c : Mask4) : Prop :=
  ∃ i : Fin 7, embedsMask (min7Masks i) c

/-- Downward-closure predicate: `c` embeds into at least one of the 5 maximal unavoidable digraphs. -/
def isBelowMax5 (c : Mask4) : Prop :=
  ∃ j : Fin 5, embedsMask c (max5Masks j)

instance instDecidableIsAboveMin7 (c : Mask4) : Decidable (isAboveMin7 c) :=
  inferInstanceAs (Decidable (∃ i : Fin 7, embedsMask (min7Masks i) c))

instance instDecidableIsBelowMax5 (c : Mask4) : Decidable (isBelowMax5 c) :=
  inferInstanceAs (Decidable (∃ j : Fin 5, embedsMask c (max5Masks j)))

theorem not_above_and_below (c : Mask4) : ¬ (isAboveMin7 c ∧ isBelowMax5 c) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  exact no_min7_embeds_max5 i j (embedsMask_trans hi hj)

theorem isAboveMin7_of_mem_avoid12 {c : Mask4} (hc : c.val ∈ avoid12Nat) : isAboveMin7 c := by
  rcases List.mem_map.mp hc with ⟨⟨cv, mi, pi⟩, hmem, hval⟩
  have hv := List.all_eq_true.mp avoidWits12_valid ⟨cv, mi, pi⟩ hmem
  dsimp only at hv
  rw [subMaskFast_eq_subMask, permMaskFast_eq] at hv
  exact ⟨mi, pi, by simpa [← hval] using hv⟩

theorem isBelowMax5_of_mem_unavoid205 {c : Mask4} (hc : c.val ∈ unavoid205Nat) : isBelowMax5 c := by
  rcases List.mem_map.mp hc with ⟨⟨cv, xi, pi⟩, hmem, hval⟩
  have hv := List.all_eq_true.mp unavoidWits205_valid ⟨cv, xi, pi⟩ hmem
  dsimp only at hv
  rw [subMaskFast_eq_subMask, permMaskFast_eq] at hv
  exact ⟨xi, pi, by simpa [← hval] using hv⟩

theorem canon218_mem_tail_of_nonempty {c : Mask4} (hc : c ∈ nonemptyClasses4) :
    c.val ∈ canon218Nat.tail := by
  simp only [nonemptyClasses4, Finset.mem_filter, allClasses4, image_canon4_eq_canon218,
    canon218Finset, List.mem_toFinset] at hc
  have hmem : c.val ∈ canon218Nat := by
    rw [← canon218List_map_val]
    exact List.mem_map.mpr ⟨c, hc.1, rfl⟩
  cases h : canon218Nat with
  | nil => simp [h] at hmem
  | cons a t =>
    have ha : a = 0 := by
      have : canon218Nat.head? = some 0 := rfl
      simpa [h] using this
    rw [h, ha] at hmem
    rcases List.mem_cons.mp hmem with h0 | ht
    · exact absurd h0 hc.2
    · simpa [h] using ht

private theorem permMask_zero_eq : ∀ k : Fin 24, permMask k ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  decide

private theorem subMask_zero_M1 : subMask (permMaskNat 0 0) (max5Masks 0).val = true := rfl

/-- Every mask `m : Mask4` is EITHER above one of `min7` OR below one of `max5` (exclusively). -/
theorem mask4_dichotomy (m : Mask4) : isAboveMin7 m ∨ isBelowMax5 m := by
  by_cases h0 : (canon4 m).val = 0
  · right
    refine ⟨0, 0, ?_⟩
    have hm0 : m.val = 0 := by
      rcases exists_permMask_eq_canon4 m with ⟨k, hk⟩
      have hpm : permMask k m = ⟨0, by omega⟩ := Fin.ext (hk ▸ h0)
      have hinv := permMask_inv k m
      rw [hpm, permMask_zero_eq (perm4InvIdx k)] at hinv
      exact congrArg Fin.val hinv.symm
    rw [hm0]
    exact subMask_zero_M1
  · have hc : canon4 m ∈ nonemptyClasses4 := by
      simp only [nonemptyClasses4, Finset.mem_filter, allClasses4]
      exact ⟨Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, h0⟩
    have htail := canon218_mem_tail_of_nonempty hc
    have hcov := canon217_covered (canon4 m).val htail
    rcases exists_permMask_eq_canon4 m with ⟨k, hk⟩
    rcases hcov with hav | hun
    · left
      rcases isAboveMin7_of_mem_avoid12 hav with ⟨i, hi⟩
      rw [← hk] at hi
      exact ⟨i, embedsMask_of_perm_right k hi⟩
    · right
      rcases isBelowMax5_of_mem_unavoid205 hun with ⟨j, hj⟩
      rw [← hk] at hj
      exact ⟨j, embedsMask_of_perm_left k hj⟩

/-- The `Finset` of avoidable non-empty isomorphism classes (upward closure of `min7`). -/
def avoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter isAboveMin7

/-- The `Finset` of unavoidable non-empty isomorphism classes (complement in the 217 classes). -/
def unavoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter (fun c => ¬ isAboveMin7 c)

theorem avoidableClasses4_map_val :
    avoidableClasses4.image Fin.val = avoid12Nat.toFinset := by
  ext x
  simp only [Finset.mem_image, avoidableClasses4, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨c, ⟨hcn, hab⟩, rfl⟩
    have htail := canon218_mem_tail_of_nonempty hcn
    rcases canon217_covered c.val htail with h1 | h2
    · exact h1
    · exact absurd ⟨hab, isBelowMax5_of_mem_unavoid205 h2⟩ (not_above_and_below c)
  · intro hx
    have htail := avoid12_subset_canon217 x hx
    have hmem218 : x ∈ canon218Nat := List.mem_of_mem_tail htail
    have hlt : x < 4096 := canon218Nat_lt x hmem218
    let c : Mask4 := ⟨x, hlt⟩
    have hne0 : x ≠ 0 := by
      have h0 : ¬ (0 ∈ avoid12Nat) := by decide
      intro heq; exact h0 (heq ▸ hx)
    have hc218 : c ∈ canon218Finset := by
      rw [canon218Finset, List.mem_toFinset]
      rw [← canon218List_map_val] at hmem218
      rcases List.mem_map.mp hmem218 with ⟨y, hy, hyv⟩
      have : y = c := Fin.ext hyv
      rwa [this] at hy
    refine ⟨c, ⟨?_, isAboveMin7_of_mem_avoid12 hx⟩, rfl⟩
    simp only [nonemptyClasses4, Finset.mem_filter, allClasses4, image_canon4_eq_canon218]
    exact ⟨hc218, hne0⟩

/-- **Exact upward closure cardinality: `12` of the `217` classes contain one of `min7`.** -/
theorem card_avoidable_classes : avoidableClasses4.card = 12 := by
  have h1 : (avoidableClasses4.image Fin.val).card = avoidableClasses4.card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [← h1, avoidableClasses4_map_val, List.toFinset_card_of_nodup avoid12_nodup, avoid12_length]

/-- **Exact complement cardinality: `205` of the `217` classes avoid `min7` (and lie under `max5`).** -/
theorem card_unavoidable_classes : unavoidableClasses4.card = 205 := by
  have hdisj : Disjoint avoidableClasses4 unavoidableClasses4 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [avoidableClasses4, unavoidableClasses4, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hunion : avoidableClasses4 ∪ unavoidableClasses4 = nonemptyClasses4 := by
    ext x
    simp only [Finset.mem_union, avoidableClasses4, unavoidableClasses4, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hp : isAboveMin7 x
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hp⟩
  have hsum : avoidableClasses4.card + unavoidableClasses4.card = nonemptyClasses4.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_avoidable_classes, card_classes_4] at hsum
  omega

/-- Every class in `avoidableClasses4` has at least `9` arcs. -/
theorem arcCount_ge_9_of_avoidable {c : Mask4} (hc : c ∈ avoidableClasses4) :
    9 ≤ arcCount c.val := by
  have hmem : c.val ∈ avoid12Nat := by
    rw [← List.mem_toFinset, ← avoidableClasses4_map_val]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hall : avoid12Nat.all (fun m => decide (9 ≤ arcCount m)) = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp hall c.val hmem)

/-- **Every non-empty class with at most `8` arcs lies among the `205` unavoidable classes.** -/
theorem all_le8_arcs_unavoidable {c : Mask4} (hc : c ∈ nonemptyClasses4) (h8 : arcCount c.val ≤ 8) :
    c ∈ unavoidableClasses4 := by
  simp only [unavoidableClasses4, Finset.mem_filter]
  refine ⟨hc, fun hab => ?_⟩
  have h9 := arcCount_ge_9_of_avoidable (Finset.mem_filter.mpr ⟨hc, hab⟩)
  omega

/-- **Exactly `6` of the `12` avoidable classes have `9` arcs (`S1, G2, G3, G4, G5, G6`).** -/
theorem card_avoidable_9_arcs :
    (avoidableClasses4.filter (fun c => arcCount c.val = 9)).card = 6 := by
  have himg : ((avoidableClasses4.filter (fun c => arcCount c.val = 9)).image Fin.val) =
      (avoid12Nat.filter (fun m => decide (arcCount m = 9))).toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨hc, h9⟩, rfl⟩
      refine ⟨?_, h9⟩
      rw [← List.mem_toFinset, ← avoidableClasses4_map_val]
      exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    · rintro ⟨hx, h9⟩
      rw [← List.mem_toFinset, ← avoidableClasses4_map_val, Finset.mem_image] at hx
      rcases hx with ⟨c, hc, rfl⟩
      exact ⟨c, ⟨hc, h9⟩, rfl⟩
  have h1 : ((avoidableClasses4.filter (fun c => arcCount c.val = 9)).image Fin.val).card =
      (avoidableClasses4.filter (fun c => arcCount c.val = 9)).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [← h1, himg]
  have hnd : (avoid12Nat.filter (fun m => decide (arcCount m = 9))).Nodup :=
    avoid12_nodup.filter _
  rw [List.toFinset_card_of_nodup hnd]
  rfl

/-! ### Complete 4-Variable Classification Theorem Bridged to `Avoidable2` -/

/-- **Complete 4-Variable Classification Theorem**:
Parameterised explicitly by the 7 minimal 2-avoidability certificates (`h_min7`) and the
5 maximal unavoidability certificates (`h_max5`), a loopless digraph `G` on `Fin 4` is
2-avoidable if and only if at least one of the 7 minimal digraphs `S1, G2, G3, G4, G5, G6, S10`
embeds into `G`. -/
theorem four_var_classification
    (h_min7 : ∀ i : Fin 7, Avoidable2 (min7Graph i))
    (h_max5 : ∀ j : Fin 5, ¬ Avoidable2 (max5Graph j))
    (G : LooplessDigraph (Fin 4)) :
    Avoidable2 G ↔ ∃ i : Fin 7, Nonempty (DigraphEmb (min7Graph i) G) := by
  rcases exists_mask_iso G with ⟨m, ⟨iso⟩⟩
  constructor
  · intro hG
    have hm : Avoidable2 (maskToDigraph m) := (avoidable2_iff_of_iso iso).mpr hG
    rcases mask4_dichotomy m with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases (embedsMask_iff_nonempty_emb (min7Masks i) m).mp hi with ⟨emb⟩
      exact ⟨i, ⟨⟨emb.toEquiv.trans iso.toEquiv,
        fun huv => iso.map_adj_iff.mpr (emb.map_adj huv)⟩⟩⟩
    · rcases (embedsMask_iff_nonempty_emb m (max5Masks j)).mp hj with ⟨emb⟩
      exact absurd (avoidable2_of_emb emb hm) (h_max5 j)
  · rintro ⟨i, ⟨emb⟩⟩
    exact avoidable2_of_emb emb (h_min7 i)

private theorem permArcInv_perm_finRange :
    ∀ k' : Fin 24, ((List.finRange 12).map (permArcInv k')).Perm (List.finRange 12) := by
  intro k'
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange 12)).mpr
  · intro i
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨permArc k' i, permArcInv_permArc k' i⟩
  · apply List.Nodup.map _ (List.nodup_finRange 12)
    intro a b hab
    have h1 := congrArg (permArc k') hab
    simpa [permArc_permArcInv] using h1

private theorem not_isAboveMin7_zero : ¬ isAboveMin7 ⟨0, by omega⟩ := by
  decide

/-- **Minimum-Arc Corollary**:
Under `h_max5`, every loopless digraph on `Fin 4` with at most `8` arcs is NOT 2-avoidable. -/
theorem four_var_le8_unavoidable
    (h_max5 : ∀ j : Fin 5, ¬ Avoidable2 (max5Graph j))
    (m : Mask4) (h8 : arcCount m.val ≤ 8) :
    ¬ Avoidable2 (maskToDigraph m) := by
  intro hm
  rcases mask4_dichotomy m with ⟨i, hi⟩ | ⟨j, hj⟩
  · rcases exists_permMask_eq_canon4 m with ⟨k, hk⟩
    have hc_above : isAboveMin7 (canon4 m) := by
      refine ⟨i, ?_⟩
      rw [← hk]
      exact embedsMask_trans hi ⟨k, by
        have : permMaskNat k m.val = (permMask k m).val := rfl
        rw [this]
        exact subMask_iff_hasBit.mpr (fun _ h => h)⟩
    have hcarc : arcCount (canon4 m).val = arcCount m.val := by
      have hcnt : ∀ (k' : Fin 24) (x : Mask4), arcCount (permMask k' x).val = arcCount x.val := by
        intro k' x
        have heq : ∀ j : Fin 12, hasBit (permMask k' x).val j = hasBit x.val (permArcInv k' j) :=
          hasBit_permMask k' x
        simp only [arcCount, List.countP_eq_length_filter]
        have hperm := permArcInv_perm_finRange k'
        have hfilt := hperm.filter (fun i => hasBit x.val i)
        have hlen := hfilt.length_eq
        rw [List.filter_map] at hlen
        have hfn : ((fun i => hasBit x.val i) ∘ permArcInv k') =
            (fun j => hasBit (permMask k' x).val j) := by
          funext j; exact (heq j).symm
        rw [hfn, List.length_map] at hlen
        exact hlen
      rw [← hk]
      exact hcnt k m
    have hcne : (canon4 m).val ≠ 0 := by
      intro h0
      have hzero : canon4 m = ⟨0, by omega⟩ := Fin.ext h0
      rw [hzero] at hc_above
      exact not_isAboveMin7_zero hc_above
    have hcmem : canon4 m ∈ avoidableClasses4 := by
      simp only [avoidableClasses4, nonemptyClasses4, allClasses4, Finset.mem_filter]
      exact ⟨⟨Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, hcne⟩, hc_above⟩
    have h9 := arcCount_ge_9_of_avoidable hcmem
    omega
  · rcases (embedsMask_iff_nonempty_emb m (max5Masks j)).mp hj with ⟨emb⟩
    exact h_max5 j (avoidable2_of_emb emb hm)

end Classification12_205

end XYXAvoid
