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

import Mathlib.Tactic

/-!
# Basic Definitions for XYX-Formulas, Loopless Digraphs, and 2-Avoidability

This module formalizes the core definitions of Ochem & Rosenfeld (2021),
*Avoidability of palindrome patterns* (Electron. J. Combin. 28(1) #P1.4, arXiv:2005.05505):

- Finite words `List α` and their contiguous factor relation `IsFactor u w`.
- Infinite words `ℕ → α`, finite prefixes `prefixOf W n`, and infinite-word factor
  relation `IsFactorInf u W`, with the equivalence `isFactorInf_iff_exists_prefix`.
- Loopless digraphs `LooplessDigraph V`, digraph homomorphisms `DigraphHom H G`,
  and vertex-bijective subgraph embeddings `DigraphEmb H G`.
- Exact XYX-formula occurrences `OccursDigraph G w` and `OccursDigraphInf G W`
  (non-empty variable images `h v ≠ []`, distinct variables permitted to take the same word),
  avoidance `AvoidsDigraph`, `AvoidsDigraphInf`, and 2-avoidability `Avoidable2`.
- Fundamental structural theorems:
  - Cube-freeness of avoiding words (`occursDigraph_of_cube`, `occursDigraphInf_of_cube`).
  - Alphabet-morphism preservation and bit-flip symmetry (`occursDigraph_map`,
    `occursDigraph_map_not_iff`, `avoidable2_iff_complement`).
  - Ochem–Rosenfeld Lemma 18 monotonicity (`occurs_of_hom`, `occursInf_of_hom`,
    `avoidsInf_of_hom`, `avoidable2_of_hom`, `avoidable2_of_subgraph`, `avoidable2_iff_of_iso`).
  - Transitive tournaments `TT k`, cyclic triangle `C3`, and upward lift
    `tt_k_avoidable2_of_tt5`.
-/

@[expose] public section

namespace XYXAvoid

section Words

variable {α β : Type*}

/-- `IsFactor u w` means `u` occurs as a contiguous factor (subword/infix) of `w`. -/
def IsFactor (u w : List α) : Prop :=
  ∃ p s : List α, w = p ++ u ++ s

theorem isFactor_iff_isInfix {u w : List α} : IsFactor u w ↔ u <:+: w := by
  constructor
  · rintro ⟨p, s, rfl⟩
    exact ⟨p, s, rfl⟩
  · rintro ⟨p, s, h⟩
    exact ⟨p, s, h.symm⟩

theorem isFactor_refl (w : List α) : IsFactor w w :=
  ⟨[], [], by simp⟩

theorem isFactor_trans {u v w : List α} (h1 : IsFactor u v) (h2 : IsFactor v w) :
    IsFactor u w := by
  rcases h1 with ⟨p1, s1, rfl⟩
  rcases h2 with ⟨p2, s2, rfl⟩
  exact ⟨p2 ++ p1, s1 ++ s2, by simp [List.append_assoc]⟩

theorem isFactor_append_left (u v : List α) : IsFactor u (u ++ v) :=
  ⟨[], v, by simp⟩

theorem isFactor_append_right (u v : List α) : IsFactor v (u ++ v) :=
  ⟨u, [], by simp⟩

theorem isFactor_of_prefix {u v w : List α} (h : IsFactor u v) (hp : v <+: w) :
    IsFactor u w := by
  rcases hp with ⟨t, rfl⟩
  exact isFactor_trans h (isFactor_append_left v t)

theorem isFactor_map (g : α → β) {u w : List α} (h : IsFactor u w) :
    IsFactor (u.map g) (w.map g) := by
  rcases h with ⟨p, s, rfl⟩
  exact ⟨p.map g, s.map g, by simp [List.map_append]⟩

theorem isFactor_length_le {u w : List α} (h : IsFactor u w) : u.length ≤ w.length := by
  rcases h with ⟨p, s, rfl⟩
  simp
  omega

/-- Index-based characterization of contiguous factors of finite words. -/
theorem isFactor_iff_exists_idx {u w : List α} :
    IsFactor u w ↔
      ∃ i : ℕ, ∃ hi : i + u.length ≤ w.length,
        ∀ j (hj : j < u.length), w[i + j]'(by omega) = u[j] := by
  constructor
  · rintro ⟨p, s, rfl⟩
    refine ⟨p.length, by simp, ?_⟩
    intro j hj
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by omega)]
    have h2 : p.length + j - p.length = j := by omega
    simp [h2]
  · rintro ⟨i, hi, hget⟩
    refine ⟨w.take i, w.drop (i + u.length), ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop]
      omega
    · intro k hk1 hk2
      have htake : (w.take i).length = i := by simp; omega
      by_cases h1 : k < i
      · rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by omega)]
        simp
      · by_cases h2 : k < i + u.length
        · rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by omega)]
          simp only [htake]
          have hsub : i + (k - i) = k := by omega
          have hlt : k - i < u.length := by omega
          have hg := hget (k - i) hlt
          simpa [hsub] using hg
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, htake, List.getElem_drop]
          congr 1
          omega

/-- Concrete slice witness for `IsFactor u w`: if `w.drop i` starts with `u`, then `IsFactor u w`. -/
theorem isFactor_of_extract {u w : List α} (i : ℕ) (h : (w.drop i).take u.length = u) :
    IsFactor u w := by
  refine ⟨w.take i, w.drop (i + u.length), ?_⟩
  have h1 : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
  have h2 : w.drop i = (w.drop i).take u.length ++ (w.drop i).drop u.length :=
    (List.take_append_drop u.length (w.drop i)).symm
  rw [h, List.drop_drop] at h2
  calc
    w = w.take i ++ w.drop i := h1
    _ = w.take i ++ (u ++ w.drop (i + u.length)) := by rw [h2]
    _ = w.take i ++ u ++ w.drop (i + u.length) := (List.append_assoc _ _ _).symm

/-- Finite prefix of length `n` of an infinite word `W : ℕ → α`. -/
def prefixOf (W : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => W i.val

@[simp]
theorem prefixOf_length (W : ℕ → α) (n : ℕ) : (prefixOf W n).length = n := by
  simp [prefixOf]

@[simp]
theorem prefixOf_getElem (W : ℕ → α) (n : ℕ) (i : ℕ) (hi : i < (prefixOf W n).length) :
    (prefixOf W n)[i] = W i := by
  simp [prefixOf]

theorem prefixOf_prefix_of_le (W : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    prefixOf W m <+: prefixOf W n := by
  refine ⟨List.ofFn (fun i : Fin (n - m) => W (m + i.val)), ?_⟩
  apply List.ext_getElem
  · simp [prefixOf]; omega
  · intro k hk1 hk2
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by simp [hkm])]
      simp [prefixOf]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [prefixOf_length, List.getElem_ofFn, prefixOf_getElem]
      congr 1
      omega

/-- `IsFactorInf u W` means the finite word `u` occurs as a contiguous factor of the
infinite word `W : ℕ → α`. -/
def IsFactorInf (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

/-- Equivalence between the index-based infinite-word factor definition and occurring
in some finite prefix of `W`. -/
theorem isFactorInf_iff_exists_prefix {u : List α} {W : ℕ → α} :
    IsFactorInf u W ↔ ∃ n : ℕ, IsFactor u (prefixOf W n) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + u.length, ?_⟩
    rw [isFactor_iff_exists_idx]
    refine ⟨i, by simp, ?_⟩
    intro j hj
    simp [hi j hj]
  · rintro ⟨n, hn⟩
    rw [isFactor_iff_exists_idx] at hn
    rcases hn with ⟨i, hi, hget⟩
    refine ⟨i, ?_⟩
    intro j hj
    have hlt : i + j < (prefixOf W n).length := by
      simp only [prefixOf_length] at hi ⊢
      omega
    have hg := hget j hj
    simpa [prefixOf_getElem] using hg

theorem isFactorInf_of_prefix {u : List α} {W : ℕ → α} {n : ℕ}
    (h : IsFactor u (prefixOf W n)) : IsFactorInf u W :=
  isFactorInf_iff_exists_prefix.mpr ⟨n, h⟩

theorem isFactorInf_map (g : α → β) {u : List α} {W : ℕ → α} (h : IsFactorInf u W) :
    IsFactorInf (u.map g) (fun k => g (W k)) := by
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  intro j hj
  simp only [List.length_map] at hj
  simp [hi j hj]

end Words

section Digraphs

/-- A loopless directed graph on vertex type `V`. In Ochem & Rosenfeld (2021),
each arc `u → v` corresponds to the XYX-formula fragment `V_u V_v V_u`, and
looplessness excludes self-loops `V_u V_u V_u` (cubes). -/
structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

/-- A digraph homomorphism `H → G` mapping every arc of `H` to an arc of `G`. -/
structure DigraphHom {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toFun : V₁ → V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toFun u) (toFun v)

/-- A vertex-bijective subgraph embedding `H ↪ G` (relabelling vertices by an equivalence
`σ : V₁ ≃ V₂` so that every arc of `H` maps to an arc of `G`). -/
structure DigraphEmb {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toEquiv : V₁ ≃ V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toEquiv u) (toEquiv v)

/-- A digraph isomorphism `H ≃ G`. -/
structure DigraphIso {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toEquiv : V₁ ≃ V₂
  map_adj_iff : ∀ {u v : V₁}, G.adj (toEquiv u) (toEquiv v) ↔ H.adj u v

def DigraphEmb.toHom {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (e : DigraphEmb H G) : DigraphHom H G where
  toFun := e.toEquiv
  map_adj := e.map_adj

def DigraphHom.comp {V₁ V₂ V₃ : Type*}
    {G₁ : LooplessDigraph V₁} {G₂ : LooplessDigraph V₂} {G₃ : LooplessDigraph V₃}
    (g : DigraphHom G₂ G₃) (f : DigraphHom G₁ G₂) : DigraphHom G₁ G₃ where
  toFun v := g.toFun (f.toFun v)
  map_adj h := g.map_adj (f.map_adj h)

def DigraphIso.toHom {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (e : DigraphIso H G) : DigraphHom H G where
  toFun := e.toEquiv
  map_adj h := e.map_adj_iff.mpr h

def DigraphIso.symm {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (e : DigraphIso H G) : DigraphIso G H where
  toEquiv := e.toEquiv.symm
  map_adj_iff {u v} := by
    have h := e.map_adj_iff (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
    simpa using h.symm

/-- Exact Ochem–Rosenfeld XYX-formula occurrence in a finite word `w`:
there exists an assignment `h : V → List α` of non-empty words to vertices (distinct
vertices may receive the same word) such that `h u ++ h v ++ h u` is a contiguous
factor of `w` for every arc `u → v` of `G`. -/
def OccursDigraph {V α : Type*} (G : LooplessDigraph V) (w : List α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactor (h u ++ h v ++ h u) w

/-- Exact Ochem–Rosenfeld XYX-formula occurrence in an infinite word `W : ℕ → α`. -/
def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

/-- A finite word `w` avoids the XYX-formula of `G`. -/
def AvoidsDigraph {V α : Type*} (G : LooplessDigraph V) (w : List α) : Prop :=
  ¬ OccursDigraph G w

/-- An infinite word `W` avoids the XYX-formula of `G`. -/
def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

/-- The XYX-formula of `G` is **2-avoidable** iff some infinite binary word avoids it. -/
def Avoidable2 {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf G W

/-! ### Fundamental structural properties -/

theorem occursDigraph_of_isFactor {V α : Type*} {G : LooplessDigraph V} {w₁ w₂ : List α}
    (hocc : OccursDigraph G w₁) (hfac : IsFactor w₁ w₂) : OccursDigraph G w₂ := by
  rcases hocc with ⟨h, hne, hadj⟩
  exact ⟨h, hne, fun u v huv => isFactor_trans (hadj u v huv) hfac⟩

theorem occursDigraph_of_prefix {V α : Type*} {G : LooplessDigraph V} {w₁ w₂ : List α}
    (hocc : OccursDigraph G w₁) (hp : w₁ <+: w₂) : OccursDigraph G w₂ :=
  occursDigraph_of_isFactor hocc (isFactor_of_prefix (isFactor_refl w₁) hp)

theorem occursDigraphInf_of_prefix {V α : Type*} {G : LooplessDigraph V} {W : ℕ → α} {n : ℕ}
    (hocc : OccursDigraph G (prefixOf W n)) : OccursDigraphInf G W := by
  rcases hocc with ⟨h, hne, hadj⟩
  exact ⟨h, hne, fun u v huv => isFactorInf_of_prefix (hadj u v huv)⟩

theorem not_avoidable2_of_forall_len {V : Type*} {G : LooplessDigraph V} (N : ℕ)
    (hN : ∀ w : List Bool, w.length = N → OccursDigraph G w) : ¬ Avoidable2 G := by
  rintro ⟨W, hW⟩
  exact hW (occursDigraphInf_of_prefix (hN (prefixOf W N) (prefixOf_length W N)))

/-- Any alphabet map carries occurrences to occurrences. -/
theorem occursDigraph_map {V α β : Type*} (g : α → β) {G : LooplessDigraph V} {w : List α}
    (hocc : OccursDigraph G w) : OccursDigraph G (w.map g) := by
  rcases hocc with ⟨h, hne, hadj⟩
  refine ⟨fun v => (h v).map g, ?_, ?_⟩
  · intro v
    exact mt List.map_eq_nil_iff.mp (hne v)
  · intro u v huv
    have hf := isFactor_map g (hadj u v huv)
    simpa [List.map_append] using hf

theorem occursDigraphInf_map {V α β : Type*} (g : α → β) {G : LooplessDigraph V} {W : ℕ → α}
    (hocc : OccursDigraphInf G W) : OccursDigraphInf G (fun k => g (W k)) := by
  rcases hocc with ⟨h, hne, hadj⟩
  refine ⟨fun v => (h v).map g, ?_, ?_⟩
  · intro v
    exact mt List.map_eq_nil_iff.mp (hne v)
  · intro u v huv
    have hf := isFactorInf_map g (hadj u v huv)
    simpa [List.map_append] using hf

/-- Bit-flip (`Bool.not`) invariance for finite binary words. -/
theorem occursDigraph_map_not_iff {V : Type*} {G : LooplessDigraph V} (w : List Bool) :
    OccursDigraph G (w.map Bool.not) ↔ OccursDigraph G w := by
  constructor
  · intro h
    have h2 := occursDigraph_map Bool.not h
    have hinv : (w.map Bool.not).map Bool.not = w := by
      simp [List.map_map, Function.comp_def]
    rwa [hinv] at h2
  · exact occursDigraph_map Bool.not

/-- A cube `u ++ u ++ u` (with `u ≠ []`) yields an occurrence of EVERY digraph `G`
by assigning `h v := u` for all vertices `v`. Thus every avoiding word is cube-free. -/
theorem occursDigraph_of_cube {V α : Type*} (G : LooplessDigraph V) {u w : List α}
    (hne : u ≠ []) (hc : IsFactor (u ++ u ++ u) w) : OccursDigraph G w :=
  ⟨fun _ => u, fun _ => hne, fun _ _ _ => hc⟩

theorem occursDigraphInf_of_cube {V α : Type*} (G : LooplessDigraph V) {u : List α}
    {W : ℕ → α} (hne : u ≠ []) (hc : IsFactorInf (u ++ u ++ u) W) : OccursDigraphInf G W :=
  ⟨fun _ => u, fun _ => hne, fun _ _ _ => hc⟩

/-! ### Monotonicity / Homomorphism Theorems (Ochem–Rosenfeld Lemma 18) -/

/-- If `φ : H → G` is a digraph homomorphism, then any occurrence of `G` in `w`
pulls back to an occurrence of `H` in `w`. -/
theorem occurs_of_hom {V₁ V₂ α : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (φ : DigraphHom H G) {w : List α} (hocc : OccursDigraph G w) : OccursDigraph H w := by
  rcases hocc with ⟨h, hne, hadj⟩
  exact ⟨fun v => h (φ.toFun v), fun v => hne (φ.toFun v),
    fun u v huv => hadj (φ.toFun u) (φ.toFun v) (φ.map_adj huv)⟩

/-- Infinite-word version of homomorphism pullback. -/
theorem occursInf_of_hom {V₁ V₂ α : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (φ : DigraphHom H G) {W : ℕ → α} (hocc : OccursDigraphInf G W) : OccursDigraphInf H W := by
  rcases hocc with ⟨h, hne, hadj⟩
  exact ⟨fun v => h (φ.toFun v), fun v => hne (φ.toFun v),
    fun u v huv => hadj (φ.toFun u) (φ.toFun v) (φ.map_adj huv)⟩

/-- Avoidance pushes forward along digraph homomorphisms. -/
theorem avoidsInf_of_hom {V₁ V₂ α : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (φ : DigraphHom H G) {W : ℕ → α} (hav : AvoidsDigraphInf H W) : AvoidsDigraphInf G W :=
  fun hocc => hav (occursInf_of_hom φ hocc)

/-- 2-avoidability pushes forward along digraph homomorphisms (Ochem–Rosenfeld Lemma 18). -/
theorem avoidable2_of_hom {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (φ : DigraphHom H G) (hH : Avoidable2 H) : Avoidable2 G := by
  rcases hH with ⟨W, hW⟩
  exact ⟨W, avoidsInf_of_hom φ hW⟩

/-- Special case: spanning subgraph inclusion pushes 2-avoidability upward. -/
theorem avoidable2_of_subgraph {V : Type*} {H G : LooplessDigraph V}
    (hsub : ∀ u v, H.adj u v → G.adj u v) (hH : Avoidable2 H) : Avoidable2 G :=
  avoidable2_of_hom ⟨id, fun huv => hsub _ _ huv⟩ hH

/-- Special case: vertex-bijective subgraph embedding pushes 2-avoidability upward. -/
theorem avoidable2_of_emb {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (e : DigraphEmb H G) (hH : Avoidable2 H) : Avoidable2 G :=
  avoidable2_of_hom e.toHom hH

/-- Isomorphic loopless digraphs have equivalent 2-avoidability. -/
theorem avoidable2_iff_of_iso {V₁ V₂ : Type*} {H : LooplessDigraph V₁} {G : LooplessDigraph V₂}
    (e : DigraphIso H G) : Avoidable2 H ↔ Avoidable2 G :=
  ⟨avoidable2_of_hom e.toHom, avoidable2_of_hom e.symm.toHom⟩

/-! ### Standard Tournaments: Transitive Tournaments `TT k` and Cyclic Triangle `C3` -/

/-- The transitive tournament `TT k` on `Fin k`, with arcs `i → j` iff `i < j`. -/
def TT (k : ℕ) : LooplessDigraph (Fin k) where
  adj i j := i.val < j.val
  loopless v := Nat.lt_irrefl v.val

/-- The cyclic 3-tournament `C3` on `Fin 3`, with arcs `0 → 1 → 2 → 0`. -/
def C3 : LooplessDigraph (Fin 3) where
  adj i j := (i.val + 1) % 3 = j.val
  loopless
    | ⟨0, _⟩ => fun h => Nat.succ_ne_zero 0 ((Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ 1))).symm.trans h)
    | ⟨1, _⟩ => fun h => Nat.succ_ne_zero 0 (Nat.succ.inj ((Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))).symm.trans h))
    | ⟨2, _⟩ => fun h => (Nat.succ_ne_zero 1).symm ((Nat.mod_self 3).symm.trans h)

/-- Canonical inclusion homomorphism `TT m → TT n` for `m ≤ n`. -/
def ttHomOfLe {m n : ℕ} (h : m ≤ n) : DigraphHom (TT m) (TT n) where
  toFun i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  map_adj huv := huv

/-- Upward lift for transitive tournaments: if `TT 5` is 2-avoidable, then `TT k` is
2-avoidable for every `k ≥ 5`. -/
theorem tt_k_avoidable2_of_tt5 (h5 : Avoidable2 (TT 5)) :
    ∀ k : ℕ, 5 ≤ k → Avoidable2 (TT k) :=
  fun _ hk => avoidable2_of_hom (ttHomOfLe hk) h5

/-- Downward contrapositive for transitive tournaments: if `TT n` is not 2-avoidable
and `m ≤ n`, then `TT m` is not 2-avoidable. -/
theorem tt_not_avoidable2_of_le {m n : ℕ} (h : m ≤ n) (hn : ¬ Avoidable2 (TT n)) :
    ¬ Avoidable2 (TT m) :=
  fun hm => hn (avoidable2_of_hom (ttHomOfLe h) hm)

end Digraphs

end XYXAvoid
