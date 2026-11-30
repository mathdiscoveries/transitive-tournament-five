/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.B5IET
public import XYXAvoid.TT5Check
public import XYXAvoid.CertB5SqFree
public import XYXAvoid.CertB5SSols

import Mathlib.Tactic

@[expose] public section

namespace XYXAvoid

/-!
# Soundness of `fB5` Decoders, `b5_squarefree`, and Zero-CritExp Exact `S`-Solver

This module proves unconditionally in Lean 4's pure kernel (`0 sorry`, `0 native_decide`):
1. Bridge equalities `fB5C = fB5`, `tauC = tau`, `applyC = applyMorph`, plus `NatBST`
   completeness (`exists_of_bstMatchesList`, `NatBST.lookup_mem_keys`) and bit-packing
   injectivity (`packB5_injective`, `packBin_injective`, `shift_or_inj`, tuple packers).
2. Generic completeness of `exactDecAux`, `lcovAux`, `rcovAux`, `genFacsB5`, and `shortsB5`.
3. Modular `fB5`-block desubstitution steps (`b5_lcov_step`, `b5_rcov_step`, `b5_fdec_step`).
4. **Cert B1 → `b5_squarefree`**: every non-empty factor `u` of `b5` satisfies
   `¬ IsFactorInf (u ++ u) b5`, yielding unconditional `cyl_dist_lt_abs_lambda` and
   `b5_uvu_opposite_signs`.
5. **Cert B2 → `getSSols_complete`**: exact completeness of the 998-state LFP `S`-solver
   for all `X ++ m ++ X` (`1 ≤ |m| ≤ 11`) in `b5`, eliminating `CriticalExponent.lean`.
-/

/-! ### Section 1: Morphism Bridges, `NatBST` Completeness, and Bit-Packing Injectivity -/

theorem fB5C_eq_fB5 : fB5C = fB5 := by
  funext a; fin_cases a <;> rfl

theorem tauC_eq_tau : tauC = tau := by
  funext a; fin_cases a <;> rfl

@[simp] theorem applyC_eq_applyMorph {α β : Type} (f : α → List β) (w : List α) :
    applyC f w = applyMorph f w := rfl

theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : Nat}
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

theorem getElem_idx_eq {α : Type*} {l : List α} {i j : Nat} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

theorem NatBST.lookup_mem_keys {α : Type} :
    ∀ (t : NatBST α) {k : Nat} {v : α}, t.lookup k = some v → k ∈ t.keys
  | .leaf, _, _, h => by simp [NatBST.lookup] at h
  | .node k0 v0 l r, k, v, h => by
    unfold NatBST.lookup at h
    unfold NatBST.keys
    split at h
    · rename_i heq
      have hkeq : k = k0 := beq_iff_eq.mp heq
      subst hkeq; exact List.mem_cons_self
    · split at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (lookup_mem_keys l h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (lookup_mem_keys r h))

theorem mem_bstToListAcc_of_mem_acc {α : Type} :
    ∀ (t : NatBST α) {acc : List (Nat × α)} {p : Nat × α},
      p ∈ acc → p ∈ bstToListAcc t acc
  | .leaf, _, _, hp => hp
  | .node _ _ l r, _, _, hp =>
    mem_bstToListAcc_of_mem_acc l (List.mem_cons_of_mem _ (mem_bstToListAcc_of_mem_acc r hp))

theorem lookup_mem_bstToListAcc {α : Type} :
    ∀ (t : NatBST α) (acc : List (Nat × α)) {k : Nat} {v : α},
      t.lookup k = some v → (k, v) ∈ bstToListAcc t acc
  | .leaf, _, _, _, h => by simp [NatBST.lookup] at h
  | .node k0 v0 l r, acc, k, v, h => by
    unfold NatBST.lookup at h
    unfold bstToListAcc
    split at h
    · rename_i heq
      have hkeq : k = k0 := beq_iff_eq.mp heq
      have hveq : v = v0 := (Option.some.inj h).symm
      subst hkeq; subst hveq
      exact mem_bstToListAcc_of_mem_acc l List.mem_cons_self
    · split at h
      · exact lookup_mem_bstToListAcc l _ h
      · exact mem_bstToListAcc_of_mem_acc l (List.mem_cons_of_mem _ (lookup_mem_bstToListAcc r acc h))

theorem exists_of_bstMatchesList {α β : Type} [BEq α] [LawfulBEq α]
    {t : NatBST α} {keyOf : β → Nat} {valOf : β → α} {xs : List β}
    (hm : bstMatchesList t keyOf valOf xs = true) {k : Nat} {v : α}
    (hl : t.lookup k = some v) :
    ∃ x ∈ xs, keyOf x = k ∧ valOf x = v := by
  have heq : bstToListAcc t [] = xs.map (fun x => (keyOf x, valOf x)) := beq_iff_eq.mp hm
  have hmem : (k, v) ∈ xs.map (fun x => (keyOf x, valOf x)) := by
    rw [← heq]; exact lookup_mem_bstToListAcc t [] hl
  rcases List.mem_map.mp hmem with ⟨x, hx, hpair⟩
  have hk : keyOf x = k := congrArg Prod.fst hpair
  have hv : valOf x = v := congrArg Prod.snd hpair
  exact ⟨x, hx, hk, hv⟩

theorem testBit_lt_pow_false {n k j : Nat} (hn : n < 2 ^ k) (hj : k ≤ j) :
    n.testBit j = false := by
  have hlt : n < 2 ^ j := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hj)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem shift_or_inj {s a1 a2 b1 b2 : Nat} (hb1 : b1 < 2 ^ s) (hb2 : b2 < 2 ^ s)
    (h : ((a1 <<< s) ||| b1) = ((a2 <<< s) ||| b2)) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit (i + s)) h
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le] at hi
    have hle : s ≤ i + s := by omega
    rw [testBit_lt_pow_false hb1 hle, testBit_lt_pow_false hb2 hle] at hi
    simpa [hle, Nat.add_sub_cancel] using hi
  · apply Nat.eq_of_testBit_eq; intro i
    by_cases hlt : i < s
    · have hi := congrArg (fun x => x.testBit i) h
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le] at hi
      have hnot : ¬ (s ≤ i) := by omega
      simpa [hnot] using hi
    · rw [testBit_lt_pow_false hb1 (by omega), testBit_lt_pow_false hb2 (by omega)]

theorem shift_or_lt {s a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ s) :
    ((a <<< s) ||| b) < 2 ^ (k + s) := by
  have ha' : a <<< s < 2 ^ (k + s) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s)
  have hb' : b < 2 ^ (k + s) :=
    lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.or_lt_two_pow ha' hb'

theorem packB5Aux_append (acc : Nat) (u v : List (Fin 5)) :
    packB5Aux acc (u ++ v) = packB5Aux (packB5Aux acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons a rest ih => simp [packB5Aux, ih]

theorem packB5_append_singleton (w : List (Fin 5)) (a : Fin 5) :
    packB5 (w ++ [a]) = (packB5 w <<< 3) ||| (a.val + 1) := by
  simp [packB5, packB5Aux_append, packB5Aux]

theorem packB5Aux_lt (w : List (Fin 5)) :
    ∀ {acc k : Nat}, acc < 2 ^ k → packB5Aux acc w < 2 ^ (k + 3 * w.length) := by
  induction w with
  | nil => intro acc k h; simpa [packB5Aux] using h
  | cons a rest ih =>
    intro acc k h
    have hd : a.val + 1 < 2 ^ 3 := by have := a.isLt; omega
    have hstep := shift_or_lt h hd
    have hrec := ih hstep
    have hring : k + 3 + 3 * rest.length = k + 3 * (a :: rest).length := by simp; omega
    rw [hring] at hrec; exact hrec

theorem packB5_lt (w : List (Fin 5)) : packB5 w < 2 ^ (3 * w.length) := by
  simpa [packB5] using packB5Aux_lt w (k := 0) (by decide : (0 : Nat) < 2 ^ 0)

theorem packB5_lt_of_le {w : List (Fin 5)} {m : Nat} (hm : w.length ≤ m) :
    packB5 w < 2 ^ (3 * m) :=
  lt_of_lt_of_le (packB5_lt w) (Nat.pow_le_pow_right (by omega) (by omega))

theorem packB5_injective : Function.Injective packB5 := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v h
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v' b _ =>
      rw [packB5_append_singleton] at h
      have hz : ((0 <<< 3) ||| 0) = ((packB5 v' <<< 3) ||| (b.val + 1)) := by simpa [packB5, packB5Aux] using h
      have hb := (shift_or_inj (s := 3) (by decide) (by have := b.isLt; omega) hz).2
      omega
  | append_singleton u' a ih =>
    intro v h
    induction v using List.reverseRecOn with
    | nil =>
      rw [packB5_append_singleton] at h
      have hz : ((packB5 u' <<< 3) ||| (a.val + 1)) = ((0 <<< 3) ||| 0) := by simp [packB5, packB5Aux] at h
      have ha := (shift_or_inj (s := 3) (by have := a.isLt; omega) (by decide) hz).2
      omega
    | append_singleton v' b _ =>
      rw [packB5_append_singleton, packB5_append_singleton] at h
      rcases shift_or_inj (s := 3) (by have := a.isLt; omega) (by have := b.isLt; omega) h with ⟨hpre, hval⟩
      have hab : a = b := Fin.ext (by omega)
      rw [ih hpre, hab]

theorem packBinAux_append (acc : Nat) (u v : List Bool) :
    packBinAux acc (u ++ v) = packBinAux (packBinAux acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons b rest ih => simp [packBinAux, ih]

theorem packBin_append_singleton (w : List Bool) (b : Bool) :
    packBin (w ++ [b]) = (packBin w <<< 1) ||| (if b then 1 else 0) := by
  simp [packBin, packBinAux_append, packBinAux]

theorem packBinAux_pos (w : List Bool) : ∀ {acc : Nat}, 0 < acc → 0 < packBinAux acc w := by
  induction w with
  | nil => intro acc h; exact h
  | cons b rest ih =>
    intro acc h
    apply ih
    refine Nat.pos_of_ne_zero (fun hz => ?_)
    have h0 : ((acc <<< 1) ||| (if b then 1 else 0)) = ((0 <<< 1) ||| 0) := by simpa using hz
    have ha := (shift_or_inj (s := 1) (by cases b <;> decide) (by decide) h0).1
    omega

theorem packBin_pos (w : List Bool) : 0 < packBin w :=
  packBinAux_pos w (by decide)

theorem packBinAux_lt (w : List Bool) :
    ∀ {acc k : Nat}, acc < 2 ^ k → packBinAux acc w < 2 ^ (k + w.length) := by
  induction w with
  | nil => intro acc k h; simpa [packBinAux] using h
  | cons b rest ih =>
    intro acc k h
    have hd : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
    have hrec := ih (shift_or_lt h hd)
    have hring : k + 1 + rest.length = k + (b :: rest).length := by simp; omega
    rw [hring] at hrec; exact hrec

theorem packBin_lt (w : List Bool) : packBin w < 2 ^ (w.length + 1) := by
  have h := packBinAux_lt w (k := 1) (by decide : (1 : Nat) < 2 ^ 1)
  simpa [packBin, Nat.add_comm] using h

theorem packBin_injective : Function.Injective packBin := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v h
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v' b _ =>
      rw [packBin_append_singleton] at h
      have hz : ((0 <<< 1) ||| 1) = ((packBin v' <<< 1) ||| (if b then 1 else 0)) := by
        simpa [packBin, packBinAux] using h
      have hv := (shift_or_inj (s := 1) (by decide) (by cases b <;> decide) hz).1
      have hpos := packBin_pos v'
      omega
  | append_singleton u' a ih =>
    intro v h
    induction v using List.reverseRecOn with
    | nil =>
      rw [packBin_append_singleton] at h
      have hz : ((packBin u' <<< 1) ||| (if a then 1 else 0)) = ((0 <<< 1) ||| 1) := by
        simpa [packBin, packBinAux] using h
      have hu := (shift_or_inj (s := 1) (by cases a <;> decide) (by decide) hz).1
      have hpos := packBin_pos u'
      omega
    | append_singleton v' b _ =>
      rw [packBin_append_singleton, packBin_append_singleton] at h
      rcases shift_or_inj (s := 1) (by cases a <;> decide) (by cases b <;> decide) h with ⟨hpre, hb⟩
      have hab : a = b := by cases a <;> cases b <;> simp at hb <;> rfl
      rw [ih hpre, hab]

theorem packSqState_inj {l1 m1 r1 l2 m2 r2 : List (Fin 5)}
    (hm1 : m1.length ≤ 3) (hr1 : r1.length ≤ 1)
    (hm2 : m2.length ≤ 3) (hr2 : r2.length ≤ 1)
    (h : packSqState l1 m1 r1 = packSqState l2 m2 r2) :
    l1 = l2 ∧ m1 = m2 ∧ r1 = r2 := by
  unfold packSqState at h
  have h1 := shift_or_inj (s := 6)
    (lt_of_lt_of_le (packB5_lt_of_le hr1) (by decide))
    (lt_of_lt_of_le (packB5_lt_of_le hr2) (by decide))
    (by
      have hrw : ∀ a b c : Nat, ((a <<< 15) ||| (b <<< 6) ||| c) = (((a <<< 9) ||| b) <<< 6) ||| c := by
        intro a b c; apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
        by_cases hi6 : 6 ≤ i
        · by_cases hi15 : 15 ≤ i
          · have h9 : 9 ≤ i - 6 := by omega
            have hsub : i - 6 - 9 = i - 15 := by omega
            simp [hi6, hi15, h9, hsub]
          · have h9 : ¬ (9 ≤ i - 6) := by omega
            simp [hi6, hi15, h9]
        · have hi15 : ¬ (15 ≤ i) := by omega
          simp [hi6, hi15]
      rwa [hrw, hrw] at h)
  have h2 := shift_or_inj (s := 9) (packB5_lt_of_le hm1) (packB5_lt_of_le hm2) h1.1
  exact ⟨packB5_injective h2.1, packB5_injective h2.2, packB5_injective h1.2⟩

theorem packSState_inj {l1 m1 r1 l2 m2 r2 : List (Fin 5)}
    (hm1 : m1.length ≤ 11) (hr1 : r1.length ≤ 3)
    (hm2 : m2.length ≤ 11) (hr2 : r2.length ≤ 3)
    (h : packSState l1 m1 r1 = packSState l2 m2 r2) :
    l1 = l2 ∧ m1 = m2 ∧ r1 = r2 := by
  unfold packSState at h
  have hrw : ∀ a b c : Nat, ((a <<< 42) ||| (b <<< 9) ||| c) = (((a <<< 33) ||| b) <<< 9) ||| c := by
    intro a b c; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    by_cases hi9 : 9 ≤ i
    · by_cases hi42 : 42 ≤ i
      · have h33 : 33 ≤ i - 9 := by omega
        have hsub : i - 9 - 33 = i - 42 := by omega
        simp [hi9, hi42, h33, hsub]
      · have h33 : ¬ (33 ≤ i - 9) := by omega
        simp [hi9, hi42, h33]
    · have hi42 : ¬ (42 ≤ i) := by omega
      simp [hi9, hi42]
  rw [hrw, hrw] at h
  have h1 := shift_or_inj (s := 9) (packB5_lt_of_le hr1) (packB5_lt_of_le hr2) h
  have h2 := shift_or_inj (s := 33) (packB5_lt_of_le hm1) (packB5_lt_of_le hm2) h1.1
  exact ⟨packB5_injective h2.1, packB5_injective h2.2, packB5_injective h1.2⟩

/-! ### Section 2: Completeness of `exactDecAux`, `lcovAux`, `rcovAux`, `genFacsB5`, `shortsB5` -/

theorem stripPrefix?_eq_some_iff {α : Type} [BEq α] [LawfulBEq α] (p xs r : List α) :
    stripPrefix? p xs = some r ↔ xs = p ++ r := by
  induction p generalizing xs with
  | nil => simp [stripPrefix?]
  | cons a ps ih =>
    cases xs with
    | nil => simp [stripPrefix?]
    | cons b ys =>
      simp only [stripPrefix?, List.cons_append]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · have hbeq : (a == b) = false := beq_false_of_ne hab
        simp [hbeq, Ne.symm hab]

theorem stripSuffix?_eq_some_iff {α : Type} [BEq α] [LawfulBEq α] (s xs r : List α) :
    stripSuffix? s xs = some r ↔ xs = r ++ s := by
  unfold stripSuffix?
  constructor
  · intro h
    by_cases hlen : xs.length < s.length
    · simp [hlen] at h
    · simp only [hlen, ↓reduceIte] at h
      by_cases heq : xs.drop (xs.length - s.length) == s
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        have hdrop : xs.drop (xs.length - s.length) = s := beq_iff_eq.mp heq
        conv_rhs => rw [← h]
        conv_rhs => rhs; rw [← hdrop]
        exact (List.take_append_drop _ _).symm
      · simp [heq] at h
  · rintro rfl
    simp

theorem allFin5_mem (a : Fin 5) : a ∈ allFin5 := by
  fin_cases a <;> decide

theorem exactDecAux_complete {α : Type} [BEq α] [LawfulBEq α] (g : Fin 5 → List α)
    (hne : ∀ a, g a ≠ []) :
    ∀ (fuel : Nat) (w acc : List (Fin 5)),
      (applyMorph g w).length ≤ fuel →
      IsFactorInf (acc ++ w) b5 →
      acc ++ w ∈ exactDecAux g fuel (applyMorph g w) acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro w acc hle _
    cases w with
    | nil => simp [exactDecAux]
    | cons a t =>
      have hpos : 0 < (g a).length := List.length_pos_of_ne_nil (hne a)
      simp only [applyMorph_cons, List.length_append] at hle
      omega
  | succ fuel ih =>
    intro w acc hle hfac
    cases w with
    | nil => simp [exactDecAux]
    | cons a t =>
      have hpos : 0 < (g a).length := List.length_pos_of_ne_nil (hne a)
      have hne_rem : applyMorph g (a :: t) ≠ [] := applyMorph_ne_nil g hne (by simp)
      cases hrem : applyMorph g (a :: t) with
      | nil => exact absurd hrem hne_rem
      | cons b bs =>
        unfold exactDecAux
        rw [List.mem_flatMap]
        refine ⟨a, allFin5_mem a, ?_⟩
        have hsp : stripPrefix? (g a) (b :: bs) = some (applyMorph g t) := by
          rw [← hrem, stripPrefix?_eq_some_iff]; rfl
        rw [hsp]
        have hfac_pre : IsFactorInf (acc ++ [a]) b5 := by
          rcases hfac with ⟨p, hp⟩
          refine ⟨p, fun j hj => ?_⟩
          have h := hp j (by simp at hj ⊢; omega)
          have hl : (acc ++ a :: t) = (acc ++ [a]) ++ t := by simp
          rw [getElem_eq_of_eq hl, List.getElem_append_left hj] at h; exact h
        have hne_cyl : cylNonEmpty (acc ++ [a]) = true := isFactorInf_b5_cylNonEmpty hfac_pre
        simp only [hne_cyl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hle' : (applyMorph g t).length ≤ fuel := by
          simp only [applyMorph_cons, List.length_append] at hle; omega
        have hfac' : IsFactorInf ((acc ++ [a]) ++ t) b5 := by simpa [List.append_assoc] using hfac
        simpa [List.append_assoc] using ih t (acc ++ [a]) hle' hfac'

theorem fdec_complete {w : List (Fin 5)} (h : IsFactorInf w b5) :
    w ∈ fdec (applyMorph fB5 w) := by
  unfold fdec; rw [fB5C_eq_fB5]
  simpa using exactDecAux_complete fB5 fB5_nonempty (applyMorph fB5 w).length w [] (le_refl _) (by simpa using h)

theorem tauDec_complete {w : List (Fin 5)} (h : IsFactorInf w b5) :
    w ∈ tauDec (applyMorph tau w) := by
  unfold tauDec; rw [tauC_eq_tau]
  simpa using exactDecAux_complete tau tau_nonempty (applyMorph tau w).length w [] (le_refl _) (by simpa using h)

/-- Minimal-cover completeness for `lcovAux`: if `e <:+ applyMorph g u` and `u ++ acc` is a factor
of `b5`, there exists a suffix `l <:+ u` with `l ++ acc ∈ lcovAux g fuel e acc`. -/
theorem lcovAux_complete {α : Type} [BEq α] [LawfulBEq α] (g : Fin 5 → List α)
    (hne : ∀ a, g a ≠ []) :
    ∀ (fuel : Nat) (e : List α) (u acc : List (Fin 5)),
      e.length ≤ fuel →
      e <:+ applyMorph g u →
      IsFactorInf (u ++ acc) b5 →
      ∃ l : List (Fin 5), l <:+ u ∧ l ++ acc ∈ lcovAux g fuel e acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro e u acc hle _ _
    cases e with
    | nil => exact ⟨[], List.nil_suffix, by simp [lcovAux]⟩
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro e u acc hle hsuf hfac
    cases e with
    | nil => exact ⟨[], List.nil_suffix, by simp [lcovAux]⟩
    | cons b bs =>
      have hene : b :: bs ≠ [] := List.cons_ne_nil _ _
      induction u using List.reverseRecOn with
      | nil =>
        rcases hsuf with ⟨p, hp⟩
        simp only [applyMorph_nil] at hp
        exact absurd (List.append_eq_nil_iff.mp hp).2 hene
      | append_singleton u' a _ =>
        have hcyl_a : cylNonEmpty (a :: acc) = true := by
          apply isFactorInf_b5_cylNonEmpty
          rcases hfac with ⟨p, hp⟩
          refine ⟨p + u'.length, fun j hj => ?_⟩
          have h := hp (u'.length + j) (by simp at hj ⊢; omega)
          have hrew : (u' ++ [a]) ++ acc = u' ++ (a :: acc) := by simp
          rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega)] at h
          simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
        rw [applyMorph_append, applyMorph_singleton] at hsuf
        rcases hsuf with ⟨pref, hpref⟩
        by_cases hlen : (b :: bs).length ≤ (g a).length
        · -- e is a suffix of g a!
          have hsuf_ga : (b :: bs) <:+ g a := by
            have hdrop : (pref ++ b :: bs).drop ((pref ++ b :: bs).length - (b :: bs).length) = b :: bs := by simp
            have hlen_eq := congrArg List.length hpref
            simp only [List.length_append] at hlen_eq
            refine ⟨(g a).take ((g a).length - (b :: bs).length), ?_⟩
            have h1 : (applyMorph g u' ++ g a).drop ((applyMorph g u' ++ g a).length - (b :: bs).length) =
                (g a).drop ((g a).length - (b :: bs).length) := by
              have hge : (applyMorph g u').length ≤ (applyMorph g u' ++ g a).length - (b :: bs).length := by
                simp only [List.length_append]; omega
              have hsub : (applyMorph g u' ++ g a).length - (b :: bs).length - (applyMorph g u').length =
                  (g a).length - (b :: bs).length := by simp only [List.length_append]; omega
              rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, hsub]
            rw [← hpref] at h1
            have h2 : (g a).drop ((g a).length - (b :: bs).length) = b :: bs := h1.symm.trans hdrop
            conv_lhs => rhs; rw [← h2]
            exact List.take_append_drop _ _
          refine ⟨[a], ⟨u', rfl⟩, ?_⟩
          unfold lcovAux
          rw [List.mem_flatMap]
          refine ⟨a, allFin5_mem a, ?_⟩
          simp only [hcyl_a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen]
          rcases hsuf_ga with ⟨p0, hp0⟩
          have his : isSuffixOfB (b :: bs) (g a) = true := by
            unfold isSuffixOfB
            rw [(stripSuffix?_eq_some_iff (b :: bs) (g a) p0).mpr hp0.symm]; rfl
          simp [his]
        · -- |e| > |g a|, so g a is a suffix of e!
          have hgt : (g a).length < (b :: bs).length := by omega
          let k := (b :: bs).length - (g a).length
          let e' := (b :: bs).take k
          have hga_suf : (b :: bs) = e' ++ g a := by
            have hlen_eq := congrArg List.length hpref
            simp only [List.length_append] at hlen_eq
            have hdrop1 : (applyMorph g u' ++ g a).drop (applyMorph g u').length = g a := by simp
            have hdrop2 : (pref ++ b :: bs).drop (pref.length + k) = (b :: bs).drop k := by
              rw [List.drop_append]; simp
            have hidx : (applyMorph g u').length = pref.length + k := by omega
            rw [← hpref, hidx, hdrop2] at hdrop1
            rw [← hdrop1]; exact (List.take_append_drop k (b :: bs)).symm
          have he'_suf : e' <:+ applyMorph g u' := by
            refine ⟨pref, ?_⟩
            rw [hga_suf, ← List.append_assoc] at hpref
            exact List.append_cancel_right hpref
          have hga_pos : 0 < (g a).length := List.length_pos_of_ne_nil (hne a)
          have hle' : e'.length ≤ fuel := by
            have : e'.length = k := by simp [e', k]
            omega
          have hfac' : IsFactorInf (u' ++ (a :: acc)) b5 := by simpa [List.append_assoc] using hfac
          rcases ih e' u' (a :: acc) hle' he'_suf hfac' with ⟨l', hl'suf, hl'mem⟩
          refine ⟨l' ++ [a], ?_, ?_⟩
          · rcases hl'suf with ⟨p0, hp0⟩; exact ⟨p0, by rw [← List.append_assoc, hp0]⟩
          · unfold lcovAux
            rw [List.mem_flatMap]
            refine ⟨a, allFin5_mem a, ?_⟩
            have hsp : stripSuffix? (g a) (b :: bs) = some e' :=
              (stripSuffix?_eq_some_iff (g a) (b :: bs) e').mpr hga_suf
            simp only [hcyl_a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen, hsp]
            simpa [List.append_assoc] using hl'mem

/-- Minimal-cover completeness for `rcovAux`: if `e <+: applyMorph g u` and `acc ++ u` is a factor
of `b5`, there exists a prefix `r <+: u` with `acc ++ r ∈ rcovAux g fuel e acc`. -/
theorem rcovAux_complete {α : Type} [BEq α] [LawfulBEq α] (g : Fin 5 → List α)
    (hne : ∀ a, g a ≠ []) :
    ∀ (fuel : Nat) (e : List α) (u acc : List (Fin 5)),
      e.length ≤ fuel →
      e <+: applyMorph g u →
      IsFactorInf (acc ++ u) b5 →
      ∃ r : List (Fin 5), r <+: u ∧ acc ++ r ∈ rcovAux g fuel e acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro e u acc hle _ _
    cases e with
    | nil => exact ⟨[], List.nil_prefix, by simp [rcovAux]⟩
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro e u acc hle hpref hfac
    cases e with
    | nil => exact ⟨[], List.nil_prefix, by simp [rcovAux]⟩
    | cons b bs =>
      have hene : b :: bs ≠ [] := List.cons_ne_nil _ _
      cases u with
      | nil =>
        rcases hpref with ⟨s, hs⟩
        simp only [applyMorph_nil] at hs
        exact absurd (List.append_eq_nil_iff.mp hs).1 hene
      | cons a u' =>
        have hcyl_a : cylNonEmpty (acc ++ [a]) = true := by
          apply isFactorInf_b5_cylNonEmpty
          rcases hfac with ⟨p, hp⟩
          refine ⟨p, fun j hj => ?_⟩
          have h := hp j (by simp at hj ⊢; omega)
          have hrew : acc ++ (a :: u') = (acc ++ [a]) ++ u' := by simp
          rw [getElem_eq_of_eq hrew, List.getElem_append_left hj] at h; exact h
        rw [applyMorph_cons] at hpref
        rcases hpref with ⟨suf, hsuf⟩
        by_cases hlen : (b :: bs).length ≤ (g a).length
        · have hpref_ga : (b :: bs) <+: g a := by
            refine ⟨(g a).drop (b :: bs).length, ?_⟩
            have h1 : (g a ++ applyMorph g u').take (b :: bs).length = (g a).take (b :: bs).length := by
              rw [List.take_append_of_le_length hlen]
            have h2 : (b :: bs ++ suf).take (b :: bs).length = b :: bs := by simp
            rw [← hsuf, h2] at h1
            conv_lhs => lhs; rw [h1]
            exact List.take_append_drop _ _
          refine ⟨[a], ⟨u', rfl⟩, ?_⟩
          unfold rcovAux
          rw [List.mem_flatMap]
          refine ⟨a, allFin5_mem a, ?_⟩
          simp only [hcyl_a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen]
          rcases hpref_ga with ⟨s0, hs0⟩
          have his : isPrefixOfB (b :: bs) (g a) = true := by
            unfold isPrefixOfB
            rw [(stripPrefix?_eq_some_iff (b :: bs) (g a) s0).mpr hs0.symm]; rfl
          simp [his]
        · have hgt : (g a).length < (b :: bs).length := by omega
          let e' := (b :: bs).drop (g a).length
          have hga_pref : (b :: bs) = g a ++ e' := by
            have h1 : (b :: bs ++ suf).take (g a).length = (b :: bs).take (g a).length :=
              List.take_append_of_le_length (le_of_lt hgt)
            have h2 : (g a ++ applyMorph g u').take (g a).length = g a := by simp
            rw [hsuf, h2] at h1
            rw [h1]; exact (List.take_append_drop (g a).length (b :: bs)).symm
          have he'_pref : e' <+: applyMorph g u' := by
            refine ⟨suf, ?_⟩
            rw [hga_pref, List.append_assoc] at hsuf
            exact List.append_cancel_left hsuf
          have hga_pos : 0 < (g a).length := List.length_pos_of_ne_nil (hne a)
          have hle' : e'.length ≤ fuel := by
            have : e'.length = (b :: bs).length - (g a).length := by simp [e']
            omega
          have hfac' : IsFactorInf ((acc ++ [a]) ++ u') b5 := by simpa [List.append_assoc] using hfac
          rcases ih e' u' (acc ++ [a]) hle' he'_pref hfac' with ⟨r', hr'pref, hr'mem⟩
          refine ⟨a :: r', ?_, ?_⟩
          · rcases hr'pref with ⟨s0, hs0⟩; exact ⟨s0, by simp [hs0]⟩
          · unfold rcovAux
            rw [List.mem_flatMap]
            refine ⟨a, allFin5_mem a, ?_⟩
            have hsp : stripPrefix? (g a) (b :: bs) = some e' :=
              (stripPrefix?_eq_some_iff (g a) (b :: bs) e').mpr hga_pref
            simp only [hcyl_a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen, hsp]
            simpa [List.append_assoc] using hr'mem

private theorem genFacsB5Aux_complete {w : List (Fin 5)} (h : IsFactorInf w b5) :
    (w, (cyl w).1, (cyl w).2) ∈ genFacsB5Aux w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [genFacsB5Aux, cyl, cylAux, ZIv.fullJ]
  | append_singleton u c ih =>
    have hu : IsFactorInf u b5 := by
      rcases h with ⟨p, hp⟩
      exact ⟨p, fun j hj => by
        have h' := hp j (by simp; omega)
        rwa [List.getElem_append_left hj] at h'⟩
    have hmem_u := ih hu
    have hcyl_eq : cyl (u ++ [c]) =
        (⟨ZPhiS.maxB (cyl u).1.lo (ZPhiS.sub (ZPhiS.pLo c) (cyl u).2),
          ZPhiS.minB (cyl u).1.hi (ZPhiS.sub (ZPhiS.pHi c) (cyl u).2)⟩,
         ZPhiS.add (cyl u).2 (ZPhiS.lS c)) := by
      unfold cyl
      rw [cylAux_append]
      rfl
    have hlt : ZPhiS.ltB (cyl (u ++ [c])).1.lo (cyl (u ++ [c])).1.hi = true := by
      have hne := isFactorInf_b5_cyl_nonempty h
      unfold ZIv.isEmpty at hne
      simpa using hne
    rw [hcyl_eq] at hlt ⊢
    have hlen : (u ++ [c]).length = u.length + 1 := by simp
    rw [hlen]; unfold genFacsB5Aux genFacsB5Step
    rw [List.mem_flatMap]
    refine ⟨(u, (cyl u).1, (cyl u).2), hmem_u, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨c, allFin5_mem c, by simp [hlt]⟩

theorem genFacsB5_complete {w : List (Fin 5)} (h : IsFactorInf w b5) :
    w ∈ genFacsB5 w.length :=
  List.mem_map.mpr ⟨(w, (cyl w).1, (cyl w).2), genFacsB5Aux_complete h, rfl⟩

private theorem mem_genFacsB5RangeAux (k : ℕ) :
    ∀ (n : ℕ) (w : List (Fin 5)), n + 1 ≤ w.length → w.length ≤ n + k →
      IsFactorInf w b5 → w ∈ genFacsB5RangeAux k (genFacsB5Aux n) := by
  induction k with
  | zero => intro n w h1 h2; omega
  | succ k ih =>
    intro n w h1 h2 hfac
    unfold genFacsB5RangeAux
    rw [List.mem_append]
    by_cases heq : w.length = n + 1
    · left
      have hm := genFacsB5_complete hfac
      rw [heq] at hm; exact hm
    · right
      exact ih (n + 1) w (by omega) (by omega) hfac

theorem shortsB5_complete {w : List (Fin 5)} (h : IsFactorInf w b5)
    (h1 : 1 ≤ w.length) (h5 : w.length ≤ 5) : w ∈ shortsB5 :=
  mem_genFacsB5RangeAux 5 0 w (by omega) (by omega) h

theorem allM11_complete {w : List (Fin 5)} (h : IsFactorInf w b5)
    (h1 : 1 ≤ w.length) (h11 : w.length ≤ 11) : w ∈ allM11 :=
  mem_genFacsB5RangeAux 11 0 w (by omega) (by omega) h

/-! ### Section 3: Modular `fB5`-Block Desubstitution Steps -/

/-- Extract the exact `b5` factor `b5[p₁..p₂)` matching `[blockStart p₁, blockStart p₂)`. -/
theorem b5_fdec_step {mid : List (Fin 5)} {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂)
    (hlen : blockStart p₁ + mid.length = blockStart p₂)
    (hocc : ∀ j (hj : j < mid.length), b5 (blockStart p₁ + j) = mid[j]) :
    let m' := List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val))
    m' ∈ fdec mid ∧ m'.length = p₂ - p₁ ∧
      (∀ j (hj : j < m'.length), b5 (p₁ + j) = m'[j]) := by
  intro m'
  have hslice := b5_slice_eq_applyMorph hle
  have hmid_eq : mid = applyMorph fB5 m' := by
    rw [← hslice]
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_ofFn]
      exact (hocc j hj1).symm
  have hm'_fac : IsFactorInf m' b5 := ⟨p₁, fun j hj => by simp [m']⟩
  refine ⟨?_, by simp [m'], fun j hj => by simp [m']⟩
  rw [hmid_eq]; exact fdec_complete hm'_fac

/-- Left-context `fB5` cover step ending at `blockStart p₁`. -/
theorem b5_lcov_step {e : List (Fin 5)} {p₁ q₀ : ℕ}
    (hend : q₀ + e.length = blockStart p₁)
    (hocc : ∀ j (hj : j < e.length), b5 (q₀ + j) = e[j]) :
    ∃ nl ∈ flcov e, nl.length ≤ p₁ ∧
      ∀ j (hj : j < nl.length), b5 (p₁ - nl.length + j) = nl[j] := by
  have hsuf : e <:+ applyMorph fB5 (prefixOf b5 p₁) := by
    rw [← b5_prefix_blockStart p₁]
    refine ⟨prefixOf b5 q₀, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases hlt : i < q₀
      · rw [List.getElem_append_left (by simp [hlt]), prefixOf_getElem, prefixOf_getElem]
      · rw [List.getElem_append_right (by simp; omega), prefixOf_getElem]
        have hidx : q₀ + (i - q₀) = i := by omega
        have hi' : i - q₀ < e.length := by simp at hi1; omega
        simpa [hidx] using (hocc (i - q₀) hi').symm
  have hpref_fac : IsFactorInf (prefixOf b5 p₁) b5 := ⟨0, fun j hj => by simp⟩
  have hcov := lcovAux_complete fB5 fB5_nonempty e.length e (prefixOf b5 p₁) []
    (le_refl _) hsuf (by simpa using hpref_fac)
  rcases hcov with ⟨nl, hnl_suf, hnl_mem⟩
  rcases hnl_suf with ⟨pre, hpre⟩
  have hlen_eq := congrArg List.length hpre
  simp only [List.length_append, prefixOf_length] at hlen_eq
  refine ⟨nl, ?_, by omega, fun j hj => ?_⟩
  · unfold flcov; rw [fB5C_eq_fB5]; simpa using hnl_mem
  · have hget : (prefixOf b5 p₁)[pre.length + j]'(by simp; omega) = b5 (pre.length + j) :=
      prefixOf_getElem b5 p₁ _ (by simp; omega)
    rw [getElem_eq_of_eq hpre.symm, List.getElem_append_right (by omega)] at hget
    have hsub : p₁ - nl.length = pre.length := by omega
    rw [hsub]; simpa [Nat.add_sub_cancel_left] using hget.symm

/-- Right-context `fB5` cover step starting at `blockStart p₂`. -/
theorem b5_rcov_step {e : List (Fin 5)} {p₂ : ℕ}
    (hocc : ∀ j (hj : j < e.length), b5 (blockStart p₂ + j) = e[j]) :
    ∃ nr ∈ frcov e, ∀ j (hj : j < nr.length), b5 (p₂ + j) = nr[j] := by
  let u := List.ofFn (fun i : Fin e.length => b5 (p₂ + i.val))
  have hle_u : e.length ≤ (applyMorph fB5 u).length := by
    have := applyMorph_length_ge fB5 fB5_nonempty u; simpa [u] using this
  have hslice := b5_slice_eq_applyMorph (p₁ := p₂) (p₂ := p₂ + e.length) (by omega)
  have hu_eq : List.ofFn (fun i : Fin (p₂ + e.length - p₂) => b5 (p₂ + i.val)) = u := by
    apply List.ext_getElem <;> simp [u]
  rw [hu_eq] at hslice
  have hpref : e <+: applyMorph fB5 u := by
    refine ⟨(applyMorph fB5 u).drop e.length, ?_⟩
    have htake : (applyMorph fB5 u).take e.length = e := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, ← hslice, List.getElem_ofFn]
        exact hocc j hj2
    conv_lhs => lhs; rw [← htake]
    exact List.take_append_drop _ _
  have hu_fac : IsFactorInf u b5 := ⟨p₂, fun j hj => by simp [u]⟩
  have hcov := rcovAux_complete fB5 fB5_nonempty e.length e u [] (le_refl _) hpref (by simpa using hu_fac)
  rcases hcov with ⟨nr, hnr_pref, hnr_mem⟩
  rcases hnr_pref with ⟨suf, hsuf⟩
  refine ⟨nr, ?_, fun j hj => ?_⟩
  · unfold frcov; rw [fB5C_eq_fB5]; simpa using hnr_mem
  · have hj_u : j < u.length := by
      have := congrArg List.length hsuf; simp at this; omega
    have hget : u[j]'hj_u = b5 (p₂ + j) := by simp [u]
    rw [getElem_eq_of_eq hsuf.symm, List.getElem_append_left hj] at hget
    exact hget.symm

theorem sOf_mem_typesB5 (u : List (Fin 5)) : (sOf u, pOf u) ∈ typesB5 := by
  have hs : sOf u ∈ [[], [1], [3]] := by
    cases u with
    | nil => simp [sOf]
    | cons a t => fin_cases a <;> simp [sOf]
  have hp : pOf u ∈ [[], [0], [2]] := by
    unfold pOf
    cases u.getLast? with
    | none => simp
    | some a => fin_cases a <;> simp
  unfold typesB5
  rw [List.mem_flatMap]
  exact ⟨sOf u, hs, List.mem_map.mpr ⟨pOf u, hp, rfl⟩⟩

/-- Combined 1-variable `fB5` desubstitution of `l ++ x ++ m ++ x ++ r` (`|x| ≥ 6`). -/
theorem b5_fB5_desub_xmx {l x m r : List (Fin 5)} (hx6 : 6 ≤ x.length)
    (hocc : IsFactorInf (l ++ x ++ m ++ x ++ r) b5) (k : ℕ) :
    ∃ x' m' nl nr : List (Fin 5),
      1 ≤ x'.length ∧ x'.length < x.length ∧
      x = sOf x ++ applyMorph fB5 x' ++ pOf x ∧
      m' ∈ fdec (pOf x ++ m ++ sOf x) ∧
      nl ∈ flcov (l ++ sOf x) ∧
      nr ∈ frcov (pOf x ++ r) ∧
      IsFactorInf (takeLast k nl ++ x' ++ m' ++ x' ++ nr.take k) b5 := by
  rcases hocc with ⟨q, hq⟩
  have hx1_occ : ∀ j (hj : j < x.length), b5 (q + l.length + j) = x[j] := fun j hj => by
    have h := hq (l.length + j) (by simp; omega)
    have hrew : l ++ x ++ m ++ x ++ r = l ++ (x ++ (m ++ x ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  have hx2_occ : ∀ j (hj : j < x.length), b5 (q + l.length + x.length + m.length + j) = x[j] := fun j hj => by
    have h := hq (l.length + x.length + m.length + j) (by simp; omega)
    have hrew : l ++ x ++ m ++ x ++ r = (l ++ x ++ m) ++ (x ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)] at h
    have hidx : l.length + x.length + m.length + j - (l ++ x ++ m).length = j := by simp; omega
    rw [getElem_idx_eq hidx] at h; simpa [Nat.add_assoc] using h
  rcases fB5_sync_factor (by omega : 3 ≤ x.length) hx1_occ with
    ⟨p₁, p₂, x', hp12, hb1, hb2, hx'len, hx'occ, hx_eq, hshrink⟩
  rcases fB5_sync_factor (by omega : 3 ≤ x.length) hx2_occ with
    ⟨p₃, p₄, x'', hp34, hb3, hb4, hx''len, hx''occ, hx_eq2, _⟩
  have hx'eq : x'' = x' := by
    have h1 := hx_eq.symm.trans hx_eq2
    have h2 := List.append_cancel_left (List.append_cancel_right h1)
    exact applyMorph_fB5_injective h2.symm
  subst x''
  have hp23 : p₂ ≤ p₃ := by
    have hbl : blockStart p₂ ≤ blockStart p₃ := by
      have := sOf_length_le_one x; have := pOf_length_le_one x; omega
    by_contra hgt
    have := blockStart_strictMono (Nat.lt_of_not_ge hgt); omega
  -- Extract mid = pOf x ++ m ++ sOf x occupying [blockStart p₂, blockStart p₃)
  have hmid_occ : ∀ j (hj : j < (pOf x ++ m ++ sOf x).length),
      b5 (blockStart p₂ + j) = (pOf x ++ m ++ sOf x)[j] := by
    intro j hj
    have hps_le : (pOf x).length ≤ x.length := by have := pOf_length_le_one x; omega
    have hss_le : (sOf x).length ≤ x.length := by have := sOf_length_le_one x; omega
    by_cases h1 : j < (pOf x).length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      have hidx : blockStart p₂ + j = q + l.length + (x.length - (pOf x).length + j) := by omega
      rw [hidx, hx1_occ _ (by omega)]
      have hlen_eq := congrArg List.length hx_eq
      simp only [List.length_append] at hlen_eq
      rw [getElem_eq_of_eq hx_eq, List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    · by_cases h2 : j < (pOf x).length + m.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        have hidx : blockStart p₂ + j = q + (l.length + x.length + (j - (pOf x).length)) := by omega
        rw [hidx]
        have h := hq (l.length + x.length + (j - (pOf x).length)) (by simp; omega)
        have hrew : l ++ x ++ m ++ x ++ r = (l ++ x) ++ (m ++ (x ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)] at h
        have hsub : l.length + x.length + (j - (pOf x).length) - (l ++ x).length = j - (pOf x).length := by simp
        rw [getElem_idx_eq hsub] at h; exact h
      · rw [List.getElem_append_right (by simp; omega)]
        have hj' : j - ((pOf x ++ m).length) < (sOf x).length := by simp at hj ⊢; omega
        have hidx : blockStart p₂ + j = q + l.length + x.length + m.length + (j - (pOf x ++ m).length) := by
          simp; omega
        rw [hidx, hx2_occ _ (by omega)]
        rw [getElem_eq_of_eq hx_eq, List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  have hmid_len : blockStart p₂ + (pOf x ++ m ++ sOf x).length = blockStart p₃ := by
    have := pOf_length_le_one x; have := sOf_length_le_one x; simp; omega
  rcases b5_fdec_step hp23 hmid_len hmid_occ with ⟨hm'_mem, hm'_len, hm'_occ⟩
  set m' := List.ofFn (fun i : Fin (p₃ - p₂) => b5 (p₂ + i.val))
  -- Left context l ++ sOf x ending at blockStart p₁
  have hls_occ : ∀ j (hj : j < (l ++ sOf x).length), b5 (q + j) = (l ++ sOf x)[j] := by
    intro j hj
    by_cases h1 : j < l.length
    · rw [List.getElem_append_left h1]
      have h := hq j (by simp; omega)
      have hrew : l ++ x ++ m ++ x ++ r = l ++ (x ++ m ++ x ++ r) := by simp [List.append_assoc]
      rw [getElem_eq_of_eq hrew, List.getElem_append_left h1] at h; exact h
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - l.length < (sOf x).length := by simp at hj; omega
      have hidx : q + j = q + l.length + (j - l.length) := by omega
      rw [hidx, hx1_occ _ (by have := sOf_length_le_one x; omega)]
      rw [getElem_eq_of_eq hx_eq, List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases b5_lcov_step (by simp; omega : q + (l ++ sOf x).length = blockStart p₁) hls_occ with
    ⟨nl, hnl_mem, hnl_le, hnl_occ⟩
  -- Right context pOf x ++ r starting at blockStart p₄
  have hpr_occ : ∀ j (hj : j < (pOf x ++ r).length), b5 (blockStart p₄ + j) = (pOf x ++ r)[j] := by
    intro j hj
    by_cases h1 : j < (pOf x).length
    · rw [List.getElem_append_left h1]
      have hps_le : (pOf x).length ≤ x.length := by have := pOf_length_le_one x; omega
      have hidx : blockStart p₄ + j = q + l.length + x.length + m.length + (x.length - (pOf x).length + j) := by omega
      rw [hidx, hx2_occ _ (by omega)]
      have hlen_eq := congrArg List.length hx_eq
      simp only [List.length_append] at hlen_eq
      rw [getElem_eq_of_eq hx_eq, List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    · rw [List.getElem_append_right (by omega)]
      have hidx : blockStart p₄ + j = q + (l.length + x.length + m.length + x.length + (j - (pOf x).length)) := by
        have := pOf_length_le_one x; omega
      rw [hidx]
      have h := hq (l.length + x.length + m.length + x.length + (j - (pOf x).length)) (by simp at hj ⊢; omega)
      rw [List.getElem_append_right (by simp; omega)] at h
      have hsub : l.length + x.length + m.length + x.length + (j - (pOf x).length) - (l ++ x ++ m ++ x).length =
          j - (pOf x).length := by simp; omega
      rw [getElem_idx_eq hsub] at h; exact h
  rcases b5_rcov_step hpr_occ with ⟨nr, hnr_mem, hnr_occ⟩
  -- Assemble the factor `takeLast k nl ++ x' ++ m' ++ x' ++ nr.take k` at position `p₁ - (takeLast k nl).length`!
  let nl' := takeLast k nl
  let nr' := nr.take k
  have hnl'_len : nl'.length ≤ p₁ := by simp [nl', takeLast]; omega
  refine ⟨x', m', nl, nr, by omega, hshrink hx6, hx_eq, hm'_mem, hnl_mem, hnr_mem, ?_⟩
  refine ⟨p₁ - nl'.length, fun j hj => ?_⟩
  by_cases h1 : j < nl'.length
  · have hrew : nl' ++ x' ++ m' ++ x' ++ nr' = nl' ++ (x' ++ m' ++ x' ++ nr') := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_left h1]
    simp only [nl', takeLast, List.getElem_drop]
    have hidx : p₁ - (nl.drop (nl.length - k)).length + j =
        p₁ - nl.length + (nl.length - k + j) := by simp at h1 ⊢; omega
    rw [hidx]; exact hnl_occ (nl.length - k + j) (by simp [nl', takeLast] at h1; omega)
  · by_cases h2 : j < nl'.length + x'.length
    · have hrew : nl' ++ x' ++ m' ++ x' ++ nr' = nl' ++ (x' ++ (m' ++ x' ++ nr')) := by simp [List.append_assoc]
      rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : p₁ - nl'.length + j = p₁ + (j - nl'.length) := by omega
      rw [hidx]; exact hx'occ (j - nl'.length) (by omega)
    · by_cases h3 : j < nl'.length + x'.length + m'.length
      · have hrew : nl' ++ x' ++ m' ++ x' ++ nr' = (nl' ++ x') ++ (m' ++ (x' ++ nr')) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
        have hsub : j - (nl' ++ x').length = j - nl'.length - x'.length := by simp; omega
        rw [getElem_idx_eq hsub]
        have hidx : p₁ - nl'.length + j = p₂ + (j - nl'.length - x'.length) := by omega
        rw [hidx]; exact hm'_occ (j - nl'.length - x'.length) (by omega)
      · by_cases h4 : j < nl'.length + x'.length + m'.length + x'.length
        · have hrew : nl' ++ x' ++ m' ++ x' ++ nr' = (nl' ++ x' ++ m') ++ (x' ++ nr') := by simp [List.append_assoc]
          rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
          have hsub : j - (nl' ++ x' ++ m').length = j - nl'.length - x'.length - m'.length := by simp; omega
          rw [getElem_idx_eq hsub]
          have hidx : p₁ - nl'.length + j = p₃ + (j - nl'.length - x'.length - m'.length) := by omega
          rw [hidx]; exact hx''occ (j - nl'.length - x'.length - m'.length) (by omega)
        · rw [List.getElem_append_right (by simp only [nl', List.length_append] at h4 ⊢; omega)]
          simp only [List.getElem_take]
          have hsub : j - (nl' ++ x' ++ m' ++ x').length = j - nl'.length - x'.length - m'.length - x'.length := by
            simp only [List.length_append]; omega
          rw [getElem_idx_eq hsub]
          have hidx : p₁ - nl'.length + j = p₄ + (j - nl'.length - x'.length - m'.length - x'.length) := by omega
          rw [hidx]
          exact hnr_occ _ (by
            have hj' : j < nl'.length + x'.length + m'.length + x'.length + nr'.length := by
              simpa only [nl', nr', List.length_append] using hj
            have hnr_le : nr'.length ≤ nr.length := by simp [nr']
            omega)

/-! ### Section 4: Cert B1 → Unconditional `b5_squarefree`, `cyl_dist_lt_abs_lambda`, `b5_uvu_opposite_signs` -/

theorem b5SqFree_no_sol :
    ∀ (n : ℕ) (l m r x : List (Fin 5)),
      x.length = n → x ≠ [] →
      (l, m, r) ∈ b5SqFreeList →
      ¬ IsFactorInf (l ++ x ++ m ++ x ++ r) b5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l m r x hlen hxne hst hocc
    have hchk := b5SqFree_closed_ok
    unfold checkB5SqFreeClosed at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    have hent := hchk.2 (l, m, r) hst
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hent
    rcases hent with ⟨⟨⟨⟨hl1, hm3⟩, hr1⟩, hsh⟩, hstep⟩
    by_cases hx6 : x.length < 6
    · have hxfac : IsFactorInf x b5 := by
        rcases hocc with ⟨q, hq⟩
        refine ⟨q + l.length, fun j hj => ?_⟩
        have h := hq (l.length + j) (by simp; omega)
        have hrew : l ++ x ++ m ++ x ++ r = l ++ (x ++ (m ++ x ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
        simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
      have hxmem : x ∈ shortsB5 := shortsB5_complete hxfac (List.length_pos_of_ne_nil hxne) (by omega)
      have hemp := hsh x hxmem
      have hne := isFactorInf_b5_cylNonEmpty hocc
      rw [hne] at hemp; cases hemp
    · rcases b5_fB5_desub_xmx (by omega : 6 ≤ x.length) hocc 1 with
        ⟨x', m', nl, nr, hx'1, hx'lt, _, hm'mem, hnlmem, hnrmem, hocc'⟩
      have htp := hstep (sOf x, pOf x) (sOf_mem_typesB5 x)
      have hms_ne : (fdec (pOf x ++ m ++ sOf x)).isEmpty = false := by
        cases h : fdec (pOf x ++ m ++ sOf x) with
        | nil => rw [h] at hm'mem; cases hm'mem
        | cons _ _ => rfl
      simp only [hms_ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at htp
      have hch := htp m' hm'mem nl hnlmem nr hnrmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hch
      rcases hch with ⟨hm'3, ⟨u, hlu⟩⟩
      rcases exists_of_bstMatchesList b5SqFree_tree_match hlu with ⟨⟨l2, m2, r2⟩, hmem2, hkey2, _⟩
      have hent2 := hchk.2 (l2, m2, r2) hmem2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hent2
      have hlen_nl : (takeLast 1 nl).length ≤ 1 := by simp [takeLast]; omega
      have hlen_nr : (nr.take 1).length ≤ 1 := by simp
      rcases packSqState_inj hent2.1.1.1.2 hent2.1.1.2 hm'3 hlen_nr hkey2 with ⟨hl_eq, hm_eq, hr_eq⟩
      rw [← hl_eq, ← hm_eq, ← hr_eq] at hocc'
      exact ih x'.length (by omega) l2 m2 r2 x' rfl (List.ne_nil_of_length_pos (by omega)) hmem2 hocc'

/-- **Unconditional Squarefreeness of `b5`** (Cert B1, pure-kernel `rfl` + `fB5` sync). -/
theorem b5_squarefree {u : List (Fin 5)} (hu : u ≠ []) : ¬ IsFactorInf (u ++ u) b5 := by
  have hchk := b5SqFree_closed_ok
  unfold checkB5SqFreeClosed at hchk
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hchk
  rcases hchk.1 with ⟨v, hlu⟩
  rcases exists_of_bstMatchesList b5SqFree_tree_match hlu with ⟨⟨l, m, r⟩, hmem, hkey, _⟩
  have hent := (List.all_eq_true.mp hchk.2) (l, m, r) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
  rcases packSqState_inj hent.1.1.1.2 hent.1.1.2 (by simp) (by simp) hkey with ⟨rfl, rfl, rfl⟩
  have h := b5SqFree_no_sol u.length [] [] [] u rfl hu hmem
  simpa using h

/-- Unconditional cylinder separation bound for any non-empty factor of `b5`. -/
theorem cyl_dist_lt_abs_lambda {u : List (Fin 5)} {p₁ p₂ : ℕ} (hu : u ≠ [])
    (h1 : ∀ j (hj : j < u.length), b5 (p₁ + j) = u[j])
    (h2 : ∀ j (hj : j < u.length), b5 (p₂ + j) = u[j]) :
    |lambda' (prefixOf b5 p₂) - lambda' (prefixOf b5 p₁)| < |lambda' u| :=
  cyl_dist_lt_abs_lambda_of_not_square hu (b5_squarefree hu) h1 h2

/-- Unconditional opposite-sign convexity law for `u ++ v ++ u` in `b5`. -/
theorem b5_uvu_opposite_signs {u v : List (Fin 5)} (hu : u ≠ []) (hv : v ≠ [])
    (hfac : IsFactorInf (u ++ v ++ u) b5) :
    lambda' u ≠ 0 ∧ lambda' v ≠ 0 ∧ lambda' u * lambda' v < 0 ∧ |lambda' (u ++ v)| < |lambda' u| :=
  b5_uvu_opposite_signs_of_not_square hu hv (b5_squarefree hu) hfac

/-! ### Section 5: Cert B2 → Unconditional `sIetFeasible_sound` and `getSSols_complete` -/

theorem lambdaPrime_abs_lt_jSpan {w : List (Fin 5)} (h : IsFactorInf w b5) :
    |lambda' w| < ZPhiS.jSpan.toReal := by
  rcases h with ⟨p, hp⟩
  have h1 := b5_prefix_mem_fullJ p
  have h2 := b5_prefix_mem_fullJ (p + w.length)
  rw [lambdaPrime_prefixOf_occ hp] at h2
  unfold ZIv.mem ZIv.fullJ at h1 h2
  simp only [ZPhiS.jSpan, ZPhiS.toReal_sub]
  rw [abs_lt]
  exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

theorem minDist_nonneg (I1 I2 : ZIv) : 0 ≤ (ZIv.minDist I1 I2).toReal := by
  unfold ZIv.minDist
  cases h1 : ZPhiS.leB I1.hi I2.lo
  · cases h2 : ZPhiS.leB I2.hi I1.lo
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, ZPhiS.toReal_sub]
      linarith [ZPhiS.leB_iff_toReal_le.mp h2]
  · simp only [↓reduceIte, ZPhiS.toReal_sub]
    linarith [ZPhiS.leB_iff_toReal_le.mp h1]

theorem sIetFeasible_sound {l x m r : List (Fin 5)} (hx : x ≠ []) (hm : m ≠ [])
    (hocc : IsFactorInf (l ++ x ++ m ++ x ++ r) b5) :
    sIetFeasible l m r = true := by
  rcases hocc with ⟨q, hq⟩
  have hl_occ : ∀ j (hj : j < l.length), b5 (q + j) = l[j] := fun j hj => by
    have h := hq j (by simp; omega)
    have hrew : l ++ x ++ m ++ x ++ r = l ++ (x ++ m ++ x ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_left hj] at h; exact h
  have hx1_occ : ∀ j (hj : j < x.length), b5 (q + l.length + j) = x[j] := fun j hj => by
    have h := hq (l.length + j) (by simp; omega)
    have hrew : l ++ x ++ m ++ x ++ r = l ++ (x ++ (m ++ x ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  have hm_occ : ∀ j (hj : j < m.length), b5 (q + l.length + x.length + j) = m[j] := fun j hj => by
    have h := hq (l.length + x.length + j) (by simp; omega)
    have hrew : l ++ x ++ m ++ x ++ r = (l ++ x) ++ (m ++ (x ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)] at h
    have hsub : l.length + x.length + j - (l ++ x).length = j := by simp
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  have hx2_occ : ∀ j (hj : j < x.length), b5 (q + l.length + x.length + m.length + j) = x[j] := fun j hj => by
    have h := hq (l.length + x.length + m.length + j) (by simp; omega)
    have hrew : l ++ x ++ m ++ x ++ r = (l ++ x ++ m) ++ (x ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)] at h
    have hsub : l.length + x.length + m.length + j - (l ++ x ++ m).length = j := by simp; omega
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  have hr_occ : ∀ j (hj : j < r.length), b5 (q + l.length + x.length + m.length + x.length + j) = r[j] := fun j hj => by
    have h := hq (l.length + x.length + m.length + x.length + j) (by simp; omega)
    rw [List.getElem_append_right (by simp; omega)] at h
    have hsub : l.length + x.length + m.length + x.length + j - (l ++ x ++ m ++ x).length = j := by simp; omega
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  have hL := b5_occ_mem_lcyl hl_occ
  rcases b5_occ_mem_cyl hm_occ with ⟨hCm, hlm⟩
  have hLm : ((cyl m).1.addPt (cyl m).2).mem (lambda' (prefixOf b5 (q + l.length + x.length + m.length))) :=
    b5_occ_mem_lcyl hm_occ
  rcases hcm : cyl m with ⟨Cm, lm⟩
  simp only [hcm] at hCm hlm hLm
  have hR := (b5_occ_mem_cyl hr_occ).1
  set p1 := q + l.length
  set p2 := p1 + x.length
  set p3 := p2 + m.length
  set p4 := p3 + x.length
  have hx2_e : lambda' (prefixOf b5 p2) = lambda' (prefixOf b5 p1) + lambda' x := lambdaPrime_prefixOf_occ hx1_occ
  have hx3_e : lambda' (prefixOf b5 p3) = lambda' (prefixOf b5 p2) + lambda' m := lambdaPrime_prefixOf_occ hm_occ
  have hx4_e : lambda' (prefixOf b5 p4) = lambda' (prefixOf b5 p3) + lambda' x := lambdaPrime_prefixOf_occ hx2_occ
  have hI0a : (ZIv.sub Cm (lcyl l)).mem (lambda' x) := by
    convert ZIv.mem_sub hCm hL using 1; linarith
  have hI0b : (ZIv.sub (cyl r).1 (Cm.addPt lm)).mem (lambda' x) := by
    convert ZIv.mem_sub hR hLm using 1; linarith
  let I0 := ZIv.inter (ZIv.sub Cm (lcyl l)) (ZIv.sub (cyl r).1 (Cm.addPt lm))
  have hI0 : I0.mem (lambda' x) := ZIv.mem_inter hI0a hI0b
  let I1 := ZIv.inter I0 ((ZIv.sub (Cm.addPt lm) (lcyl l)).subPt lm)
  have hI1 : I1.mem (lambda' x) := by
    refine ZIv.mem_inter hI0 ?_
    convert ZIv.mem_subPt (ZIv.mem_sub hLm hL) (pt := lm) using 1; linarith [hlm]
  let I2 := ZIv.inter I1 ((ZIv.sub (cyl r).1 Cm).subPt lm)
  have hI2 : I2.mem (lambda' x) := by
    refine ZIv.mem_inter hI1 ?_
    convert ZIv.mem_subPt (ZIv.mem_sub hR hCm) (pt := lm) using 1; linarith [hlm]
  have hxmx : IsFactorInf (x ++ m ++ x) b5 := by
    refine ⟨p1, fun j hj => ?_⟩
    have h := hq (l.length + j) (by simp at hj ⊢; omega)
    have hrew : l ++ x ++ m ++ x ++ r = l ++ ((x ++ m ++ x) ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by simp at hj ⊢; omega)] at h
    simpa [p1, Nat.add_assoc, Nat.add_sub_cancel_left] using h
  rcases b5_uvu_opposite_signs hx hm hxmx with ⟨hlx_ne, hlm_ne, hopp, habs⟩
  rw [lambdaPrime_append] at habs
  have hspan := abs_lt.mp (lambdaPrime_abs_lt_jSpan ⟨p1, hx1_occ⟩)
  have hdist1 : (ZIv.minDist (lcyl l) (Cm.addPt lm)).toReal < |lambda' x| := by
    have hd := ZIv.minDist_lt_abs hL hLm
    have hsep := cyl_dist_lt_abs_lambda hx hx1_occ hx2_occ
    have hsym : |lambda' (prefixOf b5 p1) - lambda' (prefixOf b5 p3)| =
        |lambda' (prefixOf b5 p3) - lambda' (prefixOf b5 p1)| := abs_sub_comm _ _
    linarith
  have hdist2 : (ZIv.minDist (cyl r).1 Cm).toReal < |lambda' x| := by
    have hd := ZIv.minDist_lt_abs hR hCm
    have hsep := cyl_dist_lt_abs_lambda hx hx1_occ hx2_occ
    have heq : lambda' (prefixOf b5 p4) - lambda' (prefixOf b5 p2) =
        lambda' (prefixOf b5 p3) - lambda' (prefixOf b5 p1) := by linarith
    rw [heq] at hd; linarith
  have hlb_lt : (ZPhiS.maxB (ZIv.minDist (lcyl l) (Cm.addPt lm))
      (ZIv.minDist (cyl r).1 Cm)).toReal < |lambda' x| := by
    rw [ZPhiS.maxB_toReal]; exact max_lt hdist1 hdist2
  have hm_ne_b : m.isEmpty = false := by cases m with | nil => exact absurd rfl hm | cons _ _ => rfl
  unfold sIetFeasible
  simp only [hcm, hm_ne_b, ZIv.isEmpty_eq_false_of_mem hL, ZIv.isEmpty_eq_false_of_mem hR,
    ZIv.isEmpty_eq_false_of_mem hCm, Bool.false_eq_true, Bool.or_self, ↓reduceIte, Bool.not_eq_true']
  cases hpos : lm.isPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlm_neg : lambda' m < 0 := by
      have hnot : ¬ (0 < lm.toReal) := fun h => by rw [ZPhiS.isPos_iff_toReal_pos.mpr h] at hpos; cases hpos
      rw [hlm] at hnot
      exact lt_of_le_of_ne (le_of_not_gt hnot) hlm_ne
    have hlx_pos : 0 < lambda' x := by nlinarith
    rw [abs_of_pos hlx_pos] at habs hlb_lt
    have h2 : -lambda' m / 2 < lambda' x := by linarith [(abs_lt.mp habs).1]
    have hhalf := ZPhiS.halfLo_le (ZPhiS.neg lm)
    simp only [ZPhiS.toReal_neg, hlm] at hhalf
    have hI3 : (ZIv.inter (ZIv.inter I2 ⟨ZPhiS.halfLo (ZPhiS.neg lm), ZPhiS.jSpan⟩)
        ⟨ZPhiS.maxB (ZIv.minDist (lcyl l) (Cm.addPt lm)) (ZIv.minDist (cyl r).1 Cm),
         ZPhiS.jSpan⟩).mem (lambda' x) :=
      ZIv.mem_inter (ZIv.mem_inter hI2 ⟨by linarith, hspan.2⟩) ⟨hlb_lt, hspan.2⟩
    exact ZIv.isEmpty_eq_false_of_mem hI3
  · simp only [↓reduceIte]
    have hlm_pos : 0 < lambda' m := by rw [← hlm]; exact ZPhiS.isPos_iff_toReal_pos.mp hpos
    have hlx_neg : lambda' x < 0 := by nlinarith
    rw [abs_of_neg hlx_neg] at habs hlb_lt
    have h2 : lambda' x < -lambda' m / 2 := by linarith [(abs_lt.mp habs).2]
    have hhalf := ZPhiS.le_halfHi (ZPhiS.neg lm)
    simp only [ZPhiS.toReal_neg, hlm] at hhalf
    have hI3 : (ZIv.inter (ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.halfHi (ZPhiS.neg lm)⟩)
        ⟨ZPhiS.negSpan, ZPhiS.neg (ZPhiS.maxB (ZIv.minDist (lcyl l) (Cm.addPt lm))
          (ZIv.minDist (cyl r).1 Cm))⟩).mem (lambda' x) :=
      ZIv.mem_inter (ZIv.mem_inter hI2 ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hspan.1], by linarith⟩)
        ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hspan.1], by simp [ZPhiS.toReal_neg]; linarith⟩
    exact ZIv.isEmpty_eq_false_of_mem hI3

private theorem sSolsList_all_checked :
    checkSSolsSlice sSolsList sSolsTree = true := by
  unfold sSolsList checkSSolsSlice
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨sSols_slice0_ok, sSols_slice1_ok⟩, sSols_slice2_ok⟩, sSols_slice3_ok⟩

theorem sSols_entry_complete :
    ∀ (n : ℕ) (l m r x : List (Fin 5)) (sols : List (List (Fin 5))),
      x.length = n → x ≠ [] → m ≠ [] →
      ((l, m, r), sols) ∈ sSolsList →
      IsFactorInf (l ++ x ++ m ++ x ++ r) b5 →
      x ∈ sols := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l m r x sols hlen hxne hmne hent hocc
    have hchk := (List.all_eq_true.mp sSolsList_all_checked) ((l, m, r), sols) hent
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hl3, hm11⟩, hr3⟩, _⟩, hsh⟩, hstep⟩
    by_cases hx6 : x.length < 6
    · have hxfac : IsFactorInf x b5 := by
        rcases hocc with ⟨q, hq⟩
        refine ⟨q + l.length, fun j hj => ?_⟩
        have h := hq (l.length + j) (by simp; omega)
        have hrew : l ++ x ++ m ++ x ++ r = l ++ (x ++ (m ++ x ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
        simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
      have hxmem : x ∈ shortsB5 := shortsB5_complete hxfac (List.length_pos_of_ne_nil hxne) (by omega)
      have hdisj := hsh x hxmem
      rw [Bool.or_eq_true, isFactorInf_b5_cylNonEmpty hocc] at hdisj
      rcases hdisj with hc | hcont
      · cases hc
      · exact List.contains_iff_mem.mp hcont
    · have hfeas : sIetFeasible l m r = true := sIetFeasible_sound hxne hmne hocc
      simp only [hfeas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hstep
      rcases b5_fB5_desub_xmx (by omega : 6 ≤ x.length) hocc 3 with
        ⟨x', m', nl, nr, hx'1, hx'lt, hx_eq, hm'mem, hnlmem, hnrmem, hocc'⟩
      have hm'_ne : m' ≠ [] := by
        intro hnil; subst hnil
        have hsq : IsFactorInf (x' ++ x') b5 := by
          rcases hocc' with ⟨q, hq⟩
          refine ⟨q + (takeLast 3 nl).length, fun j hj => ?_⟩
          have h := hq ((takeLast 3 nl).length + j) (by simp at hj ⊢; omega)
          have hrew : takeLast 3 nl ++ x' ++ [] ++ x' ++ nr.take 3 =
              takeLast 3 nl ++ ((x' ++ x') ++ nr.take 3) := by simp [List.append_assoc]
          rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by simp at hj ⊢; omega)] at h
          simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
        exact b5_squarefree (List.ne_nil_of_length_pos (by omega)) hsq
      have htp := hstep (sOf x, pOf x) (sOf_mem_typesB5 x)
      have hms_ne : (fdec (pOf x ++ m ++ sOf x)).isEmpty = false := by
        cases h : fdec (pOf x ++ m ++ sOf x) with
        | nil => rw [h] at hm'mem; cases hm'mem
        | cons _ _ => rfl
      simp only [hms_ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at htp
      have hch := htp m' hm'mem nl hnlmem nr hnrmem
      have hfeas' : sIetFeasible (takeLast 3 nl) m' (nr.take 3) = true :=
        sIetFeasible_sound (List.ne_nil_of_length_pos (by omega)) hm'_ne hocc'
      simp only [hfeas', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hch
      rcases hch with ⟨hm'11, hmatch⟩
      cases hlu : sSolsTree.lookup (packSState (takeLast 3 nl) m' (nr.take 3)) with
      | none => rw [hlu] at hmatch; cases hmatch
      | some subSols =>
        rw [hlu] at hmatch
        rcases exists_of_bstMatchesList sSols_tree_match hlu with ⟨⟨⟨l2, m2, r2⟩, sols2⟩, hmem2, hkey2, hval2⟩
        dsimp only at hkey2 hval2
        subst hval2
        have hent2 := (List.all_eq_true.mp sSolsList_all_checked) ((l2, m2, r2), sols2) hmem2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hent2
        have hnr3 : (nr.take 3).length ≤ 3 := by simp
        rcases packSState_inj hent2.1.1.1.1.2 hent2.1.1.1.2 hm'11 hnr3 hkey2 with ⟨hl2, hm2, hr2⟩
        rw [← hl2, ← hm2, ← hr2] at hocc'
        rw [← hm2] at hm'_ne
        have hx'mem : x' ∈ sols2 :=
          ih x'.length (by omega) l2 m2 r2 x' sols2 rfl (List.ne_nil_of_length_pos (by omega)) hm'_ne hmem2 hocc'
        have hlift := (List.all_eq_true.mp hmatch) x' hx'mem
        have hxe : sOf x ++ applyC fB5C x' ++ pOf x = x := by rw [applyC_eq_applyMorph, fB5C_eq_fB5]; exact hx_eq.symm
        simp only [hxe, show ¬ (x.length < 6) by omega, ↓reduceIte, Bool.or_eq_true,
          isFactorInf_b5_cylNonEmpty hocc, Bool.not_true] at hlift
        rcases hlift with hc | hcont
        · cases hc
        · exact List.contains_iff_mem.mp hcont

/-- **Exact Completeness of Zero-CritExp `S`-Solver (`getSSols_complete`)**:
For any `m` with `1 ≤ |m| ≤ 11` and any non-empty `x` with `x ++ m ++ x` occurring in `b5`,
`x ∈ getSSols sSolsTree m`. -/
theorem getSSols_complete {m x : List (Fin 5)} (hm1 : 1 ≤ m.length) (hm11 : m.length ≤ 11)
    (hx : x ≠ []) (hocc : IsFactorInf (x ++ m ++ x) b5) :
    x ∈ getSSols sSolsTree m := by
  have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hm_fac : IsFactorInf m b5 := by
    rcases hocc with ⟨q, hq⟩
    refine ⟨q + x.length, fun j hj => ?_⟩
    have h := hq (x.length + j) (by simp; omega)
    have hrew : x ++ m ++ x = x ++ (m ++ x) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  have hfeas : sIetFeasible [] m [] = true := sIetFeasible_sound hx hm_ne (by simpa using hocc)
  have hm_all : m ∈ allM11 := allM11_complete hm_fac hm1 hm11
  have hinit := (List.all_eq_true.mp sSols_init_ok) m hm_all
  simp only [hfeas, ↓reduceIte, Option.isSome_iff_exists] at hinit
  rcases hinit with ⟨sols, hlu⟩
  rcases exists_of_bstMatchesList sSols_tree_match hlu with ⟨⟨⟨l2, m2, r2⟩, sols2⟩, hmem2, hkey2, hval2⟩
  dsimp only at hkey2 hval2
  subst hval2
  have hent2 := (List.all_eq_true.mp sSolsList_all_checked) ((l2, m2, r2), sols2) hmem2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent2
  rcases packSState_inj hent2.1.1.1.1.2 hent2.1.1.1.2 hm11 (by simp) hkey2 with ⟨hl2, hm2, hr2⟩
  subst l2 m2 r2
  unfold getSSols
  have hm_ne_b : m.isEmpty = false := by cases m with | nil => exact absurd rfl hm_ne | cons _ _ => rfl
  rw [hm_ne_b, isFactorInf_b5_cylNonEmpty hm_fac, hlu]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact sSols_entry_complete x.length [] m [] x sols2 rfl hx hm_ne hmem2 (by simpa using hocc)

end XYXAvoid
