/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.Tournaments
public import XYXAvoid.TreeCheck

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace XYXAvoid

/-!
# Soundness of Bit-Packed Decision Trees, Sharpness Verifier, and Adjacent `TT 5` Deletions

This module proves full pure-kernel soundness of the zero-Mathlib checkers in
`XYXAvoid/TreeCheck.lean` and establishes the equivalence between `TT 4` and all four
adjacent single-arc deletions `TT 5 - e_{i, i+1}` (`i ∈ {0, 1, 2, 3}`).
-/

/-! ### Single-Arc Deletions of `TT 5` -/

/-- `tt5Minus a b` is `TT 5` with the single arc `a → b` removed. -/
def tt5Minus (a b : Fin 5) : LooplessDigraph (Fin 5) where
  adj i j := i.val < j.val ∧ ¬ (i = a ∧ j = b)
  loopless v h := Nat.lt_irrefl v.val h.1

/-- Collapse adjacent vertices `{i, i + 1}` to obtain `DigraphHom (tt5Minus i (i+1)) (TT 4)`. -/
def tt5MinusAdjToTT4 (i : Fin 4) : DigraphHom (tt5Minus i.castSucc i.succ) (TT 4) where
  toFun v :=
    if h : v.val ≤ i.val then ⟨v.val, by omega⟩
    else ⟨v.val - 1, by omega⟩
  map_adj {u v} huv := by
    rcases huv with ⟨hlt, hne⟩
    change (if h : u.val ≤ i.val then (⟨u.val, by omega⟩ : Fin 4) else ⟨u.val - 1, by omega⟩).val <
           (if h : v.val ≤ i.val then (⟨v.val, by omega⟩ : Fin 4) else ⟨v.val - 1, by omega⟩).val
    split_ifs with hu hv
    · exact hlt
    · have hnot : ¬ (u.val = i.val ∧ v.val = i.val + 1) := by
        rintro ⟨hu', hv'⟩
        exact hne ⟨Fin.ext hu', Fin.ext hv'⟩
      dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

/-- Include `TT 4` into `tt5Minus i (i + 1)` by skipping vertex `i + 1`. -/
def tt4ToTT5MinusAdj (i : Fin 4) : DigraphHom (TT 4) (tt5Minus i.castSucc i.succ) where
  toFun v := i.succ.succAbove v
  map_adj {u v} huv := by
    refine ⟨?_, ?_⟩
    · exact Fin.succAbove_lt_succAbove_iff.mpr huv
    · rintro ⟨_, hv⟩
      exact Fin.succAbove_ne i.succ v hv

/-- In each finite binary word, `TT 5 - e_{i, i+1}` occurs if and only if `TT 4` occurs. -/
theorem occursDigraph_tt5Minus_adj_iff (i : Fin 4) (w : List Bool) :
    OccursDigraph (tt5Minus i.castSucc i.succ) w ↔ OccursDigraph (TT 4) w :=
  ⟨occurs_of_hom (tt4ToTT5MinusAdj i), occurs_of_hom (tt5MinusAdjToTT4 i)⟩

/-- Avoidance equivalence between `TT 5 - e_{i, i+1}` and `TT 4`. -/
theorem avoidsDigraph_tt5Minus_adj_iff (i : Fin 4) (w : List Bool) :
    AvoidsDigraph (tt5Minus i.castSucc i.succ) w ↔ AvoidsDigraph (TT 4) w :=
  not_congr (occursDigraph_tt5Minus_adj_iff i w)

/-! ### Bit-Packed Words and Slice/Concatenation Lemmas -/

/-- Decode a big-endian bit-packed natural number `(bits, len)` into `List Bool`. -/
def bitsWord (bits len : Nat) : List Bool :=
  List.ofFn fun i : Fin len => bits.testBit (len - 1 - i.val)

@[simp]
theorem bitsWord_length (bits len : Nat) : (bitsWord bits len).length = len := by
  simp [bitsWord]

@[simp]
theorem bitsWord_getElem (bits len i : Nat) (hi : i < (bitsWord bits len).length) :
    (bitsWord bits len)[i] = bits.testBit (len - 1 - i) := by
  simp [bitsWord]

theorem sliceBits_lt (bits roff len : Nat) : sliceBits bits roff len < 2 ^ len := by
  unfold sliceBits
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos len)

theorem testBit_sliceBits (bits roff len j : Nat) :
    (sliceBits bits roff len).testBit j = (decide (j < len) && bits.testBit (roff + j)) := by
  unfold sliceBits
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_lt_two_pow_false {n k j : Nat} (hn : n < 2 ^ k) (hj : k ≤ j) :
    n.testBit j = false := by
  have hlt : n < 2 ^ j := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hj)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem bitsWord_extend_false (bits len : Nat) :
    bitsWord (bits <<< 1) (len + 1) = bitsWord bits len ++ [false] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [bitsWord_length] at hi1
    by_cases hlt : i < len
    · rw [bitsWord_getElem, List.getElem_append_left (by simp [hlt]), bitsWord_getElem]
      have hk : len + 1 - 1 - i = (len - 1 - i) + 1 := by omega
      rw [hk, Nat.testBit_shiftLeft]
      simp
    · have hi : i = len := by omega
      subst hi
      rw [bitsWord_getElem, List.getElem_append_right (by simp)]
      simp

theorem bitsWord_extend_true (bits len : Nat) :
    bitsWord ((bits <<< 1) ||| 1) (len + 1) = bitsWord bits len ++ [true] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [bitsWord_length] at hi1
    by_cases hlt : i < len
    · rw [bitsWord_getElem, List.getElem_append_left (by simp [hlt]), bitsWord_getElem]
      have hk : len + 1 - 1 - i = (len - 1 - i) + 1 := by omega
      rw [hk, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : (1 : Nat).testBit (len - 1 - i + 1) = false :=
        testBit_lt_two_pow_false (k := 1) (by decide) (by omega)
      simp [h1]
    · have hi : i = len := by omega
      subst hi
      rw [bitsWord_getElem, List.getElem_append_right (by simp)]
      simp [Nat.testBit_or]

theorem bitsWord_concat (a la b lb : Nat) (hb : b < 2 ^ lb) :
    bitsWord ((a <<< lb) ||| b) (la + lb) = bitsWord a la ++ bitsWord b lb := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [bitsWord_length] at hi1
    by_cases hlt : i < la
    · rw [bitsWord_getElem, List.getElem_append_left (by simp [hlt]), bitsWord_getElem]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : lb ≤ la + lb - 1 - i := by omega
      have hbf : b.testBit (la + lb - 1 - i) = false := testBit_lt_two_pow_false hb hge
      have hsub : la + lb - 1 - i - lb = la - 1 - i := by omega
      simp [hge, hbf, hsub]
    · rw [bitsWord_getElem, List.getElem_append_right (by simp; omega), bitsWord_getElem]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hlt' : la + lb - 1 - i < lb := by omega
      have hng : ¬ (lb ≤ la + lb - 1 - i) := by omega
      have hsub : lb - 1 - (i - la) = la + lb - 1 - i := by omega
      simp [hng, hsub]

theorem isFactor_bitsWord_sliceBits (bits wlen roff len : Nat) (hle : roff + len ≤ wlen) :
    IsFactor (bitsWord (sliceBits bits roff len) len) (bitsWord bits wlen) := by
  rw [isFactor_iff_exists_idx]
  refine ⟨wlen - roff - len, by simp; omega, ?_⟩
  intro j hj
  simp only [bitsWord_length] at hj
  rw [bitsWord_getElem, bitsWord_getElem, testBit_sliceBits]
  have hlt : len - 1 - j < len := by omega
  have hidx : wlen - 1 - (wlen - roff - len + j) = roff + (len - 1 - j) := by omega
  simp [hlt, hidx]

theorem isFactor_of_checkArcBits {bits wlen va la vb lb ero : Nat}
    (hva : va < 2 ^ la) (hvb : vb < 2 ^ lb)
    (hchk : checkArcBits bits wlen va la vb lb ero = true) :
    IsFactor (bitsWord va la ++ bitsWord vb lb ++ bitsWord va la) (bitsWord bits wlen) := by
  unfold checkArcBits at hchk
  dsimp only [] at hchk
  split at hchk
  · rename_i hle
    have heq : sliceBits bits ero (la + lb + la) = (((va <<< lb) ||| vb) <<< la) ||| va :=
      beq_iff_eq.mp hchk
    have hf := isFactor_bitsWord_sliceBits bits wlen ero (la + lb + la) hle
    rw [heq, bitsWord_concat _ (la + lb) va la hva, bitsWord_concat va la vb lb hvb] at hf
    exact hf
  · cases hchk

theorem bitsWord_ne_nil_of_pos {bits len : Nat} (hpos : 0 < len) : bitsWord bits len ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

/-! ### Soundness of `checkLeaf4`, `checkLeaf5Minus`, and `checkPreorder` -/

theorem checkLeaf4_sound {bits wlen code : Nat}
    (hchk : checkLeaf4 bits wlen code = true) :
    OccursDigraph (TT 4) (bitsWord bits wlen) := by
  unfold checkLeaf4 at hchk
  dsimp only [] at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hchk
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, _⟩, _⟩, _⟩, _⟩
    rcases hchk with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
    let l0 := field7 code 0;   let r0 := field7 code 7
    let l1 := field7 code 14;  let r1 := field7 code 21
    let l2 := field7 code 28;  let r2 := field7 code 35
    let l3 := field7 code 42;  let r3 := field7 code 49
    let v0 := sliceBits bits r0 l0
    let v1 := sliceBits bits r1 l1
    let v2 := sliceBits bits r2 l2
    let v3 := sliceBits bits r3 l3
    let h : Fin 4 → List Bool
      | 0 => bitsWord v0 l0
      | 1 => bitsWord v1 l1
      | 2 => bitsWord v2 l2
      | 3 => bitsWord v3 l3
    refine ⟨h, ?_, ?_⟩
    · intro v; fin_cases v <;> exact bitsWord_ne_nil_of_pos (by assumption)
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals simp only [TT] at huv
      all_goals try exact absurd huv (by decide)
      · exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) h01
      · exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) h02
      · exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) h03
      · exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) h12
      · exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) h13
      · exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) h23
  · cases hchk

/-- Map our 6 non-adjacent deletion indices to the omitted arc `(a, b)` of `TT 5`. -/
def omitArcOfIdx : Nat → Fin 5 × Fin 5
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 8 => (2, 4)
  | _ => (0, 1)

theorem checkLeaf5Minus_sound (omitIdx : Nat)
    (hidx : omitIdx = 1 ∨ omitIdx = 2 ∨ omitIdx = 3 ∨ omitIdx = 5 ∨ omitIdx = 6 ∨ omitIdx = 8)
    {bits wlen code : Nat}
    (hchk : checkLeaf5Minus omitIdx bits wlen code = true) :
    OccursDigraph (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2)
      (bitsWord bits wlen) := by
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold checkLeaf5Minus at hchk
    dsimp only [] at hchk
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩
      let l0 := field7 code 0;   let r0 := field7 code 7
      let l1 := field7 code 14;  let r1 := field7 code 21
      let l2 := field7 code 28;  let r2 := field7 code 35
      let l3 := field7 code 42;  let r3 := field7 code 49
      let l4 := field7 code 56;  let r4 := field7 code 63
      let v0 := sliceBits bits r0 l0
      let v1 := sliceBits bits r1 l1
      let v2 := sliceBits bits r2 l2
      let v3 := sliceBits bits r3 l3
      let v4 := sliceBits bits r4 l4
      let h : Fin 5 → List Bool
        | 0 => bitsWord v0 l0
        | 1 => bitsWord v1 l1
        | 2 => bitsWord v2 l2
        | 3 => bitsWord v3 l3
        | 4 => bitsWord v4 l4
      refine ⟨h, fun v => by fin_cases v <;> exact bitsWord_ne_nil_of_pos (by assumption), ?_⟩
      intro u v huv
      fin_cases u <;> fin_cases v
      all_goals simp only [tt5Minus, omitArcOfIdx] at huv
      all_goals try exact absurd huv (by decide)
      all_goals exact isFactor_of_checkArcBits (sliceBits_lt _ _ _) (sliceBits_lt _ _ _) (by assumption)
    · cases hchk

private theorem prefix_extend_bitsWord {pref w : List Bool} (hp : pref <+: w)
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

/-- Generic soundness theorem for `checkPreorderOk`. -/
theorem checkPreorder_sound {V : Type*} {G : LooplessDigraph V}
    {leafCheck : Nat → Nat → Nat → Bool}
    (hleaf : ∀ bits wlen code, leafCheck bits wlen code = true →
      OccursDigraph G (bitsWord bits wlen)) :
    ∀ (fuel bits wlen : Nat) (ts : List Nat),
      checkPreorderOk leafCheck fuel bits wlen ts = true →
      ∀ w : List Bool, bitsWord bits wlen <+: w → w.length = wlen + fuel →
        OccursDigraph G w := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits wlen ts hok w hp _
    cases ts with
    | nil => simp [checkPreorderOk, checkPreorder] at hok
    | cons code rest =>
      simp only [checkPreorderOk, checkPreorder] at hok
      split at hok
      · simp at hok
      · split at hok
        · rename_i hl
          exact occursDigraph_of_prefix (hleaf bits wlen code hl) hp
        · simp at hok
  | succ fuel ih =>
    intro bits wlen ts hok w hp hlen
    cases ts with
    | nil => simp [checkPreorderOk, checkPreorder] at hok
    | cons code rest =>
      simp only [checkPreorderOk, checkPreorder] at hok
      split at hok
      · cases h1 : checkPreorder leafCheck fuel (bits <<< 1) (wlen + 1) rest with
        | none =>
          rw [h1] at hok
          simp at hok
        | some rest1 =>
          rw [h1] at hok
          have hlt : (bitsWord bits wlen).length < w.length := by
            simp only [bitsWord_length]; omega
          have hext := prefix_extend_bitsWord hp hlt
          cases hb : w[(bitsWord bits wlen).length]
          · rw [hb, ← bitsWord_extend_false] at hext
            exact ih (bits <<< 1) (wlen + 1) rest
              (by simp [checkPreorderOk, h1]) w hext (by omega)
          · rw [hb, ← bitsWord_extend_true] at hext
            exact ih ((bits <<< 1) ||| 1) (wlen + 1) rest1 hok w hext (by omega)
      · split at hok
        · rename_i hl
          exact occursDigraph_of_prefix (hleaf bits wlen code hl) hp
        · simp at hok

/-- Split a prefix-quantified goal into its `false` and `true` extensions. -/
theorem forall_prefix_split {P : List Bool → Prop} {bits wlen N : Nat}
    (hlt : wlen < N)
    (h0 : ∀ w : List Bool, bitsWord (bits <<< 1) (wlen + 1) <+: w → w.length = N → P w)
    (h1 : ∀ w : List Bool, bitsWord ((bits <<< 1) ||| 1) (wlen + 1) <+: w → w.length = N → P w) :
    ∀ w : List Bool, bitsWord bits wlen <+: w → w.length = N → P w := by
  intro w hp hlen
  have hlt' : (bitsWord bits wlen).length < w.length := by simp; omega
  have hext := prefix_extend_bitsWord hp hlt'
  cases hb : w[(bitsWord bits wlen).length]
  · rw [hb, ← bitsWord_extend_false] at hext
    exact h0 w hext hlen
  · rw [hb, ← bitsWord_extend_true] at hext
    exact h1 w hext hlen

/-- Extend length-`N` unavoidability from prefix `[false]` (`bitsWord 0 1`) to all words of length `N`
by bit-flip symmetry (`occursDigraph_map_not_iff`). -/
theorem forall_occurs_of_prefix_false {V : Type*} {G : LooplessDigraph V} {N : Nat}
    (hN : 0 < N)
    (h0 : ∀ w : List Bool, bitsWord 0 1 <+: w → w.length = N → OccursDigraph G w) :
    ∀ w : List Bool, w.length = N → OccursDigraph G w := by
  have h01 : bitsWord 0 1 = [false] := rfl
  intro w hlen
  cases w with
  | nil => simp at hlen; omega
  | cons b t =>
    cases b with
    | false =>
      have hp : bitsWord 0 1 <+: false :: t := ⟨t, by simp [h01]⟩
      exact h0 (false :: t) hp hlen
    | true =>
      have hflip := h0 ((true :: t).map Bool.not) ⟨t.map Bool.not, by simp [h01]⟩ (by simpa using hlen)
      exact (occursDigraph_map_not_iff (true :: t)).mp hflip

/-! ### Soundness of the BST-Indexed Sharpness Verifier (`AvoidsDigraph`) -/

/-- Big-endian bit-packing of a `List Bool` into `Nat`. -/
def wordToBitsAux (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: rest => wordToBitsAux ((acc <<< 1) ||| (if b then 1 else 0)) rest

def wordToBits (w : List Bool) : Nat :=
  wordToBitsAux 0 w

theorem wordToBitsAux_eq (acc : Nat) (w : List Bool) :
    wordToBitsAux acc w = (acc <<< w.length) ||| wordToBits w := by
  induction w generalizing acc with
  | nil => simp [wordToBitsAux, wordToBits]
  | cons b rest ih =>
    unfold wordToBits
    simp only [wordToBitsAux, List.length_cons, Nat.zero_shiftLeft, Nat.zero_or]
    rw [ih ((acc <<< 1) ||| (if b then 1 else 0)), ih (if b then 1 else 0)]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h1 : rest.length ≤ j
    · by_cases h2 : rest.length + 1 ≤ j
      · have hge : 1 ≤ j - rest.length := by omega
        have hsub : j - rest.length - 1 = j - (rest.length + 1) := by omega
        have hbit : (if b then (1 : Nat) else 0).testBit (j - rest.length) = false := by
          cases b <;> exact testBit_lt_two_pow_false (k := 1) (by decide) hge
        simp [h1, h2, hge, hsub, hbit]
      · have hj : j = rest.length := by omega
        subst hj
        simp
    · have h2 : ¬ (rest.length + 1 ≤ j) := by omega
      simp [h1, h2]

theorem testBit_wordToBits (w : List Bool) (j : Nat) :
    (wordToBits w).testBit j =
      if h : j < w.length then w[w.length - 1 - j]'(by omega) else false := by
  induction w generalizing j with
  | nil => simp [wordToBits, wordToBitsAux]
  | cons b rest ih =>
    have hstep : wordToBits (b :: rest) = ((if b then 1 else 0) <<< rest.length) ||| wordToBits rest := by
      unfold wordToBits
      simp only [wordToBitsAux, Nat.zero_shiftLeft, Nat.zero_or]
      exact wordToBitsAux_eq _ rest
    rw [hstep, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    simp only [List.length_cons]
    by_cases hlt : j < rest.length
    · have hlt2 : j < rest.length + 1 := by omega
      have hge : ¬ (rest.length ≤ j) := by omega
      have hidx : rest.length - j = (rest.length - 1 - j) + 1 := by omega
      simp [hlt, hlt2, hge]
      simp [hidx]
    · by_cases heq : j = rest.length
      · subst heq
        cases b <;> simp
      · have hgt : rest.length < j := by omega
        have hge : rest.length ≤ j := by omega
        have hnot : ¬ (j < rest.length + 1) := by omega
        have h1 : (if b then (1 : Nat) else 0).testBit (j - rest.length) = false := by
          cases b <;> exact testBit_lt_two_pow_false (k := 1) (by decide) (by omega)
        simp [hlt, hge, hnot, h1]

theorem wordToBits_eq_sliceBits_of_extract {bits wlen i : Nat} {u : List Bool}
    (hi : i + u.length ≤ wlen)
    (hget : ∀ j (hj : j < u.length), (bitsWord bits wlen)[i + j]'(by simp; omega) = u[j]) :
    wordToBits u = sliceBits bits (wlen - i - u.length) u.length := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_wordToBits, testBit_sliceBits]
  by_cases hj : j < u.length
  · simp only [hj, ↓reduceDIte, decide_true, Bool.true_and]
    have hpos := hget (u.length - 1 - j) (by omega)
    rw [bitsWord_getElem] at hpos
    have hidx : wlen - 1 - (i + (u.length - 1 - j)) = wlen - i - u.length + j := by omega
    rw [hidx] at hpos
    exact hpos.symm
  · simp [hj]

theorem sweepLb_sound {bits ro2 la : Nat} {adj : NatBST (List Nat)} {u2 : Nat} :
    ∀ maxLb, sweepLb bits ro2 la adj u2 maxLb = true →
      ∀ lb, 1 ≤ lb → lb ≤ maxLb →
        sliceBits bits (ro2 + la + lb) la = u2 →
        hasAdjEdge adj (packFactor (sliceBits bits (ro2 + la + lb) la) la)
                       (packFactor (sliceBits bits (ro2 + la) lb) lb) = true := by
  intro maxLb
  induction maxLb with
  | zero => intro _ lb h1 h2; omega
  | succ m ih =>
    intro h lb h1 h2 heq
    unfold sweepLb at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : lb = m + 1
    · subst htop
      have hcur := h.1
      simp only [beq_iff_eq, heq, ↓reduceIte] at hcur
      simpa [heq] using hcur
    · exact ih h.2 lb h1 (by omega) heq

theorem sweepLa_sound {bits wlen ro2 : Nat} {adj : NatBST (List Nat)} :
    ∀ maxLa, sweepLa bits wlen ro2 adj maxLa = true →
      ∀ la lb, 1 ≤ la → la ≤ maxLa → 1 ≤ lb → lb ≤ wlen - ro2 - 2 * la →
        sliceBits bits (ro2 + la + lb) la = sliceBits bits ro2 la →
        hasAdjEdge adj (packFactor (sliceBits bits (ro2 + la + lb) la) la)
                       (packFactor (sliceBits bits (ro2 + la) lb) lb) = true := by
  intro maxLa
  induction maxLa with
  | zero => intro _ la _ h1 h2; omega
  | succ m ih =>
    intro h la lb h1 h2 h3 h4 heq
    unfold sweepLa at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : la = m + 1
    · subst htop
      exact sweepLb_sound _ h.1 lb h3 h4 heq
    · exact ih h.2 la lb h1 (by omega) h3 h4 heq

theorem sweepRo_sound {bits wlen : Nat} {adj : NatBST (List Nat)} :
    ∀ rem, sweepRo bits wlen adj rem = true →
      ∀ ro2 la lb, ro2 < rem → 1 ≤ la → 1 ≤ lb → ro2 + 2 * la + lb ≤ wlen →
        sliceBits bits (ro2 + la + lb) la = sliceBits bits ro2 la →
        hasAdjEdge adj (packFactor (sliceBits bits (ro2 + la + lb) la) la)
                       (packFactor (sliceBits bits (ro2 + la) lb) lb) = true := by
  intro rem
  induction rem with
  | zero => intro _ ro2 _ _ hlt; omega
  | succ n ih =>
    intro h ro2 la lb hlt h1 h2 hle heq
    unfold sweepRo at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : ro2 = n
    · subst htop
      exact sweepLa_sound _ h.1 la lb h1 (by omega) h2 (by omega) heq
    · exact ih h.2 ro2 la lb (by omega) h1 h2 hle heq

/-- Pack any finite binary word `u` as a `Nat` key matching `packFactor`. -/
def encWord (u : List Bool) : Nat :=
  packFactor (wordToBits u) u.length

/-- Completeness of `checkAdjComplete`: every `xyx` factor `u ++ v ++ u` (`u, v ≠ []`)
inside `bitsWord bits wlen` produces a verified edge in `adj`. -/
theorem hasAdjEdge_of_isFactor {bits wlen : Nat} {adj : NatBST (List Nat)}
    (hcomp : checkAdjComplete bits wlen adj = true)
    {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hfac : IsFactor (u ++ v ++ u) (bitsWord bits wlen)) :
    hasAdjEdge adj (encWord u) (encWord v) = true := by
  rw [isFactor_iff_exists_idx] at hfac
  rcases hfac with ⟨i, hi, hget⟩
  simp only [List.length_append, bitsWord_length] at hi
  have hlu : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hlv : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  let ro2 := wlen - i - (u.length + v.length + u.length)
  have hu1 : wordToBits u = sliceBits bits (ro2 + u.length + v.length) u.length := by
    have h1 := wordToBits_eq_sliceBits_of_extract (bits := bits) (wlen := wlen) (i := i) (u := u)
      (by omega) (fun j hj => by
        have hg := hget j (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj] at hg
        exact hg)
    have hro : wlen - i - u.length = ro2 + u.length + v.length := by omega
    rwa [hro] at h1
  have hv1 : wordToBits v = sliceBits bits (ro2 + u.length) v.length := by
    have h1 := wordToBits_eq_sliceBits_of_extract (bits := bits) (wlen := wlen)
      (i := i + u.length) (u := v) (by omega) (fun j hj => by
        have hg := hget (u.length + j) (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at hg
        have hsub : u.length + j - u.length = j := by omega
        have hidx : i + (u.length + j) = i + u.length + j := by omega
        simpa [hsub, hidx] using hg)
    have hro : wlen - (i + u.length) - v.length = ro2 + u.length := by omega
    rwa [hro] at h1
  have hu2 : wordToBits u = sliceBits bits ro2 u.length := by
    have h1 := wordToBits_eq_sliceBits_of_extract (bits := bits) (wlen := wlen)
      (i := i + u.length + v.length) (u := u) (by omega) (fun j hj => by
        have hg := hget (u.length + v.length + j) (by simp; omega)
        have hge : (u ++ v).length ≤ u.length + v.length + j := by simp
        rw [List.getElem_append_right hge] at hg
        have hsub : u.length + v.length + j - (u ++ v).length = j := by simp
        have hidx : i + (u.length + v.length + j) = i + u.length + v.length + j := by omega
        simpa [hsub, hidx] using hg)
    have hro : wlen - (i + u.length + v.length) - u.length = ro2 := by omega
    rwa [hro] at h1
  have hsw := sweepRo_sound wlen hcomp ro2 u.length v.length (by omega) hlu hlv (by omega)
    (hu1.symm.trans hu2)
  unfold encWord
  rw [hu1, hv1]
  exact hsw

theorem mem_keys_of_lookup_eq_some {α : Type} :
    ∀ (t : NatBST α) (key : Nat) (v : α), t.lookup key = some v → key ∈ t.keys
  | .leaf, _, _, h => by simp [NatBST.lookup] at h
  | .node k val l r, key, v, h => by
    unfold NatBST.lookup at h
    unfold NatBST.keys
    split at h
    · rename_i heq
      have hkeq : key = k := beq_iff_eq.mp heq
      subst hkeq
      exact List.mem_cons_self
    · split at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_keys_of_lookup_eq_some l key v h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_keys_of_lookup_eq_some r key v h))

theorem lookup_and_mem_of_hasAdjEdge {adj : NatBST (List Nat)} {ku kv : Nat}
    (h : hasAdjEdge adj ku kv = true) :
    ∃ outs, adj.lookup ku = some outs ∧ kv ∈ outs ∧ outs.contains kv = true := by
  unfold hasAdjEdge at h
  cases hlu : adj.lookup ku with
  | none => rw [hlu] at h; cases h
  | some outs =>
    rw [hlu] at h
    exact ⟨outs, rfl, List.contains_iff_mem.mp h, h⟩

/-- Pure-kernel soundness of `checkSharpTT4`. -/
theorem avoidsDigraph_TT4_of_checkSharp {bits wlen : Nat} {adj : NatBST (List Nat)}
    (hchk : checkSharpTT4 bits wlen adj = true) :
    AvoidsDigraph (TT 4) (bitsWord bits wlen) := by
  unfold checkSharpTT4 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcomp, hno⟩
  rintro ⟨h, hne, hadj⟩
  have he := fun (i j : Fin 4) (hij : i.val < j.val) =>
    hasAdjEdge_of_isFactor hcomp (hne i) (hne j) (hadj i j hij)
  rcases lookup_and_mem_of_hasAdjEdge (he 0 1 (by decide)) with ⟨o0, ho0, hm01, _⟩
  rcases lookup_and_mem_of_hasAdjEdge (he 0 2 (by decide)) with ⟨o0', ho0', _, hc02⟩
  rw [ho0] at ho0'; injection ho0' with hEq; subst hEq
  rcases lookup_and_mem_of_hasAdjEdge (he 0 3 (by decide)) with ⟨o0', ho0', _, hc03⟩
  rw [ho0] at ho0'; injection ho0' with hEq; subst hEq
  rcases lookup_and_mem_of_hasAdjEdge (he 1 2 (by decide)) with ⟨o1, ho1, hm12, _⟩
  rcases lookup_and_mem_of_hasAdjEdge (he 1 3 (by decide)) with ⟨o1', ho1', _, hc13⟩
  rw [ho1] at ho1'; injection ho1' with hEq; subst hEq
  rcases lookup_and_mem_of_hasAdjEdge (he 2 3 (by decide)) with ⟨o2, ho2, hm23, _⟩
  have hk0 : encWord (h 0) ∈ adj.keys := mem_keys_of_lookup_eq_some adj _ o0 ho0
  have h1 := List.all_eq_true.mp hno (encWord (h 0)) hk0
  rw [ho0] at h1
  have h2 := List.all_eq_true.mp h1 (encWord (h 1)) hm01
  rw [ho1] at h2
  have h3 := List.all_eq_true.mp h2 (encWord (h 2)) hm12
  rw [hc02] at h3
  simp only [↓reduceIte, ho2] at h3
  have h4 := List.all_eq_true.mp h3 (encWord (h 3)) hm23
  rw [hc03, hc13] at h4
  cases h4

/-- Pure-kernel soundness of `checkSharpTT5Minus` for all 6 non-adjacent deletions. -/
theorem avoidsDigraph_TT5Minus_of_checkSharp (omitIdx : Nat)
    (hidx : omitIdx = 1 ∨ omitIdx = 2 ∨ omitIdx = 3 ∨ omitIdx = 5 ∨ omitIdx = 6 ∨ omitIdx = 8)
    {bits wlen : Nat} {adj : NatBST (List Nat)}
    (hchk : checkSharpTT5Minus omitIdx bits wlen adj = true) :
    AvoidsDigraph (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2)
      (bitsWord bits wlen) := by
  unfold checkSharpTT5Minus at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcomp, hno⟩
  rintro ⟨h, hne, hadj⟩
  have he : ∀ i j : Fin 5, i.val < j.val →
      ¬ (i = (omitArcOfIdx omitIdx).1 ∧ j = (omitArcOfIdx omitIdx).2) →
      hasAdjEdge adj (encWord (h i)) (encWord (h j)) = true :=
    fun i j hlt hne' => hasAdjEdge_of_isFactor hcomp (hne i) (hne j) (hadj i j ⟨hlt, hne'⟩)
  have h01 : hasAdjEdge adj (encWord (h 0)) (encWord (h 1)) = true := by
    apply he 0 1 (by decide)
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h12 : hasAdjEdge adj (encWord (h 1)) (encWord (h 2)) = true := by
    apply he 1 2 (by decide)
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h23 : hasAdjEdge adj (encWord (h 2)) (encWord (h 3)) = true := by
    apply he 2 3 (by decide)
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h34 : hasAdjEdge adj (encWord (h 3)) (encWord (h 4)) = true := by
    apply he 3 4 (by decide)
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases lookup_and_mem_of_hasAdjEdge h01 with ⟨o0, ho0, hm01, _⟩
  rcases lookup_and_mem_of_hasAdjEdge h12 with ⟨o1, ho1, hm12, _⟩
  rcases lookup_and_mem_of_hasAdjEdge h23 with ⟨o2, ho2, hm23, _⟩
  rcases lookup_and_mem_of_hasAdjEdge h34 with ⟨o3, ho3, hm34, _⟩
  have hcont : ∀ (u v : Fin 5) (ou : List Nat), adj.lookup (encWord (h u)) = some ou →
      u.val < v.val → ¬ (u = (omitArcOfIdx omitIdx).1 ∧ v = (omitArcOfIdx omitIdx).2) →
      ou.contains (encWord (h v)) = true := by
    intro u v ou hou hlt hne'
    rcases lookup_and_mem_of_hasAdjEdge (he u v hlt hne') with ⟨ou', hou', _, hc⟩
    rw [hou] at hou'; injection hou' with hEq; subst hEq
    exact hc
  have hk0 : encWord (h 0) ∈ adj.keys := mem_keys_of_lookup_eq_some adj _ o0 ho0
  have hstep0 := List.all_eq_true.mp hno (encWord (h 0)) hk0
  rw [ho0] at hstep0
  have hstep1 := List.all_eq_true.mp hstep0 (encWord (h 1)) hm01
  rw [ho1] at hstep1
  have hstep2 := List.all_eq_true.mp hstep1 (encWord (h 2)) hm12
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
  · -- omit (0, 2)
    have hc03 := hcont 0 3 o0 ho0 (by decide) (by decide)
    have hc04 := hcont 0 4 o0 ho0 (by decide) (by decide)
    have hc13 := hcont 1 3 o1 ho1 (by decide) (by decide)
    have hc14 := hcont 1 4 o1 ho1 (by decide) (by decide)
    have hc24 := hcont 2 4 o2 ho2 (by decide) (by decide)
    simp only [bne_self_eq_false, Bool.not_false, Bool.true_or, ↓reduceIte, ho2] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (encWord (h 3)) hm23
    simp only [hc03, hc13, Bool.or_true, Bool.and_self, ↓reduceIte, ho3] at hstep3
    have hstep4 := List.all_eq_true.mp hstep3 (encWord (h 4)) hm34
    rw [hc04, hc14, hc24] at hstep4; simp at hstep4
  · -- omit (0, 3)
    have hc02 := hcont 0 2 o0 ho0 (by decide) (by decide)
    have hc04 := hcont 0 4 o0 ho0 (by decide) (by decide)
    have hc13 := hcont 1 3 o1 ho1 (by decide) (by decide)
    have hc14 := hcont 1 4 o1 ho1 (by decide) (by decide)
    have hc24 := hcont 2 4 o2 ho2 (by decide) (by decide)
    simp only [hc02, Bool.or_true, ↓reduceIte, ho2] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (encWord (h 3)) hm23
    simp only [bne_self_eq_false, Bool.not_false, Bool.true_or, hc13, Bool.or_true, Bool.and_self,
      ↓reduceIte, ho3] at hstep3
    have hstep4 := List.all_eq_true.mp hstep3 (encWord (h 4)) hm34
    rw [hc04, hc14, hc24] at hstep4; simp at hstep4
  · -- omit (0, 4)
    have hc02 := hcont 0 2 o0 ho0 (by decide) (by decide)
    have hc03 := hcont 0 3 o0 ho0 (by decide) (by decide)
    have hc13 := hcont 1 3 o1 ho1 (by decide) (by decide)
    have hc14 := hcont 1 4 o1 ho1 (by decide) (by decide)
    have hc24 := hcont 2 4 o2 ho2 (by decide) (by decide)
    simp only [hc02, Bool.or_true, ↓reduceIte, ho2] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (encWord (h 3)) hm23
    simp only [hc03, hc13, Bool.or_true, Bool.and_self, ↓reduceIte, ho3] at hstep3
    have hstep4 := List.all_eq_true.mp hstep3 (encWord (h 4)) hm34
    rw [hc14, hc24] at hstep4; simp at hstep4
  · -- omit (1, 3)
    have hc02 := hcont 0 2 o0 ho0 (by decide) (by decide)
    have hc03 := hcont 0 3 o0 ho0 (by decide) (by decide)
    have hc04 := hcont 0 4 o0 ho0 (by decide) (by decide)
    have hc14 := hcont 1 4 o1 ho1 (by decide) (by decide)
    have hc24 := hcont 2 4 o2 ho2 (by decide) (by decide)
    simp only [hc02, Bool.or_true, ↓reduceIte, ho2] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (encWord (h 3)) hm23
    simp only [hc03, Bool.or_true, bne_self_eq_false, Bool.not_false, Bool.true_or, Bool.and_self,
      ↓reduceIte, ho3] at hstep3
    have hstep4 := List.all_eq_true.mp hstep3 (encWord (h 4)) hm34
    rw [hc04, hc14, hc24] at hstep4; simp at hstep4
  · -- omit (1, 4)
    have hc02 := hcont 0 2 o0 ho0 (by decide) (by decide)
    have hc03 := hcont 0 3 o0 ho0 (by decide) (by decide)
    have hc04 := hcont 0 4 o0 ho0 (by decide) (by decide)
    have hc13 := hcont 1 3 o1 ho1 (by decide) (by decide)
    have hc24 := hcont 2 4 o2 ho2 (by decide) (by decide)
    simp only [hc02, Bool.or_true, ↓reduceIte, ho2] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (encWord (h 3)) hm23
    simp only [hc03, hc13, Bool.or_true, Bool.and_self, ↓reduceIte, ho3] at hstep3
    have hstep4 := List.all_eq_true.mp hstep3 (encWord (h 4)) hm34
    rw [hc04, hc24] at hstep4; simp at hstep4
  · -- omit (2, 4)
    have hc02 := hcont 0 2 o0 ho0 (by decide) (by decide)
    have hc03 := hcont 0 3 o0 ho0 (by decide) (by decide)
    have hc04 := hcont 0 4 o0 ho0 (by decide) (by decide)
    have hc13 := hcont 1 3 o1 ho1 (by decide) (by decide)
    have hc14 := hcont 1 4 o1 ho1 (by decide) (by decide)
    simp only [hc02, Bool.or_true, ↓reduceIte, ho2] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (encWord (h 3)) hm23
    simp only [hc03, hc13, Bool.or_true, Bool.and_self, ↓reduceIte, ho3] at hstep3
    have hstep4 := List.all_eq_true.mp hstep3 (encWord (h 4)) hm34
    rw [hc04, hc14] at hstep4; simp at hstep4

end XYXAvoid
