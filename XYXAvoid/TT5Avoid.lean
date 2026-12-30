/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TauSync
public import XYXAvoid.CertFastTables
public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertDomMS0
public import XYXAvoid.CertCase1
public import XYXAvoid.CertCase2P0
public import XYXAvoid.CertCase2P1
public import XYXAvoid.CertCase2P2
public import XYXAvoid.CertCase2P3
public import XYXAvoid.CertTT3LongTreesS3
public import XYXAvoid.CertTT3LongTreesAux
public import XYXAvoid.CertTT3LongInit
public import XYXAvoid.CertTT3LongS3P0
public import XYXAvoid.CertTT3LongS3P1
public import XYXAvoid.CertTT3LongS3P2
public import XYXAvoid.CertTT3LongS3P3
public import XYXAvoid.CertTT3LongS3P4
public import XYXAvoid.CertTT3LongS3P5
public import XYXAvoid.CertTT3LongS3P6
public import XYXAvoid.CertTT3LongS3P7
public import XYXAvoid.CertTT3LongMatch
public import XYXAvoid.CertTT3LongBases

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace XYXAvoid

/-!
# Unconditional Pure-Kernel Proof of `AvoidsDigraphInf (TT 5) U`

This module combines Cases 0, 1, 2, and 3+ (with ZERO `sorry`, ZERO `native_decide`,
ZERO external compute certificates, ZERO `CriticalExponent.lean`):
- **Case 0 (5 short)**: `no_tt5_5short` (in `TauSync.lean`, via 4-colouring).
- **Case 1 (4 short + 1 long)**: `no_tt5_case1` (via `domForSlot` at `end_len = 2`).
- **Case 2 (3 short + 2 long)**. The proof of `no_tt5_case2` uses the length-3 exclusion,
  an initial test at end length 0 and `case2Feasible` at end lengths 2, 3 and 4.
- **Case 3+ (`≥ 3` long)**: `no_tt3_3long` (9,018-state `K0 = 2` deterministic `(l0Sets, r0Sets)` 3-var closure +
  3,478 `br6` Base `X2 < 6` + exact `-φ` `fB5`-desub Base `X1 < 6` + 4,923 `bc0` → 2,439-state `K2 = 6` 2-var closure).
- **Conclusion**: `U_avoids_tt5 : AvoidsDigraphInf (TT 5) U` and `tt5_avoidable2 : Avoidable2 (TT 5)`.
-/

/-! ### Section 0: Verified Cache Equalities, Slice-Stitching, and Prefix/Suffix Coordinates -/

local instance : LawfulBEq ZPhiS where
  eq_of_beq {x y} h := by
    rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
    have h' : (a1 == a2 && b1 == b2) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1, h'.2]
  rfl {x} := by
    rcases x with ⟨a, b⟩
    show (a == a && b == b) = true
    simp

local instance : LawfulBEq ZIv where
  eq_of_beq {x y} h := by
    rcases x with ⟨l1, h1⟩; rcases y with ⟨l2, h2⟩
    have h' : (l1 == l2 && h1 == h2) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1, h'.2]
  rfl {x} := by
    rcases x with ⟨l, h⟩
    show (l == l && h == h) = true
    simp

private theorem getD_eq_getElem {α : Type*} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem getD_eq_default {α : Type*} (l : List α) (i : Nat) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

private theorem mem_of_eq {I : ZIv} {x y : ℝ} (h : I.mem x) (heq : x = y) : I.mem y :=
  heq ▸ h

private theorem or_shift_split {a b s t : Nat} :
    ((a <<< (s + t)) ||| (b <<< t)) = (((a <<< s) ||| b) <<< t) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
  by_cases ht : t ≤ i
  · by_cases hst : s + t ≤ i
    · have hs : s ≤ i - t := by omega
      have hsub : i - t - s = i - (s + t) := by omega
      simp [ht, hst, hs, hsub]
    · have hs : ¬ (s ≤ i - t) := by omega
      simp [ht, hst, hs]
  · have hst : ¬ (s + t ≤ i) := by omega
    simp [ht, hst]

private theorem typesTau_len_le {s p : List Bool} (h : (s, p) ∈ typesTau) :
    s.length ≤ 3 ∧ p.length ≤ 3 := by
  have hall : typesTau.all (fun (s, p) => s.length ≤ 3 && p.length ≤ 3) = true := by decide
  have he := (List.all_eq_true.mp hall) (s, p) h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact he

private theorem cylFast_eq (w : List (Fin 5)) : cylFast cylSmallTbl w = cyl w := by
  unfold cylFast
  cases h : cylSmallTbl.lookup (packB5 w) with
  | none => rfl
  | some r =>
    rcases exists_of_bstMatchesList cylSmall_tree_match h with ⟨e, hm, hk, hv⟩
    have he := beq_iff_eq.mp ((List.all_eq_true.mp cylSmall_vals_ok) e hm)
    have hw : e.1 = w := packB5_injective hk
    rw [← hv, he, hw]

private theorem fdecFast_eq (u : List (Fin 5)) : fdecFast fdecSmallTbl u = fdec u := by
  unfold fdecFast
  cases h : fdecSmallTbl.lookup (packB5 u) with
  | none => rfl
  | some r =>
    rcases exists_of_bstMatchesList fdecSmall_tree_match h with ⟨e, hm, hk, hv⟩
    have he := beq_iff_eq.mp ((List.all_eq_true.mp fdecSmall_vals_ok) e hm)
    have hu : e.1 = u := packB5_injective hk
    rw [← hv, he, hu]

private theorem tauDecFast_eq (u : List Bool) : tauDecFast tauDecPSTbl u = tauDec u := by
  unfold tauDecFast
  cases h : tauDecPSTbl.lookup (packBin u) with
  | none => rfl
  | some r =>
    rcases exists_of_bstMatchesList tauDecPS_tree_match h with ⟨e, hm, hk, hv⟩
    have he := beq_iff_eq.mp ((List.all_eq_true.mp tauDecPS_vals_ok) e hm)
    have hu : e.1 = u := packBin_injective hk
    rw [← hv, he, hu]

private theorem packASP_inj {a1 s1 p1 a2 s2 p2 : List Bool}
    (hs1 : s1.length ≤ 3) (hp1 : p1.length ≤ 3) (hs2 : s2.length ≤ 3) (hp2 : p2.length ≤ 3)
    (h : packASP a1 s1 p1 = packASP a2 s2 p2) : a1 = a2 ∧ s1 = s2 ∧ p1 = p2 := by
  unfold packASP at h
  rw [show 10 = 5 + 5 by rfl, or_shift_split, or_shift_split] at h
  have hlt := fun (w : List Bool) (hw : w.length ≤ 3) =>
    lt_of_lt_of_le (packBin_lt w) (Nat.pow_le_pow_right (by omega) (by omega : w.length + 1 ≤ 5))
  have h1 := shift_or_inj (s := 5) (hlt p1 hp1) (hlt p2 hp2) h
  have h2 := shift_or_inj (s := 5) (hlt s1 hs1) (hlt s2 hs2) h1.1
  exact ⟨packBin_injective h2.1, packBin_injective h2.2, packBin_injective h1.2⟩

private theorem domMS0_vals_all_ok :
    domMS0List.all (fun e =>
      e.1.2.1.length ≤ 3 && e.1.2.2.length ≤ 3 &&
      e.2 == (domMEnds e.1.1 e.1.2.1 e.1.2.2 [] [], domSEnds e.1.1 e.1.2.1 e.1.2.2 [] [])) = true := by
  unfold domMS0List
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨domMS0_vals_p0_ok, domMS0_vals_p1_ok⟩, domMS0_vals_p2_ok⟩, domMS0_vals_p3_ok⟩

private theorem domMS0Fast_eq {a s p : List Bool} (hs : s.length ≤ 3) (hp : p.length ≤ 3) :
    domMS0Fast domMS0Tbl a s p = (domMEnds a s p [] [], domSEnds a s p [] []) := by
  unfold domMS0Fast
  cases h : domMS0Tbl.lookup (packASP a s p) with
  | none => rfl
  | some r =>
    rcases exists_of_bstMatchesList domMS0_tree_match h with ⟨e, hm, hk, hv⟩
    have he := (List.all_eq_true.mp domMS0_vals_all_ok) e hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rcases packASP_inj he.1.1 he.1.2 hs hp hk with ⟨ha, hs', hp'⟩
    rw [← hv, he.2, ha, hs', hp']

private theorem domForSlot0Fast_eq (tup : List (List Bool)) (k : Nat) {s p : List Bool}
    (hs : s.length ≤ 3) (hp : p.length ≤ 3) :
    domForSlot0Fast domMS0Tbl tup k s p = domForSlot tup k s p [] [] := by
  have hgo : ∀ (ts : List (List Bool)) (idx : Nat) (acc : ZIv),
      domForSlot0FastGo domMS0Tbl k s p idx acc ts = domForSlotGo k s p [] [] idx acc ts := by
    intro ts
    induction ts with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro idx acc
      unfold domForSlot0FastGo domForSlotGo
      cases hemp : acc.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, domMS0Fast_eq hs hp]
        split_ifs <;> exact ih _ _
      · simp only [↓reduceIte]
  exact hgo tup 0 ZIv.fullDiff

private theorem l0Hulls_getD_eq {id : Nat} (hid : id < l0Sets.length) :
    l0Hulls.getD id ZIv.empty = ZIv.hull ((l0Sets.getD id []).map lcyl) := by
  have heq : l0Hulls = l0Sets.map (fun s => ZIv.hull (s.map lcyl)) := beq_iff_eq.mp l0Hulls_eq
  rw [heq, getD_eq_getElem _ _ _ (by simp [hid]), List.getElem_map, getD_eq_getElem _ _ _ hid]

private theorem r0Hulls_getD_eq {id : Nat} (hid : id < r0Sets.length) :
    r0Hulls.getD id ZIv.empty = ZIv.hull ((r0Sets.getD id []).map fun r => (cyl r).1) := by
  have heq : r0Hulls = r0Sets.map (fun s => ZIv.hull (s.map fun r => (cyl r).1)) := beq_iff_eq.mp r0Hulls_eq
  rw [heq, getD_eq_getElem _ _ _ (by simp [hid]), List.getElem_map, getD_eq_getElem _ _ _ hid]

private theorem feasible8Fast_eq (c01a c01b c02a c02b c12a c12b : List (Fin 5))
    {l0Id r0Id : Nat} (hl : l0Id < l0Sets.length) (hr : r0Id < r0Sets.length) :
    feasible8Fast cylSmallTbl c01a c01b c02a c02b c12a c12b
      (l0Hulls.getD l0Id ZIv.empty) (r0Hulls.getD r0Id ZIv.empty) =
    feasible8 c01a c01b c02a c02b c12a c12b (l0Sets.getD l0Id []) (r0Sets.getD r0Id []) := by
  unfold feasible8 feasible8Fast
  rw [l0Hulls_getD_eq hl, r0Hulls_getD_eq hr]
  simp only [cylFast_eq]
  simp only [cylFast, NatBST.lookup]
  rfl

private theorem list_all_congr {α : Type*} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem domMPre_eq (a s p : List Bool) (af al : List (Fin 5)) :
    domMPre ((tauLcov (a ++ s)).map lcyl) ((tauRcov (p ++ a)).map fun r => (cyl r).1)
      (cyl af).1 (lcyl al) = domMEnds a s p af al := by
  simp [domMPre, domMEnds, List.map_map, Function.comp_def]

private theorem domSPre_eq (a s p : List Bool) (af al : List (Fin 5)) :
    domSPre
      (ZIv.hull (((tauLcov s).map lcyl).map fun iv => ZIv.inter iv (cyl af).1))
      (ZIv.hull (((tauRcov p).map fun r => (cyl r).1).map fun iv => ZIv.inter iv (lcyl al)))
      ((tauDec (p ++ a ++ s)).map preSOne) (cyl af).1 (lcyl al) =
    domSEnds a s p af al := by
  simp only [domSPre, domSEnds, List.map_map, Function.comp_def]
  split_ifs
  · rfl
  · congr 1
    apply List.map_congr_left
    intro c _
    unfold preSOne
    cases hc : c.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hcyl : cyl c with ⟨Cc, lc⟩
      cases hce : Cc.isEmpty
      · simp only [hce, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, show ZIv.empty.isEmpty = true by decide]
    · simp only [↓reduceIte, show ZIv.empty.isEmpty = true by decide]

private theorem domForSlotPreGo_eq (tup : List (List Bool)) (k : Nat) (s p : List Bool)
    (af al : List (Fin 5)) (idx : Nat) (acc : ZIv) :
    domForSlotPreGo
      (ZIv.hull (((tauLcov s).map lcyl).map fun iv => ZIv.inter iv (cyl af).1))
      (ZIv.hull (((tauRcov p).map fun r => (cyl r).1).map fun iv => ZIv.inter iv (lcyl al)))
      (cyl af).1 (lcyl al) acc (preSlotGo k s p idx tup) =
    domForSlotGo k s p af al idx acc tup := by
  induction tup generalizing idx acc with
  | nil => rfl
  | cons a rest ih =>
    unfold preSlotGo domForSlotPreGo domForSlotGo
    by_cases hemp : acc.isEmpty = true
    · simp [hemp]
    · have hempf : acc.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : idx < k
      · simp only [hk, ↓reduceIte, domMPre_eq]
        exact ih (idx + 1) _
      · simp only [hk, ↓reduceIte, domSPre_eq]
        exact ih (idx + 1) _

private theorem domForSlotPre_eq (tup : List (List Bool)) (k : Nat) (s p : List Bool)
    (af al : List (Fin 5)) :
    domForSlotPre ((tauLcov s).map lcyl) ((tauRcov p).map fun r => (cyl r).1)
      (preSlotGo k s p 0 tup) (cyl af).1 (lcyl al) =
    domForSlot tup k s p af al :=
  domForSlotPreGo_eq tup k s p af al 0 ZIv.fullDiff

private theorem preSlotFast_eq {a s p : List Bool} (hs : s.length ≤ 3) (hp : p.length ≤ 3) :
    preSlotFast preSlotTbl a s p = preSlotRaw a s p := by
  unfold preSlotFast
  cases h : preSlotTbl.lookup (packASP a s p) with
  | none => rfl
  | some r =>
    rcases exists_of_bstMatchesList preSlot_tree_match h with ⟨e, hm, hk, hv⟩
    have he := (List.all_eq_true.mp preSlot_vals_ok) e hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rcases packASP_inj he.1.1 he.1.2 hs hp hk with ⟨ha, hs', hp'⟩
    rw [← hv, he.2, ha, hs', hp']

private theorem withPreSlotAux_eq {k : Nat} {s p : List Bool} (hs : s.length ≤ 3) (hp : p.length ≤ 3) :
    ∀ (ts : List (List Bool)) (idx : Nat) (acc : List PreSlotItem) (cont : List PreSlotItem → Bool),
      withPreSlotAux preSlotTbl k s p idx acc cont ts = cont (acc.reverse ++ preSlotGo k s p idx ts)
  | [], _, acc, cont => by simp [withPreSlotAux, preSlotGo]
  | a :: rest, idx, acc, cont => by
    unfold withPreSlotAux preSlotGo
    rw [preSlotFast_eq hs hp]
    unfold preSlotRaw
    dsimp only
    rw [withPreSlotAux_eq hs hp rest (idx + 1)]
    simp [List.append_assoc]

private theorem killX2DesubFast_eq :
    ∀ (fuel : Nat) (l0 r0 l1 r1 : List (Fin 5)) (D : ZIv),
      killX2DesubFast shortsB5ShiftLit typesB5ShiftLit fuel l0 r0 l1 r1 D =
      killX2Desub fuel l0 r0 l1 r1 D
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, l0, r0, l1, r1, D => by
    unfold killX2DesubFast killX2Desub
    rw [beq_iff_eq.mp shortsB5ShiftLit_eq, beq_iff_eq.mp typesB5ShiftLit_eq, List.all_map, List.all_map]
    refine congrArg₂ Bool.and ?_ ?_
    · apply list_all_congr; intro x2 _; rfl
    · apply list_all_congr; intro sp _
      rcases sp with ⟨s, p⟩
      dsimp only [Function.comp_def]
      cases flcov (l0 ++ s) with
      | nil => rfl
      | cons l0h l0t =>
        cases frcov (p ++ r0) with
        | nil => rfl
        | cons r0h r0t =>
          cases flcov (l1 ++ s) with
          | nil => rfl
          | cons l1h l1t =>
            cases frcov (p ++ r1) with
            | nil => rfl
            | cons r1h r1t =>
              simp only [List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              apply list_all_congr; intro nl0 _
              apply list_all_congr; intro nr0 _
              apply list_all_congr; intro nl1 _
              apply list_all_congr; intro nr1 _
              split_ifs
              · rfl
              · rfl
              · exact killX2DesubFast_eq fuel nl0 nr0 nl1 nr1 _

private theorem l0SetsAt_eq {id : Nat} (h : id < l0Sets.length) : l0SetsAt id = l0Sets.getD id [] :=
  beq_iff_eq.mp ((List.all_eq_true.mp l0SetsAt_ok) id (List.mem_range.mpr h))

private theorem r0SetsAt_eq {id : Nat} (h : id < r0Sets.length) : r0SetsAt id = r0Sets.getD id [] :=
  beq_iff_eq.mp ((List.all_eq_true.mp r0SetsAt_ok) id (List.mem_range.mpr h))

private theorem l0HullsAt_eq {id : Nat} (h : id < l0Sets.length) : l0HullsAt id = l0Hulls.getD id ZIv.empty := by
  have hlen : l0Hulls.length = l0Sets.length := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp l0HullsAt_ok) id (List.mem_range.mpr (by omega)))

private theorem r0HullsAt_eq {id : Nat} (h : id < r0Sets.length) : r0HullsAt id = r0Hulls.getD id ZIv.empty := by
  have hlen : r0Hulls.length = r0Sets.length := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp r0HullsAt_ok) id (List.mem_range.mpr (by omega)))

private theorem checkCase1SliceFast_eq (tt4Slice : List (List (List Bool))) :
    checkCase1SliceFast domMS0Tbl preSlotTbl ends2IvsLit typesTauIvsLit tt4Slice =
    checkCase1Slice domMS0Tbl (genFacsB5 2) tt4Slice := by
  unfold checkCase1SliceFast checkCase1Slice
  rw [beq_iff_eq.mp ends2IvsLit_eq, beq_iff_eq.mp typesTauIvsLit_eq,
      show ([0, 1, 2, 3, 4] : List Nat) = List.range 5 by rfl]
  apply list_all_congr; intro tup _
  apply list_all_congr; intro k _
  rw [List.all_map]
  apply list_all_congr; intro tp htp
  rcases tp with ⟨s, p⟩
  rcases typesTau_len_le htp with ⟨hs3, hp3⟩
  dsimp only [Function.comp_def]
  split_ifs
  · rfl
  · rw [withPreSlotAux_eq hs3 hp3]
    simp only [List.reverse_nil, List.nil_append, List.all_map, Function.comp_def]
    apply list_all_congr; intro af _
    cases hLs : ZIv.hull (((tauLcov s).map lcyl).map fun iv => ZIv.inter iv (cyl af).1) with
    | mk lsLo lsHi =>
      dsimp only
      apply list_all_congr; intro al _
      rw [← hLs, domForSlotPreGo_eq]; rfl

private theorem getSSolsFast_complete {m x : List (Fin 5)} (hm1 : 1 ≤ m.length) (hm11 : m.length ≤ 11)
    (hx : x ≠ []) (hocc : IsFactorInf (x ++ m ++ x) b5) :
    x ∈ getSSolsFast sSolsTree m := by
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
  have hget := getSSols_complete hm1 hm11 hx hocc
  unfold getSSols at hget
  have hm_ne_b : m.isEmpty = false := by cases m with | nil => exact absurd rfl hm_ne | cons _ _ => rfl
  rw [hm_ne_b, isFactorInf_b5_cylNonEmpty hm_fac, hlu] at hget
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hget
  unfold getSSolsFast; rw [hlu]; exact hget

private theorem case1_all_ok : checkCase1Slice domMS0Tbl (genFacsB5 2) tt4List = true := by
  rw [← checkCase1SliceFast_eq]
  have hsp : tt4List = tt4List.take 79 ++ tt4List.drop 79 := (List.take_append_drop 79 tt4List).symm
  unfold checkCase1SliceFast; rw [hsp, List.all_append, Bool.and_eq_true]
  exact ⟨case1_p0_ok, case1_p1_ok⟩

private theorem case2_all_ok :
    checkCase2SliceFast cylSmallTbl domMS0Tbl preSlotTbl tauDecPSTbl ends2IvsLit typesTauIvsLit tt3List = true := by
  have h1 : tt3List.drop 248 = (tt3List.drop 248).take 124 ++ tt3List.drop 372 := by
    have := (List.take_append_drop 124 (tt3List.drop 248)).symm; rwa [List.drop_drop] at this
  have h2 : tt3List.drop 124 = (tt3List.drop 124).take 124 ++ tt3List.drop 248 := by
    have := (List.take_append_drop 124 (tt3List.drop 124)).symm; rwa [List.drop_drop] at this
  have hsp : tt3List = tt3List.take 124 ++ ((tt3List.drop 124).take 124 ++
      ((tt3List.drop 248).take 124 ++ tt3List.drop 372)) := by
    rw [← h1, ← h2, List.take_append_drop]
  unfold checkCase2SliceFast
  rw [hsp, List.all_append, List.all_append, List.all_append,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨case2_p0_ok, case2_p1_ok, case2_p2_ok, case2_p3_ok⟩

private theorem init8_all_ok :
    checkInit8Slice cylSmallTbl tauDecPSTbl l0Hulls r0Hulls l0InitIdx r0InitIdx s3Tree typesTau = true := by
  have h1 : typesTau.drop 28 = (typesTau.drop 28).take 14 ++ typesTau.drop 42 := by
    have := (List.take_append_drop 14 (typesTau.drop 28)).symm; rwa [List.drop_drop] at this
  have h2 : typesTau.drop 14 = (typesTau.drop 14).take 14 ++ typesTau.drop 28 := by
    have := (List.take_append_drop 14 (typesTau.drop 14)).symm; rwa [List.drop_drop] at this
  have hsp : typesTau = typesTau.take 14 ++ ((typesTau.drop 14).take 14 ++
      ((typesTau.drop 28).take 14 ++ typesTau.drop 42)) := by
    rw [← h1, ← h2, List.take_append_drop]
  unfold checkInit8Slice
  rw [hsp, List.all_append, List.all_append, List.all_append,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨init8_p0_ok, init8_p1_ok, init8_p2_ok, init8_p3_ok⟩

private theorem s3List_all_ok :
    checkS3SliceFast cylSmallTbl fdecSmallTbl shortsB5ShiftLit shortsB5Lit shortsB5Len3Lit typesB5ShiftLit
      l0Sets.length r0Sets.length l0SetsAt r0SetsAt l0HullsAt r0HullsAt l0StepIdx r0StepIdx
      sSolsTree s3Tree br6Tree bc0Tree s3List = true := by
  unfold s3List checkS3SliceFast
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨s3_slice0_ok, s3_slice1_ok⟩, s3_slice2_ok⟩, s3_slice3_ok⟩,
           s3_slice4_ok⟩, s3_slice5_ok⟩, s3_slice6_ok⟩, s3_slice7_ok⟩

private theorem br6_x2_all_ok : checkBr6X2Slice sSolsTree br6List = true := by
  unfold br6List checkBr6X2Slice; rw [List.all_append, Bool.and_eq_true]
  exact ⟨br6_x2_p0_ok, br6_x2_p1_ok⟩

private theorem bc0_to_s2_all_ok : checkBC0ToS2Slice fdecSmallTbl s2Tree bc0List = true := by
  unfold bc0List checkBC0ToS2Slice
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨bc0_to_s2_p0_ok, bc0_to_s2_p1_ok⟩, bc0_to_s2_p2_ok⟩, bc0_to_s2_p3_ok⟩

private theorem s2_all_ok : checkS2Slice fdecSmallTbl sSolsTree s2Tree s2List = true := by
  unfold s2List checkS2Slice; rw [List.all_append, Bool.and_eq_true]
  exact ⟨s2_p0_ok, s2_p1_ok⟩

private theorem b5_occ_prefix_cyl {X af : List (Fin 5)} {p₁ : ℕ}
    (hpref : af <+: X) (hocc : ∀ j (hj : j < X.length), b5 (p₁ + j) = X[j]) :
    (cyl af).1.mem (lambda' (prefixOf b5 p₁)) := by
  rcases hpref with ⟨t, rfl⟩
  exact (b5_occ_mem_cyl (fun j hj => by
    have h := hocc j (by simp; omega)
    rwa [List.getElem_append_left hj] at h)).1

private theorem b5_occ_suffix_lcyl {X al : List (Fin 5)} {p₁ p₂ : ℕ}
    (hsuf : al <:+ X) (hlen : X.length = p₂ - p₁) (hle : p₁ ≤ p₂)
    (hocc : ∀ j (hj : j < X.length), b5 (p₁ + j) = X[j]) :
    (lcyl al).mem (lambda' (prefixOf b5 p₂)) := by
  rcases hsuf with ⟨pre, rfl⟩
  have h1 : p₁ + pre.length + al.length = p₂ := by simp at hlen; omega
  have hal : ∀ j (hj : j < al.length), b5 (p₁ + pre.length + j) = al[j] := fun j hj => by
    have h := hocc (pre.length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  have hm := b5_occ_mem_lcyl hal
  rwa [h1] at hm

private theorem isFactorInf_sub {α : Type*} {u v w : List α} {W : ℕ → α}
    (h : IsFactorInf (u ++ v ++ w) W) : IsFactorInf v W := by
  rcases h with ⟨q, hq⟩
  refine ⟨q + u.length, fun j hj => ?_⟩
  have h' := hq (u.length + j) (by simp; omega)
  rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h'
  simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h'

private theorem isFactorInf_left {α : Type*} {u v : List α} {W : ℕ → α}
    (h : IsFactorInf (u ++ v) W) : IsFactorInf u W := by
  rcases h with ⟨q, hq⟩
  exact ⟨q, fun j hj => by have h' := hq j (by simp; omega); rwa [List.getElem_append_left hj] at h'⟩

private theorem isFactorInf_right {α : Type*} {u v : List α} {W : ℕ → α}
    (h : IsFactorInf (u ++ v) W) : IsFactorInf v W := by
  rcases h with ⟨q, hq⟩
  refine ⟨q + u.length, fun j hj => ?_⟩
  have h' := hq (u.length + j) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at h'
  simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h'

/-! ### Section 1: Soundness of `domMEnds`, `domSEnds`, `domForSlot`, and Case 1 (`no_tt5_case1`) -/

/-- Exact `tau` extraction of `a ++ u ++ a` (`16 ≤ |u|`) in `U`. -/
theorem tau_extract_aua {a u : List Bool} {X : List (Fin 5)}
    (hu16 : 16 ≤ u.length)
    (hXfac : IsFactorInf X b5)
    (hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u)
    (hocc : IsFactorInf (a ++ u ++ a) U) :
    ∃ p₁ p₂ : ℕ, ∃ l r : List (Fin 5),
      p₁ + 3 ≤ p₂ ∧ X.length = p₂ - p₁ ∧
      (∀ j (hj : j < X.length), b5 (p₁ + j) = X[j]) ∧
      l ∈ tauLcov (a ++ sTau u) ∧ l.length ≤ p₁ ∧
      (∀ j (hj : j < l.length), b5 (p₁ - l.length + j) = l[j]) ∧
      r ∈ tauRcov (pTau u ++ a) ∧
      (∀ j (hj : j < r.length), b5 (p₂ + j) = r[j]) ∧
      IsFactorInf (l ++ X ++ r) b5 := by
  rcases hocc with ⟨q, hq⟩
  have hu_occ : ∀ j (hj : j < u.length), U (q + a.length + j) = u[j] := fun j hj => by
    have h := hq (a.length + j) (by simp; omega)
    rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  rcases tau_sync_factor hu16 hu_occ with
    ⟨p₁, p₂, X', _, hs3, hp3, hp12, hb1, hb2, hX'len, hX'occ, hu_eq'⟩
  have hXeq : X' = X := tau_sync_core_unique ⟨p₁, hX'occ⟩ hXfac (hu_eq'.symm.trans hu_eq)
  subst X'
  have has_occ : ∀ j (hj : j < (a ++ sTau u).length), U (q + j) = (a ++ sTau u)[j] := by
    intro j hj
    by_cases h1 : j < a.length
    · rw [List.getElem_append_left h1]
      have h := hq j (by simp; omega)
      rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left h1] at h; exact h
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - a.length < (sTau u).length := by simp at hj; omega
      have hidx : q + j = q + a.length + (j - a.length) := by omega
      rw [hidx, hu_occ _ (by omega)]
      rw [getElem_eq_of_eq hu_eq]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases tau_lcov_step (by simp; omega : q + (a ++ sTau u).length = tauStart p₁) has_occ with
    ⟨l, hl_mem, hl_le, hl_occ⟩
  have hpa_occ : ∀ j (hj : j < (pTau u ++ a).length), U (tauStart p₂ + j) = (pTau u ++ a)[j] := by
    intro j hj
    by_cases h1 : j < (pTau u).length
    · rw [List.getElem_append_left h1]
      have hidx : tauStart p₂ + j = q + a.length + (u.length - (pTau u).length + j) := by omega
      rw [hidx, hu_occ _ (by omega)]
      have hlen_u := congrArg List.length hu_eq
      simp only [List.length_append] at hlen_u
      rw [getElem_eq_of_eq hu_eq]
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    · rw [List.getElem_append_right (by omega)]
      have hidx : tauStart p₂ + j = q + (a.length + u.length + (j - (pTau u).length)) := by omega
      rw [hidx]
      have h := hq (a.length + u.length + (j - (pTau u).length)) (by simp at hj ⊢; omega)
      have hge : (a ++ u).length ≤ a.length + u.length + (j - (pTau u).length) := by simp
      rw [List.getElem_append_right hge] at h
      have hsub : a.length + u.length + (j - (pTau u).length) - (a ++ u).length = j - (pTau u).length := by simp
      rw [getElem_idx_eq hsub] at h; exact h
  rcases tau_rcov_step hpa_occ with ⟨r, hr_mem, hr_occ⟩
  refine ⟨p₁, p₂, l, r, hp12, hX'len, hX'occ, hl_mem, hl_le, hl_occ, hr_mem, hr_occ, ?_⟩
  refine ⟨p₁ - l.length, fun j hj => ?_⟩
  by_cases h1 : j < l.length
  · rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left h1]; exact hl_occ j h1
  · by_cases h2 : j < l.length + X.length
    · rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : p₁ - l.length + j = p₁ + (j - l.length) := by omega
      rw [hidx]; exact hX'occ (j - l.length) (by omega)
    · rw [List.getElem_append_right (by simp; omega)]
      have hsub : j - (l ++ X).length = j - l.length - X.length := by simp; omega
      rw [getElem_idx_eq hsub]
      have hidx : p₁ - l.length + j = p₂ + (j - l.length - X.length) := by omega
      rw [hidx]; exact hr_occ _ (by simp at hj; omega)

/-- Exact `tau` extraction of `u ++ a ++ u` (`16 ≤ |u|`, `a ≠ []`) in `U`. -/
theorem tau_extract_uau {a u : List Bool} {X : List (Fin 5)}
    (ha : a ≠ []) (hu16 : 16 ≤ u.length)
    (hXfac : IsFactorInf X b5)
    (hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u)
    (hocc : IsFactorInf (u ++ a ++ u) U) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, ∃ l c r : List (Fin 5),
      p₁ + 3 ≤ p₂ ∧ p₂ < p₃ ∧ p₃ + 3 ≤ p₄ ∧
      X.length = p₂ - p₁ ∧ c.length = p₃ - p₂ ∧ X.length = p₄ - p₃ ∧
      (∀ j (hj : j < X.length), b5 (p₁ + j) = X[j]) ∧
      (∀ j (hj : j < c.length), b5 (p₂ + j) = c[j]) ∧
      (∀ j (hj : j < X.length), b5 (p₃ + j) = X[j]) ∧
      l ∈ tauLcov (sTau u) ∧ l.length ≤ p₁ ∧
      (∀ j (hj : j < l.length), b5 (p₁ - l.length + j) = l[j]) ∧
      c ∈ tauDec (pTau u ++ a ++ sTau u) ∧ c ≠ [] ∧
      r ∈ tauRcov (pTau u) ∧
      (∀ j (hj : j < r.length), b5 (p₄ + j) = r[j]) ∧
      IsFactorInf (l ++ X ++ c ++ X ++ r) b5 := by
  rcases hocc with ⟨q, hq⟩
  have hu1_occ : ∀ j (hj : j < u.length), U (q + j) = u[j] := fun j hj => by
    have h := hq j (by simp; omega)
    rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left hj] at h; exact h
  have hu2_occ : ∀ j (hj : j < u.length), U (q + u.length + a.length + j) = u[j] := fun j hj => by
    have h := hq (u.length + a.length + j) (by simp; omega)
    have hge : (u ++ a).length ≤ u.length + a.length + j := by simp
    rw [List.getElem_append_right hge] at h
    have hsub : u.length + a.length + j - (u ++ a).length = j := by simp
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  rcases tau_sync_factor hu16 hu1_occ with ⟨p₁, p₂, X1, _, hs3, hp3, hp12, hb1, hb2, hX1len, hX1occ, hu_eq1⟩
  rcases tau_sync_factor hu16 hu2_occ with ⟨p₃, p₄, X2, _, _, _, hp34, hb3, hb4, hX2len, hX2occ, hu_eq2⟩
  have hX1eq : X1 = X := tau_sync_core_unique ⟨p₁, hX1occ⟩ hXfac (hu_eq1.symm.trans hu_eq)
  have hX2eq : X2 = X := tau_sync_core_unique ⟨p₃, hX2occ⟩ hXfac (hu_eq2.symm.trans hu_eq)
  subst X1 X2
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  have hp23 : p₂ < p₃ := by
    have hbl : tauStart p₂ < tauStart p₃ := by omega
    by_contra hge
    have := tauStart_strictMono.monotone (Nat.le_of_not_lt hge); omega
  have hmid_occ : ∀ j (hj : j < (pTau u ++ a ++ sTau u).length),
      U (tauStart p₂ + j) = (pTau u ++ a ++ sTau u)[j] := by
    intro j hj
    by_cases h1 : j < (pTau u).length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      have hidx : tauStart p₂ + j = q + (u.length - (pTau u).length + j) := by omega
      rw [hidx, hu1_occ _ (by omega)]
      have hlen_u := congrArg List.length hu_eq; simp only [List.length_append] at hlen_u
      rw [getElem_eq_of_eq hu_eq]
      rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · by_cases h2 : j < (pTau u).length + a.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        have hidx : tauStart p₂ + j = q + (u.length + (j - (pTau u).length)) := by omega
        rw [hidx]
        have h := hq (u.length + (j - (pTau u).length)) (by simp; omega)
        rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
        simpa [Nat.add_sub_cancel_left] using h
      · rw [List.getElem_append_right (by simp; omega)]
        have hj' : j - (pTau u ++ a).length < (sTau u).length := by simp at hj ⊢; omega
        have hidx : tauStart p₂ + j = q + u.length + a.length + (j - (pTau u ++ a).length) := by simp; omega
        rw [hidx, hu2_occ _ (by omega)]
        rw [getElem_eq_of_eq hu_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases tau_dec_step (le_of_lt hp23) (by simp; omega : tauStart p₂ + (pTau u ++ a ++ sTau u).length = tauStart p₃) hmid_occ with
    ⟨hc_mem, hc_len, hc_occ⟩
  set c := List.ofFn (fun i : Fin (p₃ - p₂) => b5 (p₂ + i.val))
  have hs_occ : ∀ j (hj : j < (sTau u).length), U (q + j) = (sTau u)[j] := fun j hj => by
    rw [hu1_occ j (by omega)]
    rw [getElem_eq_of_eq hu_eq]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
  rcases tau_lcov_step (by omega : q + (sTau u).length = tauStart p₁) hs_occ with ⟨l, hl_mem, hl_le, hl_occ⟩
  have hp_occ : ∀ j (hj : j < (pTau u).length), U (tauStart p₄ + j) = (pTau u)[j] := fun j hj => by
    have hidx : tauStart p₄ + j = q + u.length + a.length + (u.length - (pTau u).length + j) := by omega
    rw [hidx, hu2_occ _ (by omega)]
    have hlen_u := congrArg List.length hu_eq; simp only [List.length_append] at hlen_u
    rw [getElem_eq_of_eq hu_eq]
    rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
  rcases tau_rcov_step hp_occ with ⟨r, hr_mem, hr_occ⟩
  refine ⟨p₁, p₂, p₃, p₄, l, c, r, hp12, hp23, hp34, hX1len, hc_len, hX2len, hX1occ, hc_occ, hX2occ,
    hl_mem, hl_le, hl_occ, hc_mem, List.ne_nil_of_length_pos (by omega), hr_mem, hr_occ, ?_⟩
  refine ⟨p₁ - l.length, fun j hj => ?_⟩
  by_cases h1 : j < l.length
  · have hrew : l ++ X ++ c ++ X ++ r = l ++ (X ++ c ++ X ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrew, List.getElem_append_left h1]; exact hl_occ j h1
  · by_cases h2 : j < l.length + X.length
    · have hrew : l ++ X ++ c ++ X ++ r = l ++ (X ++ (c ++ X ++ r)) := by simp [List.append_assoc]
      rw [getElem_eq_of_eq hrew, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : p₁ - l.length + j = p₁ + (j - l.length) := by omega
      rw [hidx]; exact hX1occ (j - l.length) (by omega)
    · by_cases h3 : j < l.length + X.length + c.length
      · have hrew : l ++ X ++ c ++ X ++ r = (l ++ X) ++ (c ++ (X ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
        have hsub : j - (l ++ X).length = j - l.length - X.length := by simp; omega
        rw [getElem_idx_eq hsub]
        have hidx : p₁ - l.length + j = p₂ + (j - l.length - X.length) := by omega
        rw [hidx]; exact hc_occ (j - l.length - X.length) (by omega)
      · by_cases h4 : j < l.length + X.length + c.length + X.length
        · have hrew : l ++ X ++ c ++ X ++ r = (l ++ X ++ c) ++ (X ++ r) := by simp [List.append_assoc]
          rw [getElem_eq_of_eq hrew, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
          have hsub : j - (l ++ X ++ c).length = j - l.length - X.length - c.length := by simp; omega
          rw [getElem_idx_eq hsub]
          have hidx : p₁ - l.length + j = p₃ + (j - l.length - X.length - c.length) := by omega
          rw [hidx]; exact hX2occ (j - l.length - X.length - c.length) (by omega)
        · rw [List.getElem_append_right (by simp; omega)]
          have hsub : j - (l ++ X ++ c ++ X).length = j - l.length - X.length - c.length - X.length := by simp; omega
          rw [getElem_idx_eq hsub]
          have hidx : p₁ - l.length + j = p₄ + (j - l.length - X.length - c.length - X.length) := by omega
          rw [hidx]; exact hr_occ _ (by simp at hj; omega)

theorem domMEnds_sound {a u : List Bool} {X af al : List (Fin 5)}
    (hu16 : 16 ≤ u.length) (hXfac : IsFactorInf X b5)
    (hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u)
    (haf : af <+: X) (hal : al <:+ X)
    (hocc : IsFactorInf (a ++ u ++ a) U) :
    (domMEnds a (sTau u) (pTau u) af al).mem (lambda' X) := by
  rcases tau_extract_aua hu16 hXfac hu_eq hocc with
    ⟨p₁, p₂, l, r, hp12, hXlen, hXocc, hl_mem, hl_le, hl_occ, hr_mem, hr_occ, _⟩
  have hx1_l : (lcyl l).mem (lambda' (prefixOf b5 p₁)) := by
    have h := b5_occ_mem_lcyl hl_occ; rwa [Nat.sub_add_cancel hl_le] at h
  have hx1_af : (cyl af).1.mem (lambda' (prefixOf b5 p₁)) := b5_occ_prefix_cyl haf hXocc
  have hx2_r : (cyl r).1.mem (lambda' (prefixOf b5 p₂)) := (b5_occ_mem_cyl hr_occ).1
  have hx2_al : (lcyl al).mem (lambda' (prefixOf b5 p₂)) := b5_occ_suffix_lcyl hal hXlen (by omega) hXocc
  have hLa : (ZIv.hull ((tauLcov (a ++ sTau u)).map fun l => ZIv.inter (lcyl l) (cyl af).1)).mem
      (lambda' (prefixOf b5 p₁)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨l, hl_mem, rfl⟩) (ZIv.mem_inter hx1_l hx1_af)
  have hRa : (ZIv.hull ((tauRcov (pTau u ++ a)).map fun r => ZIv.inter (cyl r).1 (lcyl al))).mem
      (lambda' (prefixOf b5 p₂)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨r, hr_mem, rfl⟩) (ZIv.mem_inter hx2_r hx2_al)
  have hstep : lambda' (prefixOf b5 p₂) = lambda' (prefixOf b5 p₁) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hXocc; rwa [show p₁ + X.length = p₂ by omega] at h
  unfold domMEnds
  convert ZIv.mem_sub hRa hLa using 1; linarith

theorem domSEnds_sound {a u : List Bool} {X af al : List (Fin 5)}
    (ha : a ≠ []) (hu16 : 16 ≤ u.length) (hXfac : IsFactorInf X b5)
    (hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u)
    (haf : af <+: X) (hal : al <:+ X)
    (hocc : IsFactorInf (u ++ a ++ u) U) :
    (domSEnds a (sTau u) (pTau u) af al).mem (lambda' X) := by
  rcases tau_extract_uau ha hu16 hXfac hu_eq hocc with
    ⟨p₁, p₂, p₃, p₄, l, c, r, hp12, hp23, hp34, hXlen1, hclen, hXlen2,
     hX1occ, hc_occ, hX2occ, hl_mem, hl_le, hl_occ, hc_mem, hc_ne, hr_mem, hr_occ, hbig⟩
  have hLs : (ZIv.hull ((tauLcov (sTau u)).map fun l => ZIv.inter (lcyl l) (cyl af).1)).mem
      (lambda' (prefixOf b5 p₁)) := by
    have hx1_l : (lcyl l).mem (lambda' (prefixOf b5 p₁)) := by
      have h := b5_occ_mem_lcyl hl_occ; rwa [Nat.sub_add_cancel hl_le] at h
    exact ZIv.mem_hull (List.mem_map.mpr ⟨l, hl_mem, rfl⟩) (ZIv.mem_inter hx1_l (b5_occ_prefix_cyl haf hX1occ))
  have hRp : (ZIv.hull ((tauRcov (pTau u)).map fun r => ZIv.inter (cyl r).1 (lcyl al))).mem
      (lambda' (prefixOf b5 p₄)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
      (ZIv.mem_inter (b5_occ_mem_cyl hr_occ).1 (b5_occ_suffix_lcyl hal hXlen2 (by omega) hX2occ))
  rcases b5_occ_mem_cyl hc_occ with ⟨hCc, hlc⟩
  have hLc : ((cyl c).1.addPt (cyl c).2).mem (lambda' (prefixOf b5 p₃)) := by
    have h := b5_occ_mem_lcyl hc_occ; rwa [show p₂ + c.length = p₃ by omega] at h
  have hCcAl : (ZIv.inter (cyl c).1 (lcyl al)).mem (lambda' (prefixOf b5 p₂)) :=
    ZIv.mem_inter hCc (b5_occ_suffix_lcyl hal hXlen1 (by omega) hX1occ)
  have hLcAf : (ZIv.inter ((cyl c).1.addPt (cyl c).2) (cyl af).1).mem (lambda' (prefixOf b5 p₃)) :=
    ZIv.mem_inter hLc (b5_occ_prefix_cyl haf hX2occ)
  have he2 : lambda' (prefixOf b5 p₂) = lambda' (prefixOf b5 p₁) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hX1occ; rwa [show p₁ + X.length = p₂ by omega] at h
  have he3 : lambda' (prefixOf b5 p₃) = lambda' (prefixOf b5 p₂) + lambda' c := by
    have h := lambdaPrime_prefixOf_occ hc_occ; rwa [show p₂ + c.length = p₃ by omega] at h
  have he4 : lambda' (prefixOf b5 p₄) = lambda' (prefixOf b5 p₃) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hX2occ; rwa [show p₃ + X.length = p₄ by omega] at h
  have hI0 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hCcAl hLs) (by linarith : _ = lambda' X))
    (mem_of_eq (ZIv.mem_sub hRp hLcAf) (by linarith : _ = lambda' X))
  have hI1 := ZIv.mem_inter hI0
    (mem_of_eq (ZIv.mem_subPt (ZIv.mem_sub hLcAf hLs) (pt := (cyl c).2)) (by linarith [hlc] : _ = lambda' X))
  have hI2 := ZIv.mem_inter hI1
    (mem_of_eq (ZIv.mem_subPt (ZIv.mem_sub hRp hCcAl) (pt := (cyl c).2)) (by linarith [hlc] : _ = lambda' X))
  have hXne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hXcX : IsFactorInf (X ++ c ++ X) b5 := isFactorInf_sub (by simpa [List.append_assoc] using hbig)
  rcases b5_uvu_opposite_signs hXne hc_ne hXcX with ⟨_, hlc_ne, hopp, habs⟩
  rw [lambdaPrime_append] at habs
  have hspan := abs_lt.mp (lambdaPrime_abs_lt_jSpan hXfac)
  unfold domSEnds
  dsimp only
  rw [ZIv.isEmpty_eq_false_of_mem hLs, ZIv.isEmpty_eq_false_of_mem hRp]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  refine ZIv.mem_hull (List.mem_map.mpr ⟨c, hc_mem, rfl⟩) ?_
  have hc_ne_b : c.isEmpty = false := by cases c with | nil => exact absurd rfl hc_ne | cons _ _ => rfl
  rcases hcc : cyl c with ⟨Cc, lc⟩
  simp only [hcc] at hCc hlc hLc hCcAl hLcAf hI0 hI1 hI2 ⊢
  simp only [hc_ne_b, ZIv.isEmpty_eq_false_of_mem hCc, Bool.false_eq_true, ↓reduceIte]
  cases hpos : lc.isPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlc_neg : lambda' c < 0 := by
      have hnot : ¬ (0 < lc.toReal) := fun h => by rw [ZPhiS.isPos_iff_toReal_pos.mpr h] at hpos; cases hpos
      rw [hlc] at hnot; exact lt_of_le_of_ne (le_of_not_gt hnot) hlc_ne
    have hlX_pos : 0 < lambda' X := by nlinarith
    rw [abs_of_pos hlX_pos] at habs
    have hhalf := ZPhiS.halfLo_le (ZPhiS.neg lc)
    simp only [ZPhiS.toReal_neg, hlc] at hhalf
    exact ZIv.mem_inter hI2 ⟨by linarith [(abs_lt.mp habs).1], hspan.2⟩
  · simp only [↓reduceIte]
    have hlc_pos : 0 < lambda' c := by rw [← hlc]; exact ZPhiS.isPos_iff_toReal_pos.mp hpos
    have hlX_neg : lambda' X < 0 := by nlinarith
    rw [abs_of_neg hlX_neg] at habs
    have hhalf := ZPhiS.le_halfHi (ZPhiS.neg lc)
    simp only [ZPhiS.toReal_neg, hlc] at hhalf
    exact ZIv.mem_inter hI2 ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hspan.1], by linarith [(abs_lt.mp habs).2]⟩

theorem domForSlot_sound {tup : List (List Bool)} {k : ℕ} {u : List Bool} {X af al : List (Fin 5)}
    (hu16 : 16 ≤ u.length) (hXfac : IsFactorInf X b5)
    (hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u)
    (haf : af <+: X) (hal : al <:+ X)
    (htup : ∀ idx (hidx : idx < tup.length),
      tup[idx] ≠ [] ∧
      (idx < k → IsFactorInf (tup[idx] ++ u ++ tup[idx]) U) ∧
      (k ≤ idx → IsFactorInf (u ++ tup[idx] ++ u) U)) :
    (domForSlot tup k (sTau u) (pTau u) af al).mem (lambda' X) := by
  have hgo : ∀ (ts : List (List Bool)) (idx : ℕ) (acc : ZIv),
      acc.mem (lambda' X) →
      (∀ j (hj : j < ts.length),
        ts[j] ≠ [] ∧
        (idx + j < k → IsFactorInf (ts[j] ++ u ++ ts[j]) U) ∧
        (k ≤ idx + j → IsFactorInf (u ++ ts[j] ++ u) U)) →
      (domForSlotGo k (sTau u) (pTau u) af al idx acc ts).mem (lambda' X) := by
    intro ts
    induction ts with
    | nil => intro idx acc hacc _; exact hacc
    | cons a rest ih =>
      intro idx acc hacc hts
      unfold domForSlotGo
      rw [ZIv.isEmpty_eq_false_of_mem hacc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hts 0 (by simp) with ⟨hane, hlt, hge⟩
      have hd : (if idx < k then domMEnds a (sTau u) (pTau u) af al
                 else domSEnds a (sTau u) (pTau u) af al).mem (lambda' X) := by
        split_ifs with hk
        · exact domMEnds_sound hu16 hXfac hu_eq haf hal (hlt (by omega))
        · exact domSEnds_sound hane hu16 hXfac hu_eq haf hal (hge (by omega))
      apply ih (idx + 1) _ (ZIv.mem_inter hacc hd)
      intro j hj
      have h := hts (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
  have hfull : ZIv.fullDiff.mem (lambda' X) := by
    have hsp := abs_lt.mp (lambdaPrime_abs_lt_jSpan hXfac)
    exact ⟨by simp [ZIv.fullDiff, ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hsp.1], hsp.2⟩
  exact hgo tup 0 ZIv.fullDiff hfull (fun j hj => by simpa using htup j hj)

/-- **Case 1 (`no_tt5_case1`)**: No `TT 5` occurrence in `U` has 4 short (`≤ 15`) and 1 long (`≥ 16`) vertex. -/
theorem no_tt5_case1 {h : Fin 5 → List Bool} (hne : ∀ v, h v ≠ [])
    (hadj : ∀ u v : Fin 5, u.val < v.val → IsFactorInf (h u ++ h v ++ h u) U)
    (k : Fin 5) (hlong : 16 ≤ (h k).length) (hshort : ∀ v : Fin 5, v ≠ k → (h v).length ≤ 15) :
    False := by
  let s0 := k.succAbove 0; let s1 := k.succAbove 1
  let s2 := k.succAbove 2; let s3 := k.succAbove 3
  let tup := [h s0, h s1, h s2, h s3]
  have hlt_s : ∀ i j : Fin 4, i < j → (k.succAbove i).val < (k.succAbove j).val :=
    fun i j hij => Fin.succAbove_lt_succAbove_iff.mpr hij
  have htup_mem : tup ∈ tt4List :=
    short_tt4_mem_tt4List (hne s0) (hne s1) (hne s2) (hne s3)
      (hshort s0 (Fin.succAbove_ne k 0)) (hshort s1 (Fin.succAbove_ne k 1))
      (hshort s2 (Fin.succAbove_ne k 2)) (hshort s3 (Fin.succAbove_ne k 3))
      (hadj s0 s1 (hlt_s 0 1 (by decide))) (hadj s0 s2 (hlt_s 0 2 (by decide)))
      (hadj s0 s3 (hlt_s 0 3 (by decide))) (hadj s1 s2 (hlt_s 1 2 (by decide)))
      (hadj s1 s3 (hlt_s 1 3 (by decide))) (hadj s2 s3 (hlt_s 2 3 (by decide)))
  have hu_fac : IsFactorInf (h k) U := by
    by_cases hk0 : k = 0
    · subst hk0; exact isFactorInf_left (isFactorInf_left (hadj 0 1 (by decide)))
    · exact isFactorInf_sub (hadj 0 k (by omega))
  rcases hu_fac with ⟨q, hq⟩
  rcases tau_sync_factor hlong hq with ⟨p₁, p₂, X, htp_mem, _, _, hp12, _, _, hXlen, hXocc, hu_eq⟩
  have hXfac : IsFactorInf X b5 := ⟨p₁, hXocc⟩
  have htup_rel : ∀ idx (hidx : idx < tup.length),
      tup[idx] ≠ [] ∧
      (idx < k.val → IsFactorInf (tup[idx] ++ h k ++ tup[idx]) U) ∧
      (k.val ≤ idx → IsFactorInf (h k ++ tup[idx] ++ h k) U) := by
    intro idx hidx
    have h4 : idx < 4 := by simpa [tup] using hidx
    have hget : tup[idx] = h (k.succAbove ⟨idx, h4⟩) := by
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    rw [hget]
    refine ⟨hne _, fun hlt => hadj _ k ?_, fun hge => hadj k _ ?_⟩
    · simp only [Fin.succAbove]; split_ifs with hcast
      · exact hlt
      · simp only [Fin.lt_def, Fin.val_castSucc] at hcast; omega
    · simp only [Fin.succAbove]; split_ifs with hcast
      · simp only [Fin.lt_def, Fin.val_castSucc] at hcast; omega
      · simp only [Fin.val_succ]; omega
  have hchk := (List.all_eq_true.mp case1_all_ok) tup htup_mem
  have hchk_k := (List.all_eq_true.mp hchk) k.val (List.mem_range.mpr k.isLt)
  have hchk_tp := (List.all_eq_true.mp hchk_k) (sTau (h k), pTau (h k)) htp_mem
  rcases typesTau_len_le htp_mem with ⟨hs3, hp3⟩
  dsimp only at hchk_tp
  rw [domForSlot0Fast_eq _ _ hs3 hp3] at hchk_tp
  have hdom0 := domForSlot_sound hlong hXfac hu_eq List.nil_prefix List.nil_suffix htup_rel
  rw [ZIv.isEmpty_eq_false_of_mem hdom0] at hchk_tp
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk_tp
  let af := X.take 2
  let al := takeLast 2 X
  have haf_fac : IsFactorInf af b5 := by
    rw [← List.take_append_drop 2 X] at hXfac; exact isFactorInf_left hXfac
  have hal_fac : IsFactorInf al b5 := by
    rw [← List.take_append_drop (X.length - 2) X] at hXfac; exact isFactorInf_right hXfac
  have haf_mem : af ∈ genFacsB5 2 := by
    have := genFacsB5_complete haf_fac; rwa [show af.length = 2 by simp [af]; omega] at this
  have hal_mem : al ∈ genFacsB5 2 := by
    have := genFacsB5_complete hal_fac; rwa [show al.length = 2 by simp [al, takeLast]; omega] at this
  have hdom2 : (domForSlot tup k.val (sTau (h k)) (pTau (h k)) af al).mem (lambda' X) :=
    domForSlot_sound hlong hXfac hu_eq (List.take_prefix 2 X) (List.drop_suffix (X.length - 2) X) htup_rel
  have hemp := hchk_tp af haf_mem al hal_mem
  rw [ZIv.isEmpty_eq_false_of_mem hdom2] at hemp; cases hemp

/-! ### Section 2: Case 2 (`no_tt5_case2` — 3 short + 2 long) -/

private theorem len3_excl_case2 {tup : List (List Bool)} {k : ℕ} {u : List Bool} {X : List (Fin 5)}
    (htup_mem : tup ∈ tt3List) (hk : k < 4)
    (hu16 : 16 ≤ u.length) (hXfac : IsFactorInf X b5)
    (htp_mem : (sTau u, pTau u) ∈ typesTau)
    (hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u)
    (htup_rel : ∀ idx (hidx : idx < tup.length),
      tup[idx] ≠ [] ∧
      (idx < k → IsFactorInf (tup[idx] ++ u ++ tup[idx]) U) ∧
      (k ≤ idx → IsFactorInf (u ++ tup[idx] ++ u) U)) :
    4 ≤ X.length := by
  by_contra hlt4
  have hXge3 : 3 ≤ X.length := by
    rcases (isFactorInf_sub (u := []) (w := []) (by simpa using (show IsFactorInf u U from by
      have h0 := htup_rel 0 (by
        have hl := (List.all_eq_true.mp tt3_lens_ok) tup htup_mem
        match tup with | [_, _, _] => simp | [] | [_] | [_, _] | _::_::_::_::_ => simp at hl)
      by_cases hk0 : 0 < k
      · exact isFactorInf_sub (h0.2.1 hk0)
      · exact isFactorInf_left (isFactorInf_left (h0.2.2 (by omega)))))) with ⟨q, hq⟩
    rcases tau_sync_factor hu16 hq with ⟨p₁, p₂, X', _, _, _, hp12, _, _, hlen', hocc', heq'⟩
    have hEq := tau_sync_core_unique ⟨p₁, hocc'⟩ hXfac (heq'.symm.trans hu_eq)
    subst X'; omega
  have hX3 : X.length = 3 := by omega
  have hX_mem3 : X ∈ genFacsB5 3 := by have := genFacsB5_complete hXfac; rwa [hX3] at this
  have hcls := (List.all_eq_true.mp len3_classification_ok) X hX_mem3
  have hcls_tp := (List.all_eq_true.mp hcls) (sTau u, pTau u) htp_mem
  have hu_c : sTau u ++ applyC tauC X ++ pTau u = u := by rw [applyC_eq_applyMorph, tauC_eq_tau]; exact hu_eq.symm
  simp only [hu_c, show ¬ (u.length < 16) by omega, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hcls_tp
  have hvalid : ((tauLcov (sTau u)).any fun l => (tauRcov (pTau u)).any fun r =>
      cylNonEmpty (l ++ X ++ r)) = true := by
    have hu_in : IsFactorInf u U := by
      have h0 := htup_rel 0 (by
        have hl := (List.all_eq_true.mp tt3_lens_ok) tup htup_mem
        match tup with | [_, _, _] => simp | [] | [_] | [_, _] | _::_::_::_::_ => simp at hl)
      by_cases hk0 : 0 < k
      · exact isFactorInf_sub (h0.2.1 hk0)
      · exact isFactorInf_left (isFactorInf_left (h0.2.2 (by omega)))
    rcases hu_in with ⟨q, hq⟩
    rcases tau_sync_factor hu16 hq with ⟨p₁, p₂, X', _, hs3, hp3, hp12, hb1, hb2, hlen', hocc', heq'⟩
    have hEq := tau_sync_core_unique ⟨p₁, hocc'⟩ hXfac (heq'.symm.trans hu_eq)
    subst X'
    have hs_occ : ∀ j (hj : j < (sTau u).length), U (q + j) = (sTau u)[j] := fun j hj => by
      rw [hq j (by omega)]; rw [getElem_eq_of_eq hu_eq]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
    rcases tau_lcov_step (by omega : q + (sTau u).length = tauStart p₁) hs_occ with ⟨l, hl_mem, hl_le, hl_occ⟩
    have hp_occ : ∀ j (hj : j < (pTau u).length), U (tauStart p₂ + j) = (pTau u)[j] := fun j hj => by
      have hidx : tauStart p₂ + j = q + (u.length - (pTau u).length + j) := by omega
      rw [hidx, hq _ (by omega)]
      have hlen_u := congrArg List.length hu_eq; simp only [List.length_append] at hlen_u
      rw [getElem_eq_of_eq hu_eq]
      rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    rcases tau_rcov_step hp_occ with ⟨r, hr_mem, hr_occ⟩
    have hlxr : IsFactorInf (l ++ X ++ r) b5 := by
      refine ⟨p₁ - l.length, fun j hj => ?_⟩
      by_cases h1 : j < l.length
      · rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left h1]; exact hl_occ j h1
      · by_cases h2 : j < l.length + X.length
        · rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          have hidx : p₁ - l.length + j = p₁ + (j - l.length) := by omega
          rw [hidx]; exact hocc' (j - l.length) (by omega)
        · rw [List.getElem_append_right (by simp; omega)]
          have hsub : j - (l ++ X).length = j - l.length - X.length := by simp; omega
          rw [getElem_idx_eq hsub]
          have hidx : p₁ - l.length + j = p₂ + (j - l.length - X.length) := by omega
          rw [hidx]; exact hr_occ _ (by simp at hj; omega)
    rw [List.any_eq_true]
    exact ⟨l, hl_mem, List.any_eq_true.mpr ⟨r, hr_mem, isFactorInf_b5_cylNonEmpty hlxr⟩⟩
  rw [hvalid] at hcls_tp
  rcases hcls_tp with hc | htri_mem
  · cases hc
  · have htri : (sTau u, X, pTau u) ∈ len3LongTriples := List.contains_iff_mem.mp htri_mem
    have hno := (List.all_eq_true.mp len3_no_case2_ok) (sTau u, X, pTau u) htri
    have hno_t := (List.all_eq_true.mp hno) tup htup_mem
    have hno_k := (List.all_eq_true.mp hno_t) k (List.mem_range.mpr hk)
    have hgo_false : ∀ (ts : List (List Bool)) (idx : ℕ),
        (∀ j (hj : j < ts.length),
          ts[j] ≠ [] ∧
          (idx + j < k → IsFactorInf (ts[j] ++ u ++ ts[j]) U) ∧
          (k ≤ idx + j → IsFactorInf (u ++ ts[j] ++ u) U)) →
        checkLen3NoCase2Go (sTau u) X (pTau u) k idx ts = false := by
      intro ts
      induction ts with
      | nil => intro idx _; rfl
      | cons a rest ih =>
        intro idx hts
        unfold checkLen3NoCase2Go
        rcases hts 0 (by simp) with ⟨hane, hlt, hge⟩
        have hok_t : (if idx < k then
            (tauLcov (a ++ sTau u)).any (fun l => (tauRcov (pTau u ++ a)).any fun r => cylNonEmpty (l ++ X ++ r))
          else
            (tauLcov (sTau u)).any (fun l => (tauRcov (pTau u)).any fun r =>
              (tauDec (pTau u ++ a ++ sTau u)).any fun c => cylNonEmpty (l ++ X ++ c ++ X ++ r))) = true := by
          split_ifs with hlt_k
          · rcases tau_extract_aua hu16 hXfac hu_eq (hlt (by omega)) with
              ⟨_, _, l, r, _, _, _, hl, _, _, hr, _, hbig⟩
            exact List.any_eq_true.mpr ⟨l, hl, List.any_eq_true.mpr ⟨r, hr, isFactorInf_b5_cylNonEmpty hbig⟩⟩
          · rcases tau_extract_uau hane hu16 hXfac hu_eq (hge (by omega)) with
              ⟨_, _, _, _, l, c, r, _, _, _, _, _, _, _, _, _, hl, _, _, hc, _, hr, _, hbig⟩
            exact List.any_eq_true.mpr ⟨l, hl, List.any_eq_true.mpr ⟨r, hr,
              List.any_eq_true.mpr ⟨c, hc, isFactorInf_b5_cylNonEmpty hbig⟩⟩⟩
        simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply ih (idx + 1)
        intro j hj
        have h := hts (j + 1) (by simp only [List.length_cons]; omega)
        simpa [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using h
    have hf := hgo_false tup 0 (fun j hj => by simpa using htup_rel j hj)
    rw [hf] at hno_k; cases hno_k

/-- Extract `l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r` in `b5` from `u1 ++ u2 ++ u1` in `U` (`16 ≤ |u1|, |u2|`). -/
theorem tau_extract_u1u2u1 {u1 u2 : List Bool} {X Y : List (Fin 5)}
    (hu1 : 16 ≤ u1.length) (hu2 : 16 ≤ u2.length)
    (hXfac : IsFactorInf X b5) (hYfac : IsFactorInf Y b5)
    (hu1_eq : u1 = sTau u1 ++ applyMorph tau X ++ pTau u1)
    (hu2_eq : u2 = sTau u2 ++ applyMorph tau Y ++ pTau u2)
    (hocc : IsFactorInf (u1 ++ u2 ++ u1) U) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ, ∃ l c12 c21 r : List (Fin 5),
      p1 + 3 ≤ p2 ∧ p2 ≤ p3 ∧ p3 + 3 ≤ p4 ∧ p4 ≤ p5 ∧ p5 + 3 ≤ p6 ∧
      X.length = p2 - p1 ∧ c12.length = p3 - p2 ∧ Y.length = p4 - p3 ∧
      c21.length = p5 - p4 ∧ X.length = p6 - p5 ∧
      (∀ j (hj : j < X.length), b5 (p1 + j) = X[j]) ∧
      (∀ j (hj : j < c12.length), b5 (p2 + j) = c12[j]) ∧
      (∀ j (hj : j < Y.length), b5 (p3 + j) = Y[j]) ∧
      (∀ j (hj : j < c21.length), b5 (p4 + j) = c21[j]) ∧
      (∀ j (hj : j < X.length), b5 (p5 + j) = X[j]) ∧
      l ∈ tauLcov (sTau u1) ∧ l.length ≤ p1 ∧
      (∀ j (hj : j < l.length), b5 (p1 - l.length + j) = l[j]) ∧
      c12 ∈ tauDec (pTau u1 ++ sTau u2) ∧
      c21 ∈ tauDec (pTau u2 ++ sTau u1) ∧
      r ∈ tauRcov (pTau u1) ∧
      (∀ j (hj : j < r.length), b5 (p6 + j) = r[j]) ∧
      IsFactorInf (l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r) b5 := by
  rcases hocc with ⟨q, hq⟩
  have h1_occ : ∀ j (hj : j < u1.length), U (q + j) = u1[j] := fun j hj => by
    have h := hq j (by simp; omega); rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left hj] at h; exact h
  have h2_occ : ∀ j (hj : j < u2.length), U (q + u1.length + j) = u2[j] := fun j hj => by
    have h := hq (u1.length + j) (by simp; omega)
    rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  have h3_occ : ∀ j (hj : j < u1.length), U (q + u1.length + u2.length + j) = u1[j] := fun j hj => by
    have h := hq (u1.length + u2.length + j) (by simp; omega)
    have hge : (u1 ++ u2).length ≤ u1.length + u2.length + j := by simp
    rw [List.getElem_append_right hge] at h
    have hsub : u1.length + u2.length + j - (u1 ++ u2).length = j := by simp
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  rcases tau_sync_factor hu1 h1_occ with ⟨p1, p2, X1, _, hs1, hp1, hp12, hb1, hb2, hX1len, hX1occ, heq1⟩
  rcases tau_sync_factor hu2 h2_occ with ⟨p3, p4, Y1, _, hs2, hp2, hp34, hb3, hb4, hY1len, hY1occ, heq2⟩
  rcases tau_sync_factor hu1 h3_occ with ⟨p5, p6, X2, _, _, _, hp56, hb5, hb6, hX2len, hX2occ, heq3⟩
  have hX1e := tau_sync_core_unique ⟨p1, hX1occ⟩ hXfac (heq1.symm.trans hu1_eq)
  have hY1e := tau_sync_core_unique ⟨p3, hY1occ⟩ hYfac (heq2.symm.trans hu2_eq)
  have hX2e := tau_sync_core_unique ⟨p5, hX2occ⟩ hXfac (heq3.symm.trans hu1_eq)
  subst X1 Y1 X2
  have hp23 : p2 ≤ p3 := by
    have hbl : tauStart p2 ≤ tauStart p3 := by omega
    by_contra hgt; have := tauStart_strictMono (Nat.lt_of_not_ge hgt); omega
  have hp45 : p4 ≤ p5 := by
    have hbl : tauStart p4 ≤ tauStart p5 := by omega
    by_contra hgt; have := tauStart_strictMono (Nat.lt_of_not_ge hgt); omega
  have h12_occ : ∀ j (hj : j < (pTau u1 ++ sTau u2).length), U (tauStart p2 + j) = (pTau u1 ++ sTau u2)[j] := by
    intro j hj
    by_cases ha : j < (pTau u1).length
    · rw [List.getElem_append_left ha]
      have hidx : tauStart p2 + j = q + (u1.length - (pTau u1).length + j) := by omega
      rw [hidx, h1_occ _ (by omega)]
      have hl := congrArg List.length hu1_eq; simp only [List.length_append] at hl
      rw [getElem_eq_of_eq hu1_eq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - (pTau u1).length < (sTau u2).length := by simp at hj; omega
      have hidx : tauStart p2 + j = q + u1.length + (j - (pTau u1).length) := by omega
      rw [hidx, h2_occ _ (by omega)]
      rw [getElem_eq_of_eq hu2_eq]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases tau_dec_step hp23 (by simp; omega : tauStart p2 + (pTau u1 ++ sTau u2).length = tauStart p3) h12_occ with
    ⟨hc12_mem, hc12_len, hc12_occ⟩
  set c12 := List.ofFn (fun i : Fin (p3 - p2) => b5 (p2 + i.val))
  have h21_occ : ∀ j (hj : j < (pTau u2 ++ sTau u1).length), U (tauStart p4 + j) = (pTau u2 ++ sTau u1)[j] := by
    intro j hj
    by_cases ha : j < (pTau u2).length
    · rw [List.getElem_append_left ha]
      have hidx : tauStart p4 + j = q + u1.length + (u2.length - (pTau u2).length + j) := by omega
      rw [hidx, h2_occ _ (by omega)]
      have hl := congrArg List.length hu2_eq; simp only [List.length_append] at hl
      rw [getElem_eq_of_eq hu2_eq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - (pTau u2).length < (sTau u1).length := by simp at hj; omega
      have hidx : tauStart p4 + j = q + u1.length + u2.length + (j - (pTau u2).length) := by omega
      rw [hidx, h3_occ _ (by omega)]
      rw [getElem_eq_of_eq hu1_eq]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases tau_dec_step hp45 (by simp; omega : tauStart p4 + (pTau u2 ++ sTau u1).length = tauStart p5) h21_occ with
    ⟨hc21_mem, hc21_len, hc21_occ⟩
  set c21 := List.ofFn (fun i : Fin (p5 - p4) => b5 (p4 + i.val))
  have hs_occ : ∀ j (hj : j < (sTau u1).length), U (q + j) = (sTau u1)[j] := fun j hj => by
    rw [h1_occ j (by omega)]; rw [getElem_eq_of_eq hu1_eq]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
  rcases tau_lcov_step (by omega : q + (sTau u1).length = tauStart p1) hs_occ with ⟨l, hl_mem, hl_le, hl_occ⟩
  have hp_occ : ∀ j (hj : j < (pTau u1).length), U (tauStart p6 + j) = (pTau u1)[j] := fun j hj => by
    have hidx : tauStart p6 + j = q + u1.length + u2.length + (u1.length - (pTau u1).length + j) := by omega
    rw [hidx, h3_occ _ (by omega)]
    have hl := congrArg List.length hu1_eq; simp only [List.length_append] at hl
    rw [getElem_eq_of_eq hu1_eq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
  rcases tau_rcov_step hp_occ with ⟨r, hr_mem, hr_occ⟩
  refine ⟨p1, p2, p3, p4, p5, p6, l, c12, c21, r, hp12, hp23, hp34, hp45, hp56,
    hX1len, hc12_len, hY1len, hc21_len, hX2len, hX1occ, hc12_occ, hY1occ, hc21_occ, hX2occ,
    hl_mem, hl_le, hl_occ, hc12_mem, hc21_mem, hr_mem, hr_occ, ?_⟩
  refine ⟨p1 - l.length, fun j hj => ?_⟩
  by_cases a1 : j < l.length
  · have hrw : l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r = l ++ (X ++ c12 ++ Y ++ c21 ++ X ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_left a1]; exact hl_occ j a1
  · by_cases a2 : j < l.length + X.length
    · have hrw : l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r = l ++ (X ++ (c12 ++ Y ++ c21 ++ X ++ r)) := by simp [List.append_assoc]
      rw [getElem_eq_of_eq hrw, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      rw [show p1 - l.length + j = p1 + (j - l.length) by omega]; exact hX1occ _ (by omega)
    · by_cases a3 : j < l.length + X.length + c12.length
      · have hrw : l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r = (l ++ X) ++ (c12 ++ (Y ++ c21 ++ X ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
        rw [getElem_idx_eq (show j - (l ++ X).length = j - l.length - X.length by simp; omega)]
        rw [show p1 - l.length + j = p2 + (j - l.length - X.length) by omega]; exact hc12_occ _ (by omega)
      · by_cases a4 : j < l.length + X.length + c12.length + Y.length
        · have hrw : l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r = (l ++ X ++ c12) ++ (Y ++ (c21 ++ X ++ r)) := by simp [List.append_assoc]
          rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
          rw [getElem_idx_eq (show j - (l ++ X ++ c12).length = j - l.length - X.length - c12.length by simp; omega)]
          rw [show p1 - l.length + j = p3 + (j - l.length - X.length - c12.length) by omega]; exact hY1occ _ (by omega)
        · by_cases a5 : j < l.length + X.length + c12.length + Y.length + c21.length
          · have hrw : l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r = (l ++ X ++ c12 ++ Y) ++ (c21 ++ (X ++ r)) := by simp [List.append_assoc]
            rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
            rw [getElem_idx_eq (show j - (l ++ X ++ c12 ++ Y).length = j - l.length - X.length - c12.length - Y.length by simp; omega)]
            rw [show p1 - l.length + j = p4 + (j - l.length - X.length - c12.length - Y.length) by omega]; exact hc21_occ _ (by omega)
          · by_cases a6 : j < l.length + X.length + c12.length + Y.length + c21.length + X.length
            · have hrw : l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r = (l ++ X ++ c12 ++ Y ++ c21) ++ (X ++ r) := by simp [List.append_assoc]
              rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
              rw [getElem_idx_eq (show j - (l ++ X ++ c12 ++ Y ++ c21).length = j - l.length - X.length - c12.length - Y.length - c21.length by simp; omega)]
              rw [show p1 - l.length + j = p5 + (j - l.length - X.length - c12.length - Y.length - c21.length) by omega]; exact hX2occ _ (by omega)
            · rw [List.getElem_append_right (by simp; omega)]
              rw [getElem_idx_eq (show j - (l ++ X ++ c12 ++ Y ++ c21 ++ X).length = j - l.length - X.length - c12.length - Y.length - c21.length - X.length by simp; omega)]
              rw [show p1 - l.length + j = p6 + (j - l.length - X.length - c12.length - Y.length - c21.length - X.length) by omega]
              exact hr_occ _ (by simp at hj; omega)

private theorem case2Feasible_sound {tup : List (List Bool)} {pX pY : ℕ}
    {u1 u2 : List Bool} {X Y c12 c21 af1 al1 af2 al2 : List (Fin 5)}
    (hu1 : 16 ≤ u1.length) (hu2 : 16 ≤ u2.length)
    (hXfac : IsFactorInf X b5) (hYfac : IsFactorInf Y b5)
    (hu1_eq : u1 = sTau u1 ++ applyMorph tau X ++ pTau u1)
    (hu2_eq : u2 = sTau u2 ++ applyMorph tau Y ++ pTau u2)
    (haf1 : af1 <+: X) (hal1 : al1 <:+ X) (haf2 : af2 <+: Y) (hal2 : al2 <:+ Y)
    (hrelX : ∀ idx (hidx : idx < tup.length), tup[idx] ≠ [] ∧
      (idx < pX → IsFactorInf (tup[idx] ++ u1 ++ tup[idx]) U) ∧
      (pX ≤ idx → IsFactorInf (u1 ++ tup[idx] ++ u1) U))
    (hrelY : ∀ idx (hidx : idx < tup.length), tup[idx] ≠ [] ∧
      (idx < pY → IsFactorInf (tup[idx] ++ u2 ++ tup[idx]) U) ∧
      (pY ≤ idx → IsFactorInf (u2 ++ tup[idx] ++ u2) U))
    {p1 p2 p3 p4 p5 p6 : ℕ} {l r : List (Fin 5)}
    (hp12 : p1 + 3 ≤ p2) (hp23 : p2 ≤ p3) (hp34 : p3 + 3 ≤ p4) (hp45 : p4 ≤ p5) (hp56 : p5 + 3 ≤ p6)
    (hXlen1 : X.length = p2 - p1) (hc12len : c12.length = p3 - p2) (hYlen : Y.length = p4 - p3)
    (hc21len : c21.length = p5 - p4) (hXlen2 : X.length = p6 - p5)
    (hX1occ : ∀ j (hj : j < X.length), b5 (p1 + j) = X[j])
    (hc12occ : ∀ j (hj : j < c12.length), b5 (p2 + j) = c12[j])
    (hYocc : ∀ j (hj : j < Y.length), b5 (p3 + j) = Y[j])
    (hc21occ : ∀ j (hj : j < c21.length), b5 (p4 + j) = c21[j])
    (hX2occ : ∀ j (hj : j < X.length), b5 (p5 + j) = X[j])
    (hl_mem : l ∈ tauLcov (sTau u1)) (hl_le : l.length ≤ p1)
    (hl_occ : ∀ j (hj : j < l.length), b5 (p1 - l.length + j) = l[j])
    (hr_mem : r ∈ tauRcov (pTau u1))
    (hr_occ : ∀ j (hj : j < r.length), b5 (p6 + j) = r[j])
    (hbig : IsFactorInf (l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r) b5) :
    case2Feasible tup pX pY (sTau u1) (pTau u1) (sTau u2) (pTau u2) c12 c21 af1 al1 af2 al2 = true := by
  have hLs1 : (ZIv.hull ((tauLcov (sTau u1)).map fun l => ZIv.inter (lcyl l) (cyl af1).1)).mem
      (lambda' (prefixOf b5 p1)) := by
    have hx : (lcyl l).mem (lambda' (prefixOf b5 p1)) := by
      have h := b5_occ_mem_lcyl hl_occ; rwa [Nat.sub_add_cancel hl_le] at h
    exact ZIv.mem_hull (List.mem_map.mpr ⟨l, hl_mem, rfl⟩) (ZIv.mem_inter hx (b5_occ_prefix_cyl haf1 hX1occ))
  have hRp1 : (ZIv.hull ((tauRcov (pTau u1)).map fun r => ZIv.inter (cyl r).1 (lcyl al1))).mem
      (lambda' (prefixOf b5 p6)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
      (ZIv.mem_inter (b5_occ_mem_cyl hr_occ).1 (b5_occ_suffix_lcyl hal1 hXlen2 (by omega) hX2occ))
  rcases b5_occ_mem_cyl hc12occ with ⟨hC12r, hl12⟩
  rcases b5_occ_mem_cyl hc21occ with ⟨hC21r, hl21⟩
  have hL12r : ((cyl c12).1.addPt (cyl c12).2).mem (lambda' (prefixOf b5 p3)) := by
    have h := b5_occ_mem_lcyl hc12occ; rwa [show p2 + c12.length = p3 by omega] at h
  have hL21r : ((cyl c21).1.addPt (cyl c21).2).mem (lambda' (prefixOf b5 p5)) := by
    have h := b5_occ_mem_lcyl hc21occ; rwa [show p4 + c21.length = p5 by omega] at h
  have hC12 := ZIv.mem_inter hC12r (b5_occ_suffix_lcyl hal1 hXlen1 (by omega) hX1occ)
  have hL12 := ZIv.mem_inter hL12r (b5_occ_prefix_cyl haf2 hYocc)
  have hC21 := ZIv.mem_inter hC21r (b5_occ_suffix_lcyl hal2 hYlen (by omega) hYocc)
  have hL21 := ZIv.mem_inter hL21r (b5_occ_prefix_cyl haf1 hX2occ)
  have he2 : lambda' (prefixOf b5 p2) = lambda' (prefixOf b5 p1) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hX1occ; rwa [show p1 + X.length = p2 by omega] at h
  have he3 : lambda' (prefixOf b5 p3) = lambda' (prefixOf b5 p2) + lambda' c12 := by
    have h := lambdaPrime_prefixOf_occ hc12occ; rwa [show p2 + c12.length = p3 by omega] at h
  have he4 : lambda' (prefixOf b5 p4) = lambda' (prefixOf b5 p3) + lambda' Y := by
    have h := lambdaPrime_prefixOf_occ hYocc; rwa [show p3 + Y.length = p4 by omega] at h
  have he5 : lambda' (prefixOf b5 p5) = lambda' (prefixOf b5 p4) + lambda' c21 := by
    have h := lambdaPrime_prefixOf_occ hc21occ; rwa [show p4 + c21.length = p5 by omega] at h
  have he6 : lambda' (prefixOf b5 p6) = lambda' (prefixOf b5 p5) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hX2occ; rwa [show p5 + X.length = p6 by omega] at h
  have hB1 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hC12 hLs1) (by linarith : _ = lambda' X))
    (mem_of_eq (ZIv.mem_sub hRp1 hL21) (by linarith : _ = lambda' X))
  have hB2 := mem_of_eq (ZIv.mem_sub hC21 hL12) (by linarith : _ = lambda' Y)
  have hdIv := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hL21 hLs1) (by simp only [ZPhiS.toReal_add, hl12, hl21]; linarith : _ = lambda' X + lambda' Y + (ZPhiS.add (cyl c12).2 (cyl c21).2).toReal))
    (mem_of_eq (ZIv.mem_sub hRp1 hC12) (by simp only [ZPhiS.toReal_add, hl12, hl21]; linarith : _ = lambda' X + lambda' Y + (ZPhiS.add (cyl c12).2 (cyl c21).2).toReal))
  have hIX := ZIv.mem_inter hB1 (domForSlot_sound hu1 hXfac hu1_eq haf1 hal1 hrelX)
  have hIY := ZIv.mem_inter hB2 (domForSlot_sound hu2 hYfac hu2_eq haf2 hal2 hrelY)
  have hXne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hYne : Y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmid_ne : c12 ++ Y ++ c21 ≠ [] := by intro h; simp [hYne] at h
  have hXmX : IsFactorInf (X ++ (c12 ++ Y ++ c21) ++ X) b5 :=
    isFactorInf_sub (by simpa [List.append_assoc] using hbig)
  rcases b5_uvu_opposite_signs hXne hmid_ne hXmX with ⟨hlX_ne, _, _, habs⟩
  have hlY_ne := lambdaPrime_ne_zero_of_ne_nil hYne
  have hopp : |lambda' X + lambda' Y + (ZPhiS.add (cyl c12).2 (cyl c21).2).toReal| < |lambda' X| := by
    simp only [ZPhiS.toReal_add, hl12, hl21]
    simp only [lambdaPrime_append] at habs
    convert habs using 2; ring
  have hprop := prop2Feasible_sound (lb1 := ZPhiS.zero) (lb2 := ZPhiS.zero)
    hIX hIY (lambdaPrime_abs_lt_jSpan hXfac) (lambdaPrime_abs_lt_jSpan hYfac)
    (by simp) (by simp) (by simpa using abs_pos.mpr hlX_ne) (by simpa using abs_pos.mpr hlY_ne)
    hdIv hopp
  unfold case2Feasible
  rcases hc12 : cyl c12 with ⟨C12raw, l12⟩
  rcases hc21 : cyl c21 with ⟨C21raw, l21⟩
  simp only [hc12, hc21] at hC12 hL12 hC21 hL21 hB1 hB2 hdIv hIX hIY hprop ⊢
  simp only [ZIv.isEmpty_eq_false_of_mem hLs1, ZIv.isEmpty_eq_false_of_mem hRp1,
      ZIv.isEmpty_eq_false_of_mem hC12, ZIv.isEmpty_eq_false_of_mem hL12,
      ZIv.isEmpty_eq_false_of_mem hC21, ZIv.isEmpty_eq_false_of_mem hL21,
      ZIv.isEmpty_eq_false_of_mem hB1, ZIv.isEmpty_eq_false_of_mem hB2,
      ZIv.isEmpty_eq_false_of_mem hdIv, ZIv.isEmpty_eq_false_of_mem hIX,
      ZIv.isEmpty_eq_false_of_mem hIY, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact hprop

private theorem case2Feasible0Fast_sound {tup : List (List Bool)} {pX pY : ℕ}
    {u1 u2 : List Bool} {X Y c12 c21 : List (Fin 5)}
    (hu1 : 16 ≤ u1.length) (hu2 : 16 ≤ u2.length)
    (hs1 : (sTau u1).length ≤ 3) (hp1 : (pTau u1).length ≤ 3)
    (hs2 : (sTau u2).length ≤ 3) (hp2 : (pTau u2).length ≤ 3)
    (hXfac : IsFactorInf X b5) (hYfac : IsFactorInf Y b5)
    (hu1_eq : u1 = sTau u1 ++ applyMorph tau X ++ pTau u1)
    (hu2_eq : u2 = sTau u2 ++ applyMorph tau Y ++ pTau u2)
    (hrelX : ∀ idx (hidx : idx < tup.length), tup[idx] ≠ [] ∧
      (idx < pX → IsFactorInf (tup[idx] ++ u1 ++ tup[idx]) U) ∧
      (pX ≤ idx → IsFactorInf (u1 ++ tup[idx] ++ u1) U))
    (hrelY : ∀ idx (hidx : idx < tup.length), tup[idx] ≠ [] ∧
      (idx < pY → IsFactorInf (tup[idx] ++ u2 ++ tup[idx]) U) ∧
      (pY ≤ idx → IsFactorInf (u2 ++ tup[idx] ++ u2) U))
    {p1 p2 p3 p4 p5 p6 : ℕ} {l r : List (Fin 5)}
    (hp12 : p1 + 3 ≤ p2) (hp23 : p2 ≤ p3) (hp34 : p3 + 3 ≤ p4) (hp45 : p4 ≤ p5) (hp56 : p5 + 3 ≤ p6)
    (hXlen1 : X.length = p2 - p1) (hc12len : c12.length = p3 - p2) (hYlen : Y.length = p4 - p3)
    (hc21len : c21.length = p5 - p4) (hXlen2 : X.length = p6 - p5)
    (hX1occ : ∀ j (hj : j < X.length), b5 (p1 + j) = X[j])
    (hc12occ : ∀ j (hj : j < c12.length), b5 (p2 + j) = c12[j])
    (hYocc : ∀ j (hj : j < Y.length), b5 (p3 + j) = Y[j])
    (hc21occ : ∀ j (hj : j < c21.length), b5 (p4 + j) = c21[j])
    (hX2occ : ∀ j (hj : j < X.length), b5 (p5 + j) = X[j])
    (hl_mem : l ∈ tauLcov (sTau u1)) (hl_le : l.length ≤ p1)
    (hl_occ : ∀ j (hj : j < l.length), b5 (p1 - l.length + j) = l[j])
    (hr_mem : r ∈ tauRcov (pTau u1))
    (hr_occ : ∀ j (hj : j < r.length), b5 (p6 + j) = r[j])
    (hbig : IsFactorInf (l ++ X ++ c12 ++ Y ++ c21 ++ X ++ r) b5) :
    case2Feasible0Fast domMS0Tbl tup pX pY (sTau u1) (pTau u1) (sTau u2) (pTau u2) c12 c21 = true := by
  have hLs1 : (ZIv.hull ((tauLcov (sTau u1)).map lcyl)).mem (lambda' (prefixOf b5 p1)) := by
    have hx : (lcyl l).mem (lambda' (prefixOf b5 p1)) := by
      have h := b5_occ_mem_lcyl hl_occ; rwa [Nat.sub_add_cancel hl_le] at h
    exact ZIv.mem_hull (List.mem_map.mpr ⟨l, hl_mem, rfl⟩) hx
  have hRp1 : (ZIv.hull ((tauRcov (pTau u1)).map fun r => (cyl r).1)).mem (lambda' (prefixOf b5 p6)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨r, hr_mem, rfl⟩) (b5_occ_mem_cyl hr_occ).1
  rcases b5_occ_mem_cyl hc12occ with ⟨hC12, hl12⟩
  rcases b5_occ_mem_cyl hc21occ with ⟨hC21, hl21⟩
  have hL12 : ((cyl c12).1.addPt (cyl c12).2).mem (lambda' (prefixOf b5 p3)) := by
    have h := b5_occ_mem_lcyl hc12occ; rwa [show p2 + c12.length = p3 by omega] at h
  have hL21 : ((cyl c21).1.addPt (cyl c21).2).mem (lambda' (prefixOf b5 p5)) := by
    have h := b5_occ_mem_lcyl hc21occ; rwa [show p4 + c21.length = p5 by omega] at h
  have he2 : lambda' (prefixOf b5 p2) = lambda' (prefixOf b5 p1) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hX1occ; rwa [show p1 + X.length = p2 by omega] at h
  have he3 : lambda' (prefixOf b5 p3) = lambda' (prefixOf b5 p2) + lambda' c12 := by
    have h := lambdaPrime_prefixOf_occ hc12occ; rwa [show p2 + c12.length = p3 by omega] at h
  have he4 : lambda' (prefixOf b5 p4) = lambda' (prefixOf b5 p3) + lambda' Y := by
    have h := lambdaPrime_prefixOf_occ hYocc; rwa [show p3 + Y.length = p4 by omega] at h
  have he5 : lambda' (prefixOf b5 p5) = lambda' (prefixOf b5 p4) + lambda' c21 := by
    have h := lambdaPrime_prefixOf_occ hc21occ; rwa [show p4 + c21.length = p5 by omega] at h
  have he6 : lambda' (prefixOf b5 p6) = lambda' (prefixOf b5 p5) + lambda' X := by
    have h := lambdaPrime_prefixOf_occ hX2occ; rwa [show p5 + X.length = p6 by omega] at h
  have hB1 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hC12 hLs1) (by linarith : _ = lambda' X))
    (mem_of_eq (ZIv.mem_sub hRp1 hL21) (by linarith : _ = lambda' X))
  have hB2 := mem_of_eq (ZIv.mem_sub hC21 hL12) (by linarith : _ = lambda' Y)
  have hdIv := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hL21 hLs1) (by simp only [ZPhiS.toReal_add, hl12, hl21]; linarith : _ = lambda' X + lambda' Y + (ZPhiS.add (cyl c12).2 (cyl c21).2).toReal))
    (mem_of_eq (ZIv.mem_sub hRp1 hC12) (by simp only [ZPhiS.toReal_add, hl12, hl21]; linarith : _ = lambda' X + lambda' Y + (ZPhiS.add (cyl c12).2 (cyl c21).2).toReal))
  have hIX := ZIv.mem_inter hB1
    (show (domForSlot0Fast domMS0Tbl tup pX (sTau u1) (pTau u1)).mem (lambda' X) from by
      rw [domForSlot0Fast_eq _ _ hs1 hp1]; exact domForSlot_sound hu1 hXfac hu1_eq List.nil_prefix List.nil_suffix hrelX)
  have hIY := ZIv.mem_inter hB2
    (show (domForSlot0Fast domMS0Tbl tup pY (sTau u2) (pTau u2)).mem (lambda' Y) from by
      rw [domForSlot0Fast_eq _ _ hs2 hp2]; exact domForSlot_sound hu2 hYfac hu2_eq List.nil_prefix List.nil_suffix hrelY)
  have hXne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hYne : Y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmid_ne : c12 ++ Y ++ c21 ≠ [] := by intro h; simp [hYne] at h
  have hXmX : IsFactorInf (X ++ (c12 ++ Y ++ c21) ++ X) b5 :=
    isFactorInf_sub (by simpa [List.append_assoc] using hbig)
  rcases b5_uvu_opposite_signs hXne hmid_ne hXmX with ⟨hlX_ne, _, _, habs⟩
  have hlY_ne := lambdaPrime_ne_zero_of_ne_nil hYne
  have hopp : |lambda' X + lambda' Y + (ZPhiS.add (cyl c12).2 (cyl c21).2).toReal| < |lambda' X| := by
    simp only [ZPhiS.toReal_add, hl12, hl21]
    simp only [lambdaPrime_append] at habs
    convert habs using 2; ring
  have hprop := prop2Feasible_sound (lb1 := ZPhiS.zero) (lb2 := ZPhiS.zero)
    hIX hIY (lambdaPrime_abs_lt_jSpan hXfac) (lambdaPrime_abs_lt_jSpan hYfac)
    (by simp) (by simp) (by simpa using abs_pos.mpr hlX_ne) (by simpa using abs_pos.mpr hlY_ne)
    hdIv hopp
  unfold case2Feasible0Fast
  rcases hc12 : cyl c12 with ⟨C12raw, l12⟩
  rcases hc21 : cyl c21 with ⟨C21raw, l21⟩
  simp only [hc12, hc21] at hC12 hL12 hC21 hL21 hB1 hB2 hdIv hIX hIY hprop ⊢
  simp only [ZIv.isEmpty_eq_false_of_mem hLs1, ZIv.isEmpty_eq_false_of_mem hRp1,
      ZIv.isEmpty_eq_false_of_mem hC12, ZIv.isEmpty_eq_false_of_mem hL12,
      ZIv.isEmpty_eq_false_of_mem hC21, ZIv.isEmpty_eq_false_of_mem hL21,
      ZIv.isEmpty_eq_false_of_mem hB1, ZIv.isEmpty_eq_false_of_mem hB2,
      ZIv.isEmpty_eq_false_of_mem hdIv, ZIv.isEmpty_eq_false_of_mem hIX,
      ZIv.isEmpty_eq_false_of_mem hIY, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact hprop

private theorem evalCase2XY_of_case2Feasible {tup : List (List Bool)} {pX pY : Nat}
    {s1 p1 s2 p2 : List Bool} {c12 c21 af1 al1 af2 al2 : List (Fin 5)}
    (h : case2Feasible tup pX pY s1 p1 s2 p2 c12 c21 af1 al1 af2 al2 = true) :
    ∃ IX dIv IY,
      (ZIv.inter ((cyl c21).1.addPt (cyl c21).2) (cyl af1).1).isEmpty = false ∧
      (ZIv.inter (cyl c12).1 (lcyl al1)).isEmpty = false ∧
      (ZIv.inter ((cyl c12).1.addPt (cyl c12).2) (cyl af2).1).isEmpty = false ∧
      (ZIv.inter (cyl c21).1 (lcyl al2)).isEmpty = false ∧
      evalCase2X ((tauLcov s1).map lcyl) ((tauRcov p1).map fun r => (cyl r).1)
        (preSlotGo pX s1 p1 0 tup) (cyl c12).1 ((cyl c21).1.addPt (cyl c21).2)
        (cyl af1).1 (lcyl al1) = some (IX, dIv) ∧
      evalCase2Y ((tauLcov s2).map lcyl) ((tauRcov p2).map fun r => (cyl r).1)
        (preSlotGo pY s2 p2 0 tup) ((cyl c12).1.addPt (cyl c12).2) (cyl c21).1
        (cyl af2).1 (lcyl al2) = some IY ∧
      prop2Feasible IX IY (ZPhiS.add (cyl c12).2 (cyl c21).2) dIv = true := by
  unfold case2Feasible at h
  rcases hc12 : cyl c12 with ⟨C12raw, l12⟩
  rcases hc21 : cyl c21 with ⟨C21raw, l21⟩
  rw [hc12, hc21] at h
  dsimp only at h ⊢
  let Ls1 := ZIv.hull ((tauLcov s1).map fun l => ZIv.inter (lcyl l) (cyl af1).1)
  let Rp1 := ZIv.hull ((tauRcov p1).map fun r => ZIv.inter (cyl r).1 (lcyl al1))
  let C12 := ZIv.inter C12raw (lcyl al1)
  let L12 := ZIv.inter (C12raw.addPt l12) (cyl af2).1
  let C21 := ZIv.inter C21raw (lcyl al2)
  let L21 := ZIv.inter (C21raw.addPt l21) (cyl af1).1
  let B1 := ZIv.inter (ZIv.sub C12 Ls1) (ZIv.sub Rp1 L21)
  let B2 := ZIv.sub C21 L12
  let dIv := ZIv.inter (ZIv.sub L21 Ls1) (ZIv.sub Rp1 C12)
  let IX := ZIv.inter B1 (domForSlot tup pX s1 p1 af1 al1)
  let IY := ZIv.inter B2 (domForSlot tup pY s2 p2 af2 al2)
  change (if (Ls1.isEmpty || Rp1.isEmpty || C12.isEmpty || L12.isEmpty || C21.isEmpty || L21.isEmpty) = true then false
    else if (B1.isEmpty || B2.isEmpty || dIv.isEmpty) = true then false
    else if IX.isEmpty = true then false
    else if IY.isEmpty = true then false
    else prop2Feasible IX IY (ZPhiS.add l12 l21) dIv) = true at h
  cases h1 : (Ls1.isEmpty || Rp1.isEmpty || C12.isEmpty || L12.isEmpty || C21.isEmpty || L21.isEmpty)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (B1.isEmpty || B2.isEmpty || dIv.isEmpty)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : IX.isEmpty
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : IY.isEmpty
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff] at h1 h2
          rcases h1 with ⟨⟨⟨⟨⟨hLs1, hRp1⟩, hC12⟩, hL12⟩, hC21⟩, hL21⟩
          rcases h2 with ⟨⟨hB1, hB2⟩, hdIv⟩
          refine ⟨IX, dIv, IY, hL21, hC12, hL12, hC21, ?_, ?_, h⟩
          · unfold evalCase2X
            dsimp only
            rw [show domForSlotPreGo
                (ZIv.hull (((tauLcov s1).map lcyl).map fun iv => ZIv.inter iv (cyl af1).1))
                (ZIv.hull (((tauRcov p1).map fun r => (cyl r).1).map fun iv => ZIv.inter iv (lcyl al1)))
                (cyl af1).1 (lcyl al1) ZIv.fullDiff (preSlotGo pX s1 p1 0 tup) =
                domForSlot tup pX s1 p1 af1 al1 from domForSlotPreGo_eq tup pX s1 p1 af1 al1 0 ZIv.fullDiff]
            simp only [List.map_map, Function.comp_def]
            change (if (C12.isEmpty || L21.isEmpty) = true then none
              else if (Ls1.isEmpty || Rp1.isEmpty) = true then none
              else if (B1.isEmpty || dIv.isEmpty) = true then none
              else if IX.isEmpty = true then none else some (IX, dIv)) = some (IX, dIv)
            simp only [hC12, hL21, hLs1, hRp1, hB1, hdIv, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          · unfold evalCase2Y
            dsimp only
            rw [domForSlotPre_eq]
            change (if (L12.isEmpty || C21.isEmpty) = true then none
              else if B2.isEmpty = true then none
              else if IY.isEmpty = true then none else some IY) = some IY
            simp only [hL12, hC21, hB2, h4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        · simp only [h4, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h; cases h

private theorem killCase2ConfigFast_step0
    {tup : List (List Bool)} {pX pY : Nat}
    {s1 p1 s2 p2 : List Bool} {c12 c21 : List (Fin 5)}
    (hs1 : s1.length ≤ 3) (hp1 : p1.length ≤ 3) (hs2 : s2.length ≤ 3) (hp2 : p2.length ≤ 3)
    (h0 : case2Feasible0Fast domMS0Tbl tup pX pY s1 p1 s2 p2 c12 c21 = true)
    (hkill : killCase2ConfigFast cylSmallTbl preSlotTbl ends2IvsLit
      tup pX pY s1 p1 ((tauLcov s1).map lcyl) ((tauRcov p1).map fun r => (cyl r).1)
      (ZIv.hull ((tauLcov s1).map lcyl)) (ZIv.hull ((tauRcov p1).map fun r => (cyl r).1))
      (domForSlot0Fast domMS0Tbl tup pX s1 p1)
      s2 p2 ((tauLcov s2).map lcyl) ((tauRcov p2).map fun r => (cyl r).1)
      (domForSlot0Fast domMS0Tbl tup pY s2 p2)
      c12 c21 = true) :
    let c12cyl := (cyl c12).1; let l12 := (cyl c12).2
    let c21cyl := (cyl c21).1; let l21 := (cyl c21).2
    let L12raw := c12cyl.addPt l12; let L21raw := c21cyl.addPt l21
    let cp := ZPhiS.add l12 l21
    let ls1Ivs := (tauLcov s1).map lcyl; let rp1Ivs := (tauRcov p1).map fun r => (cyl r).1
    let ls2Ivs := (tauLcov s2).map lcyl; let rp2Ivs := (tauRcov p2).map fun r => (cyl r).1
    let itemsX := preSlotGo pX s1 p1 0 tup; let itemsY := preSlotGo pY s2 p2 0 tup
    let afsX2 := ends2IvsLit.filterMap fun (af, caf, _) => if (ZIv.inter L21raw caf).isEmpty then none else some (af, caf)
    let alsX2 := ends2IvsLit.filterMap fun (al, _, lal) => if (ZIv.inter c12cyl lal).isEmpty then none else some (al, lal)
    let vx2 := buildX ls1Ivs rp1Ivs itemsX c12cyl L21raw afsX2 alsX2
    let afsY2 := ends2IvsLit.filterMap fun (af, caf, _) => if (ZIv.inter L12raw caf).isEmpty then none else some (af, caf)
    let alsY2 := ends2IvsLit.filterMap fun (al, _, lal) => if (ZIv.inter c21cyl lal).isEmpty then none else some (al, lal)
    let vy2 := buildY ls2Ivs rp2Ivs itemsY L12raw c21cyl afsY2 alsY2
    (vx2.all fun (af1, al1, IX2, dIv2) =>
      vy2.all fun (af2, al2, IY2) =>
        if !prop2Feasible IX2 IY2 cp dIv2 then true
        else
          match buildX ls1Ivs rp1Ivs itemsX c12cyl L21raw (growAf L21raw af1) (growAl c12cyl al1) with
          | [] => true
          | vx3 =>
            match buildY ls2Ivs rp2Ivs itemsY L12raw c21cyl (growAf L12raw af2) (growAl c21cyl al2) with
            | [] => true
            | vy3 =>
              vx3.all fun (af1', al1', IX3, dIv3) =>
                vy3.all fun (af2', al2', IY3) =>
                  if !prop2Feasible IX3 IY3 cp dIv3 then true
                  else
                    match buildX ls1Ivs rp1Ivs itemsX c12cyl L21raw (growAf L21raw af1') (growAl c12cyl al1') with
                    | [] => true
                    | vx4 =>
                      match buildY ls2Ivs rp2Ivs itemsY L12raw c21cyl (growAf L12raw af2') (growAl c21cyl al2') with
                      | [] => true
                      | vy4 =>
                        vx4.all fun (_, _, IX4, dIv4) =>
                          vy4.all fun (_, _, IY4) =>
                            !prop2Feasible IX4 IY4 cp dIv4) = true := by
  unfold case2Feasible0Fast at h0
  unfold killCase2ConfigFast at hkill
  rw [cylFast_eq, cylFast_eq] at hkill
  rcases hc12 : cyl c12 with ⟨c12cyl, l12⟩
  rcases hc21 : cyl c21 with ⟨c21cyl, l21⟩
  rw [hc12, hc21] at h0 hkill
  dsimp only at h0 hkill ⊢
  cases h1 : ((ZIv.hull ((tauLcov s1).map lcyl)).isEmpty ||
      (ZIv.hull ((tauRcov p1).map fun r => (cyl r).1)).isEmpty ||
      c12cyl.isEmpty || (c12cyl.addPt l12).isEmpty || c21cyl.isEmpty || (c21cyl.addPt l21).isEmpty)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h0 hkill
    cases h2 : ((ZIv.inter (ZIv.sub c12cyl (ZIv.hull ((tauLcov s1).map lcyl)))
          (ZIv.sub (ZIv.hull ((tauRcov p1).map fun r => (cyl r).1)) (c21cyl.addPt l21))).isEmpty ||
        (ZIv.sub c21cyl (c12cyl.addPt l12)).isEmpty ||
        (ZIv.inter (ZIv.sub (c21cyl.addPt l21) (ZIv.hull ((tauLcov s1).map lcyl)))
          (ZIv.sub (ZIv.hull ((tauRcov p1).map fun r => (cyl r).1)) c12cyl)).isEmpty)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h0 hkill
      cases h3 : (ZIv.inter (ZIv.inter (ZIv.sub c12cyl (ZIv.hull ((tauLcov s1).map lcyl)))
            (ZIv.sub (ZIv.hull ((tauRcov p1).map fun r => (cyl r).1)) (c21cyl.addPt l21)))
            (domForSlot0Fast domMS0Tbl tup pX s1 p1)).isEmpty
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h0
        cases h4 : (ZIv.inter (ZIv.sub c21cyl (c12cyl.addPt l12))
              (domForSlot0Fast domMS0Tbl tup pY s2 p2)).isEmpty
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0
          simp only [h3, h4, h0, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hkill
          rw [withPreSlotAux_eq hs1 hp1] at hkill
          simp only [List.reverse_nil, List.nil_append] at hkill
          cases hvx2 : buildX ((tauLcov s1).map lcyl) ((tauRcov p1).map fun r => (cyl r).1)
              (preSlotGo pX s1 p1 0 tup) c12cyl (c21cyl.addPt l21)
              (ends2IvsLit.filterMap fun (af, caf, _) => if (ZIv.inter (c21cyl.addPt l21) caf).isEmpty then none else some (af, caf))
              (ends2IvsLit.filterMap fun (al, _, lal) => if (ZIv.inter c12cyl lal).isEmpty then none else some (al, lal)) with
          | nil => rfl
          | cons a as =>
            rw [hvx2] at hkill
            dsimp only at hkill
            rw [withPreSlotAux_eq hs2 hp2] at hkill
            simp only [List.reverse_nil, List.nil_append] at hkill
            cases hvy2 : buildY ((tauLcov s2).map lcyl) ((tauRcov p2).map fun r => (cyl r).1)
                (preSlotGo pY s2 p2 0 tup) (c12cyl.addPt l12) c21cyl
                (ends2IvsLit.filterMap fun (af, caf, _) => if (ZIv.inter (c12cyl.addPt l12) caf).isEmpty then none else some (af, caf))
                (ends2IvsLit.filterMap fun (al, _, lal) => if (ZIv.inter c21cyl lal).isEmpty then none else some (al, lal)) with
            | nil => simp
            | cons b bs =>
              rw [hvy2] at hkill
              exact hkill
        · simp only [h4, ↓reduceIte] at h0; cases h0
      · simp only [h3, ↓reduceIte] at h0; cases h0
    · simp only [h2, ↓reduceIte] at h0; cases h0
  · simp only [h1, ↓reduceIte] at h0; cases h0

/-- **Case 2 (`no_tt5_case2`)**: No `TT 5` occurrence in `U` has 3 short (`≤ 15`) and 2 long (`≥ 16`) vertices. -/
theorem no_tt5_case2 {h : Fin 5 → List Bool} (hne : ∀ v, h v ≠ [])
    (hadj : ∀ u v : Fin 5, u.val < v.val → IsFactorInf (h u ++ h v ++ h u) U)
    (i j : Fin 5) (hij : i.val < j.val)
    (hlong_i : 16 ≤ (h i).length) (hlong_j : 16 ≤ (h j).length)
    (hshort : ∀ v : Fin 5, v ≠ i → v ≠ j → (h v).length ≤ 15) : False := by
  let shortsIdx : List (Fin 5) := (List.finRange 5).filter (fun v => v != i && v != j)
  have hsh_len : shortsIdx.length = 3 :=
    (by decide : ∀ i' j' : Fin 5, i'.val < j'.val →
      ((List.finRange 5).filter (fun v => v != i' && v != j')).length = 3) i j hij
  have hsh_pw : shortsIdx.Pairwise (fun a b : Fin 5 => a.val < b.val) :=
    (by decide : (List.finRange 5).Pairwise (fun a b : Fin 5 => a.val < b.val)).filter _
  have hsh_sorted : ∀ a b (ha : a < shortsIdx.length) (hb : b < shortsIdx.length),
      a < b → (shortsIdx[a]).val < (shortsIdx[b]).val :=
    fun a b ha hb hab => List.pairwise_iff_getElem.mp hsh_pw a b ha hb hab
  have hsh_ne : ∀ a (ha : a < shortsIdx.length), shortsIdx[a] ≠ i ∧ shortsIdx[a] ≠ j := by
    intro a ha
    have hm : shortsIdx[a] ∈ shortsIdx := List.getElem_mem ha
    simp only [shortsIdx, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hm
    exact hm.2
  let s0 := shortsIdx[0]'(by omega); let s1 := shortsIdx[1]'(by omega); let s2 := shortsIdx[2]'(by omega)
  let tup := [h s0, h s1, h s2]
  have htup_mem : tup ∈ tt3List :=
    short_tt3_mem_tt3List (hne s0) (hne s1) (hne s2)
      (hshort s0 (hsh_ne 0 (by omega)).1 (hsh_ne 0 (by omega)).2)
      (hshort s1 (hsh_ne 1 (by omega)).1 (hsh_ne 1 (by omega)).2)
      (hshort s2 (hsh_ne 2 (by omega)).1 (hsh_ne 2 (by omega)).2)
      (hadj s0 s1 (hsh_sorted 0 1 (by omega) (by omega) (by decide)))
      (hadj s0 s2 (hsh_sorted 0 2 (by omega) (by omega) (by decide)))
      (hadj s1 s2 (hsh_sorted 1 2 (by omega) (by omega) (by decide)))
  let pX := (shortsIdx.filter (fun v => decide (v.val < i.val))).length
  let pY := (shortsIdx.filter (fun v => decide (v.val < j.val))).length
  have hp_props : pX < 4 ∧ pY < 4 ∧ pX ≤ pY ∧
      (∀ idx : Fin 3, (idx.val < pX ↔ (shortsIdx[idx.val]'(by omega)).val < i.val) ∧
                      (idx.val < pY ↔ (shortsIdx[idx.val]'(by omega)).val < j.val)) := by
    have hdec : ∀ (i' j' : Fin 5), i'.val < j'.val →
        let sh := (List.finRange 5).filter (fun v => v != i' && v != j')
        let px := (sh.filter (fun v => decide (v.val < i'.val))).length
        let py := (sh.filter (fun v => decide (v.val < j'.val))).length
        px < 4 ∧ py < 4 ∧ px ≤ py ∧
        (∀ idx : Fin 3, (idx.val < px ↔ (sh.getD idx.val 0).val < i'.val) ∧
                        (idx.val < py ↔ (sh.getD idx.val 0).val < j'.val)) := by decide
    have hd := hdec i j hij
    refine ⟨hd.1, hd.2.1, hd.2.2.1, fun idx => ?_⟩
    have hgd : shortsIdx.getD idx.val 0 = shortsIdx[idx.val]'(by omega) :=
      getD_eq_getElem shortsIdx idx.val 0 (by omega)
    simpa only [shortsIdx, pX, pY, hgd] using hd.2.2.2 idx
  rcases hp_props with ⟨hpX4, hpY4, hpXY, hp_iff⟩
  have hrelX : ∀ idx (hidx : idx < tup.length), tup[idx] ≠ [] ∧
      (idx < pX → IsFactorInf (tup[idx] ++ h i ++ tup[idx]) U) ∧
      (pX ≤ idx → IsFactorInf (h i ++ tup[idx] ++ h i) U) := by
    intro idx hidx
    have h3 : idx < 3 := by simpa [tup] using hidx
    have hget : tup[idx] = h (shortsIdx[idx]'(by omega)) := by
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> rfl
    rw [hget]
    refine ⟨hne _, fun hlt => hadj _ i ((hp_iff ⟨idx, h3⟩).1.mp hlt), fun hge => hadj i _ ?_⟩
    have hnot : ¬ ((shortsIdx[idx]'(by omega)).val < i.val) := fun hlt => by
      have : idx < pX := (hp_iff ⟨idx, h3⟩).1.mpr hlt; omega
    have hneq := (hsh_ne idx (by omega)).1
    have : (shortsIdx[idx]'(by omega)).val ≠ i.val := fun he => hneq (Fin.ext he)
    omega
  have hrelY : ∀ idx (hidx : idx < tup.length), tup[idx] ≠ [] ∧
      (idx < pY → IsFactorInf (tup[idx] ++ h j ++ tup[idx]) U) ∧
      (pY ≤ idx → IsFactorInf (h j ++ tup[idx] ++ h j) U) := by
    intro idx hidx
    have h3 : idx < 3 := by simpa [tup] using hidx
    have hget : tup[idx] = h (shortsIdx[idx]'(by omega)) := by
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> rfl
    rw [hget]
    refine ⟨hne _, fun hlt => hadj _ j ((hp_iff ⟨idx, h3⟩).2.mp hlt), fun hge => hadj j _ ?_⟩
    have hnot : ¬ ((shortsIdx[idx]'(by omega)).val < j.val) := fun hlt => by
      have : idx < pY := (hp_iff ⟨idx, h3⟩).2.mpr hlt; omega
    have hneq := (hsh_ne idx (by omega)).2
    have : (shortsIdx[idx]'(by omega)).val ≠ j.val := fun he => hneq (Fin.ext he)
    omega
  have hij_occ := hadj i j hij
  rcases isFactorInf_left (isFactorInf_left hij_occ) with ⟨q1, hq1⟩
  rcases isFactorInf_sub hij_occ with ⟨q2, hq2⟩
  rcases tau_sync_factor hlong_i hq1 with ⟨p1_, _, X, htp1, _, _, _, _, _, _, hXocc0, hu1_eq⟩
  rcases tau_sync_factor hlong_j hq2 with ⟨p2_, _, Y, htp2, _, _, _, _, _, _, hYocc0, hu2_eq⟩
  rcases typesTau_len_le htp1 with ⟨hs1_3, hp1_3⟩
  rcases typesTau_len_le htp2 with ⟨hs2_3, hp2_3⟩
  have hXfac : IsFactorInf X b5 := ⟨p1_, hXocc0⟩
  have hYfac : IsFactorInf Y b5 := ⟨p2_, hYocc0⟩
  have hX4 : 4 ≤ X.length := len3_excl_case2 htup_mem hpX4 hlong_i hXfac htp1 hu1_eq hrelX
  have hY4 : 4 ≤ Y.length := len3_excl_case2 htup_mem hpY4 hlong_j hYfac htp2 hu2_eq hrelY
  rcases tau_extract_u1u2u1 hlong_i hlong_j hXfac hYfac hu1_eq hu2_eq hij_occ with
    ⟨p1, p2, p3, p4, p5, p6, l, c12, c21, r, hp12, hp23, hp34, hp45, hp56,
     hXlen1, hc12len, hYlen, hc21len, hXlen2, hX1occ, hc12occ, hYocc, hc21occ, hX2occ,
     hl_mem, hl_le, hl_occ, hc12_mem, hc21_mem, hr_mem, hr_occ, hbig⟩
  have hfeas0 := case2Feasible0Fast_sound hlong_i hlong_j hs1_3 hp1_3 hs2_3 hp2_3 hXfac hYfac hu1_eq hu2_eq
    hrelX hrelY hp12 hp23 hp34 hp45 hp56 hXlen1 hc12len hYlen hc21len hXlen2
    hX1occ hc12occ hYocc hc21occ hX2occ hl_mem hl_le hl_occ hr_mem hr_occ hbig
  have hfeas := fun (af1 al1 af2 al2 : List (Fin 5)) (a : af1 <+: X) (b : al1 <:+ X) (c : af2 <+: Y) (d : al2 <:+ Y) =>
    case2Feasible_sound hlong_i hlong_j hXfac hYfac hu1_eq hu2_eq a b c d hrelX hrelY
      hp12 hp23 hp34 hp45 hp56 hXlen1 hc12len hYlen hc21len hXlen2
      hX1occ hc12occ hYocc hc21occ hX2occ hl_mem hl_le hl_occ hr_mem hr_occ hbig
  -- Obtain killCase2ConfigFast = true from case2_all_ok
  have hchk := (List.all_eq_true.mp case2_all_ok) tup htup_mem
  rw [show ([0, 1, 2, 3] : List Nat) = List.range 4 by rfl, beq_iff_eq.mp typesTauIvsLit_eq] at hchk
  have hchk1 := (List.all_eq_true.mp hchk) pX (List.mem_range.mpr hpX4)
  have hchk2 := (List.all_eq_true.mp hchk1) _ (List.mem_map.mpr ⟨(sTau (h i), pTau (h i)), htp1, rfl⟩)
  dsimp only at hchk2
  have hdomX0 := domForSlot_sound hlong_i hXfac hu1_eq List.nil_prefix List.nil_suffix hrelX
  have hdomY0 := domForSlot_sound hlong_j hYfac hu2_eq List.nil_prefix List.nil_suffix hrelY
  have hx_ne : (domForSlot0Fast domMS0Tbl tup pX (sTau (h i)) (pTau (h i))).isEmpty = false := by
    rw [domForSlot0Fast_eq _ _ hs1_3 hp1_3]; exact ZIv.isEmpty_eq_false_of_mem hdomX0
  have hy_ne : (domForSlot0Fast domMS0Tbl tup pY (sTau (h j)) (pTau (h j))).isEmpty = false := by
    rw [domForSlot0Fast_eq _ _ hs2_3 hp2_3]; exact ZIv.isEmpty_eq_false_of_mem hdomY0
  rcases hdx_eq : domForSlot0Fast domMS0Tbl tup pX (sTau (h i)) (pTau (h i)) with ⟨xLo, xHi⟩
  rw [hdx_eq] at hx_ne hchk2
  dsimp only at hchk2
  simp only [hx_ne, Bool.false_eq_true, ↓reduceIte] at hchk2
  have hchk3 := (List.all_eq_true.mp hchk2) pY (List.mem_range.mpr hpY4)
  simp only [show ¬ (pY < pX) by omega, ↓reduceIte] at hchk3
  have hchk4 := (List.all_eq_true.mp hchk3) _ (List.mem_map.mpr ⟨(sTau (h j), pTau (h j)), htp2, rfl⟩)
  dsimp only at hchk4
  rcases hdy_eq : domForSlot0Fast domMS0Tbl tup pY (sTau (h j)) (pTau (h j)) with ⟨yLo, yHi⟩
  rw [hdy_eq] at hy_ne hchk4
  dsimp only at hchk4
  simp only [hy_ne, Bool.false_eq_true, ↓reduceIte, tauDecFast_eq] at hchk4
  cases hh12 : tauDec (pTau (h i) ++ sTau (h j)) with
  | nil => rw [hh12] at hc12_mem; cases hc12_mem
  | cons a12 t12 =>
    cases hh21 : tauDec (pTau (h j) ++ sTau (h i)) with
    | nil => rw [hh21] at hc21_mem; cases hc21_mem
    | cons a21 t21 =>
      rw [hh12, hh21] at hchk4
      dsimp only at hchk4
      have hkill := (List.all_eq_true.mp ((List.all_eq_true.mp hchk4) c12 (by rwa [← hh12]))) c21 (by rwa [← hh21])
      rw [← hdx_eq, ← hdy_eq] at hkill
      have hk0 := killCase2ConfigFast_step0 hs1_3 hp1_3 hs2_3 hp2_3 hfeas0 hkill
      dsimp only at hk0
      have hgrowAf : ∀ (bound : ZIv) (W : List (Fin 5)) (m : ℕ), IsFactorInf W b5 → m + 1 ≤ W.length →
          (ZIv.inter bound (cyl (W.take (m + 1))).1).isEmpty = false →
          (W.take (m + 1), (cyl (W.take (m + 1))).1) ∈ growAf bound (W.take m) := by
        intro bound W m hW hml hne_b
        have htake : W.take (m + 1) = W.take m ++ [W[m]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
        have hcaf : (cyl (W.take (m + 1))).1.isEmpty = false := by
          have hfac : IsFactorInf (W.take (m + 1)) b5 := by rw [← List.take_append_drop (m + 1) W] at hW; exact isFactorInf_left hW
          exact isFactorInf_b5_cyl_nonempty hfac
        unfold growAf
        refine List.mem_filterMap.mpr ⟨W[m]'(by omega), allFin5_mem _, ?_⟩
        dsimp only
        rw [← htake]
        rcases hc_eq : (cyl (W.take (m + 1))).1 with ⟨lo, hi⟩
        rw [hc_eq] at hcaf hne_b
        simp [hc_eq, hcaf, hne_b]
      have hgrowAl : ∀ (bound : ZIv) (W : List (Fin 5)) (m : ℕ), IsFactorInf W b5 → m + 1 ≤ W.length →
          (ZIv.inter bound (lcyl (takeLast (m + 1) W))).isEmpty = false →
          (takeLast (m + 1) W, lcyl (takeLast (m + 1) W)) ∈ growAl bound (takeLast m W) := by
        intro bound W m hW hml hne_b
        have hdrop : takeLast (m + 1) W = W[W.length - (m + 1)]'(by omega) :: takeLast m W := by
          unfold takeLast
          have hidx : W.length - (m + 1) < W.length := by omega
          have hsucc : W.length - (m + 1) + 1 = W.length - m := by omega
          rw [List.drop_eq_getElem_cons hidx, hsucc]
        have hlal : (lcyl (takeLast (m + 1) W)).isEmpty = false := by
          have hfac : IsFactorInf (takeLast (m + 1) W) b5 := by
            rw [← List.take_append_drop (W.length - (m + 1)) W] at hW; exact isFactorInf_right hW
          exact ZIv.isEmpty_eq_false_of_mem (b5_occ_mem_lcyl hfac.choose_spec)
        unfold growAl
        refine List.mem_filterMap.mpr ⟨W[W.length - (m + 1)]'(by omega), allFin5_mem _, ?_⟩
        dsimp only
        rw [← hdrop]
        rcases hl_eq : lcyl (takeLast (m + 1) W) with ⟨lo, hi⟩
        rw [hl_eq] at hlal hne_b
        simp [hl_eq, hlal, hne_b]
      have hmem2 : ∀ (W : List (Fin 5)), IsFactorInf W b5 → 2 ≤ W.length →
          W.take 2 ∈ genFacsB5 2 ∧ takeLast 2 W ∈ genFacsB5 2 := by
        intro W hW h2
        have h1 : IsFactorInf (W.take 2) b5 := by rw [← List.take_append_drop 2 W] at hW; exact isFactorInf_left hW
        have h2' : IsFactorInf (takeLast 2 W) b5 := by rw [← List.take_append_drop (W.length - 2) W] at hW; exact isFactorInf_right hW
        exact ⟨by have := genFacsB5_complete h1; rwa [show (W.take 2).length = 2 by simp; omega] at this,
               by have := genFacsB5_complete h2'; rwa [show (takeLast 2 W).length = 2 by simp [takeLast]; omega] at this⟩
      have hmem2Lit : ∀ {w : List (Fin 5)}, w ∈ genFacsB5 2 → (w, (cyl w).1, lcyl w) ∈ ends2IvsLit := by
        intro w hw; rw [beq_iff_eq.mp ends2IvsLit_eq]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
      have hbuildX : ∀ {lsIvs rpIvs items c12c L21r afs als af al IX dIv},
          (af, (cyl af).1) ∈ afs → (al, lcyl al) ∈ als →
          evalCase2X lsIvs rpIvs items c12c L21r (cyl af).1 (lcyl al) = some (IX, dIv) →
          (af, al, IX, dIv) ∈ buildX lsIvs rpIvs items c12c L21r afs als := by
        intro lsIvs rpIvs items c12c L21r afs als af al IX dIv haf hal hev
        exact List.mem_flatMap.mpr ⟨(af, (cyl af).1), haf, List.mem_filterMap.mpr ⟨(al, lcyl al), hal, by simp [hev]⟩⟩
      have hbuildY : ∀ {lsIvs rpIvs items L12r c21c afs als af al IY},
          (af, (cyl af).1) ∈ afs → (al, lcyl al) ∈ als →
          evalCase2Y lsIvs rpIvs items L12r c21c (cyl af).1 (lcyl al) = some IY →
          (af, al, IY) ∈ buildY lsIvs rpIvs items L12r c21c afs als := by
        intro lsIvs rpIvs items L12r c21c afs als af al IY haf hal hev
        exact List.mem_flatMap.mpr ⟨(af, (cyl af).1), haf, List.mem_filterMap.mpr ⟨(al, lcyl al), hal, by simp [hev]⟩⟩
      -- Walk levels 2 -> 3 -> 4!
      rcases hmem2 X hXfac (by omega) with ⟨hXt2, hXl2⟩
      rcases hmem2 Y hYfac (by omega) with ⟨hYt2, hYl2⟩
      rcases evalCase2XY_of_case2Feasible (hfeas _ _ _ _ (List.take_prefix 2 X) (show takeLast 2 X <:+ X from List.drop_suffix _ X)
          (List.take_prefix 2 Y) (show takeLast 2 Y <:+ Y from List.drop_suffix _ Y)) with ⟨IX2, dIv2, IY2, h2a, h2b, h2c, h2d, h2X, h2Y, h2p⟩
      have hvx2 :=
        hbuildX
          (afs := ends2IvsLit.filterMap fun (af, caf, _) => if (ZIv.inter ((cyl c21).1.addPt (cyl c21).2) caf).isEmpty then none else some (af, caf))
          (als := ends2IvsLit.filterMap fun (al, _, lal) => if (ZIv.inter (cyl c12).1 lal).isEmpty then none else some (al, lal))
          (List.mem_filterMap.mpr ⟨(X.take 2, (cyl (X.take 2)).1, lcyl (X.take 2)), hmem2Lit hXt2, by simp [h2a]⟩)
          (List.mem_filterMap.mpr ⟨(takeLast 2 X, (cyl (takeLast 2 X)).1, lcyl (takeLast 2 X)), hmem2Lit hXl2, by simp [h2b]⟩) h2X
      have hvy2 :=
        hbuildY
          (afs := ends2IvsLit.filterMap fun (af, caf, _) => if (ZIv.inter ((cyl c12).1.addPt (cyl c12).2) caf).isEmpty then none else some (af, caf))
          (als := ends2IvsLit.filterMap fun (al, _, lal) => if (ZIv.inter (cyl c21).1 lal).isEmpty then none else some (al, lal))
          (List.mem_filterMap.mpr ⟨(Y.take 2, (cyl (Y.take 2)).1, lcyl (Y.take 2)), hmem2Lit hYt2, by simp [h2c]⟩)
          (List.mem_filterMap.mpr ⟨(takeLast 2 Y, (cyl (takeLast 2 Y)).1, lcyl (takeLast 2 Y)), hmem2Lit hYl2, by simp [h2d]⟩) h2Y
      have hk2 := (List.all_eq_true.mp ((List.all_eq_true.mp hk0) _ hvx2)) _ hvy2
      simp only [h2p, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk2
      rcases evalCase2XY_of_case2Feasible (hfeas _ _ _ _ (List.take_prefix 3 X) (show takeLast 3 X <:+ X from List.drop_suffix _ X)
          (List.take_prefix 3 Y) (show takeLast 3 Y <:+ Y from List.drop_suffix _ Y)) with ⟨IX3, dIv3, IY3, h3a, h3b, h3c, h3d, h3X, h3Y, h3p⟩
      have hvx3 :=
        hbuildX (hgrowAf _ X 2 hXfac (by omega) h3a) (hgrowAl _ X 2 hXfac (by omega) h3b) h3X
      have hvy3 :=
        hbuildY (hgrowAf _ Y 2 hYfac (by omega) h3c) (hgrowAl _ Y 2 hYfac (by omega) h3d) h3Y
      cases hx3 : buildX ((tauLcov (sTau (h i))).map lcyl) ((tauRcov (pTau (h i))).map fun r => (cyl r).1)
          (preSlotGo pX (sTau (h i)) (pTau (h i)) 0 tup) (cyl c12).1 ((cyl c21).1.addPt (cyl c21).2)
          (growAf ((cyl c21).1.addPt (cyl c21).2) (X.take 2)) (growAl (cyl c12).1 (takeLast 2 X)) with
      | nil => rw [hx3] at hvx3; cases hvx3
      | cons _ _ =>
        cases hy3 : buildY ((tauLcov (sTau (h j))).map lcyl) ((tauRcov (pTau (h j))).map fun r => (cyl r).1)
            (preSlotGo pY (sTau (h j)) (pTau (h j)) 0 tup) ((cyl c12).1.addPt (cyl c12).2) (cyl c21).1
            (growAf ((cyl c12).1.addPt (cyl c12).2) (Y.take 2)) (growAl (cyl c21).1 (takeLast 2 Y)) with
        | nil => rw [hy3] at hvy3; cases hvy3
        | cons _ _ =>
          rw [hx3, hy3] at hk2
          dsimp only at hk2
          have hk3 := (List.all_eq_true.mp ((List.all_eq_true.mp hk2) _ (by rwa [← hx3]))) _ (by rwa [← hy3])
          simp only [h3p, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk3
          rcases evalCase2XY_of_case2Feasible (hfeas _ _ _ _ (List.take_prefix 4 X) (show takeLast 4 X <:+ X from List.drop_suffix _ X)
              (List.take_prefix 4 Y) (show takeLast 4 Y <:+ Y from List.drop_suffix _ Y)) with ⟨IX4, dIv4, IY4, h4a, h4b, h4c, h4d, h4X, h4Y, h4p⟩
          have hvx4 :=
            hbuildX (hgrowAf _ X 3 hXfac (by omega) h4a) (hgrowAl _ X 3 hXfac (by omega) h4b) h4X
          have hvy4 :=
            hbuildY (hgrowAf _ Y 3 hYfac (by omega) h4c) (hgrowAl _ Y 3 hYfac (by omega) h4d) h4Y
          cases hx4 : buildX ((tauLcov (sTau (h i))).map lcyl) ((tauRcov (pTau (h i))).map fun r => (cyl r).1)
              (preSlotGo pX (sTau (h i)) (pTau (h i)) 0 tup) (cyl c12).1 ((cyl c21).1.addPt (cyl c21).2)
              (growAf ((cyl c21).1.addPt (cyl c21).2) (X.take 3)) (growAl (cyl c12).1 (takeLast 3 X)) with
          | nil => rw [hx4] at hvx4; cases hvx4
          | cons _ _ =>
            cases hy4 : buildY ((tauLcov (sTau (h j))).map lcyl) ((tauRcov (pTau (h j))).map fun r => (cyl r).1)
                (preSlotGo pY (sTau (h j)) (pTau (h j)) 0 tup) ((cyl c12).1.addPt (cyl c12).2) (cyl c21).1
                (growAf ((cyl c12).1.addPt (cyl c12).2) (Y.take 3)) (growAl (cyl c21).1 (takeLast 3 Y)) with
            | nil => rw [hy4] at hvy4; cases hvy4
            | cons _ _ =>
              rw [hx4, hy4] at hk3
              dsimp only at hk3
              have hk4 := (List.all_eq_true.mp ((List.all_eq_true.mp hk3) _ (by rwa [← hx4]))) _ (by rwa [← hy4])
              rw [h4p] at hk4; cases hk4

/-! ### Section 3: Packing Injectivity & Case 3+ (`no_tt3_3long`) -/

private theorem packBr6_inj {a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : List (Fin 5)}
    (hb1 : b1.length ≤ 3) (hc1 : c1.length ≤ 3) (hd1 : d1.length ≤ 3) (he1 : e1.length ≤ 3) (hf1 : f1.length ≤ 3)
    (hb2 : b2.length ≤ 3) (hc2 : c2.length ≤ 3) (hd2 : d2.length ≤ 3) (he2 : e2.length ≤ 3) (hf2 : f2.length ≤ 3)
    (h : packBr6 a1 b1 c1 d1 e1 f1 = packBr6 a2 b2 c2 d2 e2 f2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 ∧ f1 = f2 := by
  unfold packBr6 at h
  have hrw : ∀ u1 u2 u3 u4 u5 u6 : Nat,
      (u1 <<< 45) ||| (u2 <<< 36) ||| (u3 <<< 27) ||| (u4 <<< 18) ||| (u5 <<< 9) ||| u6 =
      ((((((((((u1 <<< 9) ||| u2) <<< 9) ||| u3) <<< 9) ||| u4) <<< 9) ||| u5) <<< 9) ||| u6) := by
    intro u1 u2 u3 u4 u5 u6
    rw [show 45 = 9 + 36 by rfl, or_shift_split, show 36 = 9 + 27 by rfl, or_shift_split,
        show 27 = 9 + 18 by rfl, or_shift_split, show 18 = 9 + 9 by rfl, or_shift_split]
  rw [hrw, hrw] at h
  have h1 := shift_or_inj (s := 9) (packB5_lt_of_le hf1) (packB5_lt_of_le hf2) h
  have h2 := shift_or_inj (s := 9) (packB5_lt_of_le he1) (packB5_lt_of_le he2) h1.1
  have h3 := shift_or_inj (s := 9) (packB5_lt_of_le hd1) (packB5_lt_of_le hd2) h2.1
  have h4 := shift_or_inj (s := 9) (packB5_lt_of_le hc1) (packB5_lt_of_le hc2) h3.1
  have h5 := shift_or_inj (s := 9) (packB5_lt_of_le hb1) (packB5_lt_of_le hb2) h4.1
  exact ⟨packB5_injective h5.1, packB5_injective h5.2, packB5_injective h4.2,
         packB5_injective h3.2, packB5_injective h2.2, packB5_injective h1.2⟩

private theorem packS3_inj {a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : List (Fin 5)}
    {l1 r1 l2 r2 : Nat}
    (hb1 : b1.length ≤ 3) (hc1 : c1.length ≤ 3) (hd1 : d1.length ≤ 3) (he1 : e1.length ≤ 3) (hf1 : f1.length ≤ 3)
    (hl1 : l1 < 32) (hr1 : r1 < 32)
    (hb2 : b2.length ≤ 3) (hc2 : c2.length ≤ 3) (hd2 : d2.length ≤ 3) (he2 : e2.length ≤ 3) (hf2 : f2.length ≤ 3)
    (hl2 : l2 < 32) (hr2 : r2 < 32)
    (h : packS3 a1 b1 c1 d1 e1 f1 l1 r1 = packS3 a2 b2 c2 d2 e2 f2 l2 r2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 ∧ f1 = f2 ∧ l1 = l2 ∧ r1 = r2 := by
  unfold packS3 at h
  rw [show 10 = 5 + 5 by rfl, or_shift_split, or_shift_split] at h
  have h1 := shift_or_inj (s := 5) (by omega) (by omega) h
  have h2 := shift_or_inj (s := 5) (by omega) (by omega) h1.1
  rcases packBr6_inj hb1 hc1 hd1 he1 hf1 hb2 hc2 hd2 he2 hf2 h2.1 with ⟨ra, rb, rc, rd, re, rf⟩
  exact ⟨ra, rb, rc, rd, re, rf, h2.2, h1.2⟩

private theorem l0Sets_len_le : l0Sets.length ≤ 32 := by decide
private theorem r0Sets_len_le : r0Sets.length ≤ 32 := by decide

private theorem lt_length_of_mem_getD {α : Type*} {xs : List (List α)} {id : Nat} {w : α}
    (hw : w ∈ xs.getD id []) : id < xs.length := by
  by_contra hge
  rw [getD_eq_default _ _ _ (Nat.le_of_not_lt hge)] at hw
  cases hw

private theorem l0_mem_len_le {id : Nat} {w : List (Fin 5)}
    (hw : w ∈ l0Sets.getD id []) : w.length ≤ 2 := by
  have hid : id < l0Sets.length := lt_length_of_mem_getD hw
  rw [getD_eq_getElem _ _ _ hid] at hw
  have hs := (List.all_eq_true.mp l0Sets_lens_ok) l0Sets[id] (List.getElem_mem hid)
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp hs) w hw)

private theorem r0_mem_len_le {id : Nat} {w : List (Fin 5)}
    (hw : w ∈ r0Sets.getD id []) : w.length ≤ 2 := by
  have hid : id < r0Sets.length := lt_length_of_mem_getD hw
  rw [getD_eq_getElem _ _ _ hid] at hw
  have hs := (List.all_eq_true.mp r0Sets_lens_ok) r0Sets[id] (List.getElem_mem hid)
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp hs) w hw)

private theorem l0Init_mem {s0 : List Bool} {w : List (Fin 5)}
    (hs : s0 ∈ sListTau) (hw : w ∈ tauLcov s0) :
    takeLast 2 w ∈ l0Sets.getD (l0InitIdx s0) [] := by
  have h := (List.all_eq_true.mp l0Init_ok) s0 hs
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.contains_iff_mem.mp (h.2 w hw)

private theorem r0Init_mem {p0 : List Bool} {w : List (Fin 5)}
    (hp : p0 ∈ pListTau) (hw : w ∈ tauRcov p0) :
    w.take 2 ∈ r0Sets.getD (r0InitIdx p0) [] := by
  have h := (List.all_eq_true.mp r0Init_ok) p0 hp
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.contains_iff_mem.mp (h.2 w hw)

private theorem l0Step_mem {id : Nat} {s0 l w : List (Fin 5)}
    (hid : id < l0Sets.length) (hs : s0 ∈ ([[], [1], [3]] : List (List (Fin 5))))
    (hl : l ∈ l0Sets.getD id []) (hw : w ∈ flcov (l ++ s0)) :
    takeLast 2 w ∈ l0Sets.getD (l0StepIdx id s0) [] := by
  have h := (List.all_eq_true.mp l0Step_ok) id (List.mem_range.mpr hid)
  have h1 := (List.all_eq_true.mp h) s0 hs
  have h2 := (List.all_eq_true.mp h1) l hl
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp h2) w hw)

private theorem r0Step_mem {id : Nat} {p0 r w : List (Fin 5)}
    (hid : id < r0Sets.length) (hp : p0 ∈ ([[], [0], [2]] : List (List (Fin 5))))
    (hr : r ∈ r0Sets.getD id []) (hw : w ∈ frcov (p0 ++ r)) :
    w.take 2 ∈ r0Sets.getD (r0StepIdx id p0) [] := by
  have h := (List.all_eq_true.mp r0Step_ok) id (List.mem_range.mpr hid)
  have h1 := (List.all_eq_true.mp h) p0 hp
  have h2 := (List.all_eq_true.mp h1) r hr
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp h2) w hw)

private theorem packBC0_inj {a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : List (Fin 5)}
    (hb1 : b1.length ≤ 10) (hc1 : c1.length ≤ 10) (hd1 : d1.length ≤ 10) (he1 : e1.length ≤ 3) (hf1 : f1.length ≤ 3)
    (hb2 : b2.length ≤ 10) (hc2 : c2.length ≤ 10) (hd2 : d2.length ≤ 10) (he2 : e2.length ≤ 3) (hf2 : f2.length ≤ 3)
    (h : packBC0 a1 b1 c1 d1 e1 f1 = packBC0 a2 b2 c2 d2 e2 f2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 ∧ f1 = f2 := by
  unfold packBC0 at h
  have hrw : ∀ u1 u2 u3 u4 u5 u6 : Nat,
      (u1 <<< 108) ||| (u2 <<< 78) ||| (u3 <<< 48) ||| (u4 <<< 18) ||| (u5 <<< 9) ||| u6 =
      ((((((((((u1 <<< 30) ||| u2) <<< 30) ||| u3) <<< 30) ||| u4) <<< 9) ||| u5) <<< 9) ||| u6) := by
    intro u1 u2 u3 u4 u5 u6
    rw [show 108 = 30 + 78 by rfl, or_shift_split, show 78 = 30 + 48 by rfl, or_shift_split,
        show 48 = 30 + 18 by rfl, or_shift_split, show 18 = 9 + 9 by rfl, or_shift_split]
  rw [hrw, hrw] at h
  have h1 := shift_or_inj (s := 9) (packB5_lt_of_le hf1) (packB5_lt_of_le hf2) h
  have h2 := shift_or_inj (s := 9) (packB5_lt_of_le he1) (packB5_lt_of_le he2) h1.1
  have h3 := shift_or_inj (s := 30) (packB5_lt_of_le hd1) (packB5_lt_of_le hd2) h2.1
  have h4 := shift_or_inj (s := 30) (packB5_lt_of_le hc1) (packB5_lt_of_le hc2) h3.1
  have h5 := shift_or_inj (s := 30) (packB5_lt_of_le hb1) (packB5_lt_of_le hb2) h4.1
  exact ⟨packB5_injective h5.1, packB5_injective h5.2, packB5_injective h4.2,
         packB5_injective h3.2, packB5_injective h2.2, packB5_injective h1.2⟩

private theorem packS2_inj {a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : List (Fin 5)}
    (hb1 : b1.length ≤ 6) (hc1 : c1.length ≤ 6) (hd1 : d1.length ≤ 6) (he1 : e1.length ≤ 3) (hf1 : f1.length ≤ 3)
    (hb2 : b2.length ≤ 6) (hc2 : c2.length ≤ 6) (hd2 : d2.length ≤ 6) (he2 : e2.length ≤ 3) (hf2 : f2.length ≤ 3)
    (h : packS2 a1 b1 c1 d1 e1 f1 = packS2 a2 b2 c2 d2 e2 f2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 ∧ f1 = f2 := by
  unfold packS2 at h
  have hrw : ∀ u1 u2 u3 u4 u5 u6 : Nat,
      (u1 <<< 72) ||| (u2 <<< 54) ||| (u3 <<< 36) ||| (u4 <<< 18) ||| (u5 <<< 9) ||| u6 =
      ((((((((((u1 <<< 18) ||| u2) <<< 18) ||| u3) <<< 18) ||| u4) <<< 9) ||| u5) <<< 9) ||| u6) := by
    intro u1 u2 u3 u4 u5 u6
    rw [show 72 = 18 + 54 by rfl, or_shift_split, show 54 = 18 + 36 by rfl, or_shift_split,
        show 36 = 18 + 18 by rfl, or_shift_split, show 18 = 9 + 9 by rfl, or_shift_split]
  rw [hrw, hrw] at h
  have h1 := shift_or_inj (s := 9) (packB5_lt_of_le hf1) (packB5_lt_of_le hf2) h
  have h2 := shift_or_inj (s := 9) (packB5_lt_of_le he1) (packB5_lt_of_le he2) h1.1
  have h3 := shift_or_inj (s := 18) (packB5_lt_of_le hd1) (packB5_lt_of_le hd2) h2.1
  have h4 := shift_or_inj (s := 18) (packB5_lt_of_le hc1) (packB5_lt_of_le hc2) h3.1
  have h5 := shift_or_inj (s := 18) (packB5_lt_of_le hb1) (packB5_lt_of_le hb2) h4.1
  exact ⟨packB5_injective h5.1, packB5_injective h5.2, packB5_injective h4.2,
         packB5_injective h3.2, packB5_injective h2.2, packB5_injective h1.2⟩

/-- Helper: extract coordinates of an occurrence of `l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r` in `b5`. -/
private theorem b5_occ_7coords {l X c1 Y c2 r : List (Fin 5)}
    (h : IsFactorInf (l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r) b5) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p2 = p1 + X.length ∧ p3 = p2 + c1.length ∧ p4 = p3 + Y.length ∧
      p5 = p4 + c2.length ∧ p6 = p5 + X.length ∧
      (lcyl l).mem (lambda' (prefixOf b5 p1)) ∧
      (cyl c1).1.mem (lambda' (prefixOf b5 p2)) ∧
      (cyl c1).2.toReal = lambda' c1 ∧
      ((cyl c1).1.addPt (cyl c1).2).mem (lambda' (prefixOf b5 p3)) ∧
      (cyl c2).1.mem (lambda' (prefixOf b5 p4)) ∧
      (cyl c2).2.toReal = lambda' c2 ∧
      ((cyl c2).1.addPt (cyl c2).2).mem (lambda' (prefixOf b5 p5)) ∧
      (cyl r).1.mem (lambda' (prefixOf b5 p6)) ∧
      (∀ j (hj : j < X.length), b5 (p1 + j) = X[j]) ∧
      (∀ j (hj : j < Y.length), b5 (p3 + j) = Y[j]) ∧
      (∀ j (hj : j < X.length), b5 (p5 + j) = X[j]) ∧
      lambda' (prefixOf b5 p2) = lambda' (prefixOf b5 p1) + lambda' X ∧
      lambda' (prefixOf b5 p3) = lambda' (prefixOf b5 p2) + lambda' c1 ∧
      lambda' (prefixOf b5 p4) = lambda' (prefixOf b5 p3) + lambda' Y ∧
      lambda' (prefixOf b5 p5) = lambda' (prefixOf b5 p4) + lambda' c2 ∧
      lambda' (prefixOf b5 p6) = lambda' (prefixOf b5 p5) + lambda' X := by
  rcases h with ⟨q, hq⟩
  let p1 := q + l.length; let p2 := p1 + X.length; let p3 := p2 + c1.length
  let p4 := p3 + Y.length; let p5 := p4 + c2.length; let p6 := p5 + X.length
  have hl : ∀ j (hj : j < l.length), b5 (q + j) = l[j] := fun j hj => by
    have h' := hq j (by simp; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = l ++ (X ++ c1 ++ Y ++ c2 ++ X ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_left hj] at h'; exact h'
  have hX1 : ∀ j (hj : j < X.length), b5 (p1 + j) = X[j] := fun j hj => by
    have h' := hq (l.length + j) (by simp; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = l ++ (X ++ (c1 ++ Y ++ c2 ++ X ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h'
    simpa [p1, Nat.add_assoc, Nat.add_sub_cancel_left] using h'
  have hc1 : ∀ j (hj : j < c1.length), b5 (p2 + j) = c1[j] := fun j hj => by
    have h' := hq (l.length + X.length + j) (by simp only [List.length_append]; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X) ++ (c1 ++ (Y ++ c2 ++ X ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h'
    have hsub : l.length + X.length + j - (l ++ X).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h'; simpa [p2, p1, Nat.add_assoc] using h'
  have hY : ∀ j (hj : j < Y.length), b5 (p3 + j) = Y[j] := fun j hj => by
    have h' := hq (l.length + X.length + c1.length + j) (by simp only [List.length_append]; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X ++ c1) ++ (Y ++ (c2 ++ X ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h'
    have hsub : l.length + X.length + c1.length + j - (l ++ X ++ c1).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h'; simpa [p3, p2, p1, Nat.add_assoc] using h'
  have hc2 : ∀ j (hj : j < c2.length), b5 (p4 + j) = c2[j] := fun j hj => by
    have h' := hq (l.length + X.length + c1.length + Y.length + j) (by simp only [List.length_append]; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X ++ c1 ++ Y) ++ (c2 ++ (X ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h'
    have hsub : l.length + X.length + c1.length + Y.length + j - (l ++ X ++ c1 ++ Y).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h'; simpa [p4, p3, p2, p1, Nat.add_assoc] using h'
  have hX2 : ∀ j (hj : j < X.length), b5 (p5 + j) = X[j] := fun j hj => by
    have h' := hq (l.length + X.length + c1.length + Y.length + c2.length + j) (by simp only [List.length_append]; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X ++ c1 ++ Y ++ c2) ++ (X ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h'
    have hsub : l.length + X.length + c1.length + Y.length + c2.length + j - (l ++ X ++ c1 ++ Y ++ c2).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h'; simpa [p5, p4, p3, p2, p1, Nat.add_assoc] using h'
  have hr : ∀ j (hj : j < r.length), b5 (p6 + j) = r[j] := fun j hj => by
    have h' := hq (l.length + X.length + c1.length + Y.length + c2.length + X.length + j) (by simp only [List.length_append]; omega)
    rw [List.getElem_append_right (by simp only [List.length_append]; omega)] at h'
    have hsub : l.length + X.length + c1.length + Y.length + c2.length + X.length + j - (l ++ X ++ c1 ++ Y ++ c2 ++ X).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h'; simpa [p6, p5, p4, p3, p2, p1, Nat.add_assoc] using h'
  rcases b5_occ_mem_cyl hc1 with ⟨hC1, hsh1⟩
  rcases b5_occ_mem_cyl hc2 with ⟨hC2, hsh2⟩
  exact ⟨p1, p2, p3, p4, p5, p6, rfl, rfl, rfl, rfl, rfl,
    b5_occ_mem_lcyl hl, hC1, hsh1, b5_occ_mem_lcyl hc1, hC2, hsh2, b5_occ_mem_lcyl hc2,
    (b5_occ_mem_cyl hr).1, hX1, hY, hX2,
    lambdaPrime_prefixOf_occ hX1, lambdaPrime_prefixOf_occ hc1, lambdaPrime_prefixOf_occ hY,
    lambdaPrime_prefixOf_occ hc2, lambdaPrime_prefixOf_occ hX2⟩

/-- Helper: extract coordinates of an occurrence of `l ++ X ++ r` in `b5`. -/
private theorem b5_occ_3coords {l X r : List (Fin 5)} (h : IsFactorInf (l ++ X ++ r) b5) :
    ∃ p1 p2 : ℕ, p2 = p1 + X.length ∧
      (lcyl l).mem (lambda' (prefixOf b5 p1)) ∧
      (cyl r).1.mem (lambda' (prefixOf b5 p2)) ∧
      (∀ j (hj : j < X.length), b5 (p1 + j) = X[j]) ∧
      lambda' (prefixOf b5 p2) = lambda' (prefixOf b5 p1) + lambda' X := by
  rcases h with ⟨q, hq⟩
  let p1 := q + l.length; let p2 := p1 + X.length
  have hl : ∀ j (hj : j < l.length), b5 (q + j) = l[j] := fun j hj => by
    have h' := hq j (by simp; omega); rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left hj] at h'; exact h'
  have hX : ∀ j (hj : j < X.length), b5 (p1 + j) = X[j] := fun j hj => by
    have h' := hq (l.length + j) (by simp; omega)
    rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h'
    simpa [p1, Nat.add_assoc, Nat.add_sub_cancel_left] using h'
  have hr : ∀ j (hj : j < r.length), b5 (p2 + j) = r[j] := fun j hj => by
    have h' := hq (l.length + X.length + j) (by simp only [List.length_append]; omega)
    rw [List.getElem_append_right (by simp only [List.length_append]; omega)] at h'
    have hsub : l.length + X.length + j - (l ++ X).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h'; simpa [p2, p1, Nat.add_assoc] using h'
  exact ⟨p1, p2, rfl, b5_occ_mem_lcyl hl, (b5_occ_mem_cyl hr).1, hX, lambdaPrime_prefixOf_occ hX⟩

private theorem minDist_lt_of_occ {X : List (Fin 5)} {p q : ℕ} {I1 I2 : ZIv}
    (hX : X ≠ [])
    (hp : ∀ j (hj : j < X.length), b5 (p + j) = X[j])
    (hq : ∀ j (hj : j < X.length), b5 (q + j) = X[j])
    (m1 : I1.mem (lambda' (prefixOf b5 p))) (m2 : I2.mem (lambda' (prefixOf b5 q))) :
    (ZIv.minDist I1 I2).toReal < |lambda' X| := by
  have hd := ZIv.minDist_lt_abs m1 m2
  have hs := cyl_dist_lt_abs_lambda hX hp hq
  rw [abs_sub_comm] at hs; linarith

private theorem minDist_lt_of_occ_end {X : List (Fin 5)} {p q : ℕ} {I1 I2 : ZIv}
    (hX : X ≠ [])
    (hp : ∀ j (hj : j < X.length), b5 (p + j) = X[j])
    (hq : ∀ j (hj : j < X.length), b5 (q + j) = X[j])
    (m1 : I1.mem (lambda' (prefixOf b5 (p + X.length))))
    (m2 : I2.mem (lambda' (prefixOf b5 (q + X.length)))) :
    (ZIv.minDist I1 I2).toReal < |lambda' X| := by
  have hd := ZIv.minDist_lt_abs m1 m2
  have hs := cyl_dist_lt_abs_lambda hX hp hq
  have he : lambda' (prefixOf b5 (p + X.length)) - lambda' (prefixOf b5 (q + X.length)) =
      -(lambda' (prefixOf b5 q) - lambda' (prefixOf b5 p)) := by
    rw [lambdaPrime_prefixOf_occ hp, lambdaPrime_prefixOf_occ hq]; ring
  rw [he, abs_neg] at hd; linarith

theorem feasible8_sound {c01a c01b c02a c02b c12a c12b l0a r0a l0b r0b X0 X1 X2 : List (Fin 5)}
    {l0s r0s : List (List (Fin 5))}
    (h0ne : X0 ≠ []) (h1ne : X1 ≠ []) (h2ne : X2 ≠ [])
    (hl0a : l0a ∈ l0s) (hr0a : r0a ∈ r0s) (hl0b : l0b ∈ l0s) (hr0b : r0b ∈ r0s)
    (h01 : IsFactorInf (l0a ++ X0 ++ c01a ++ X1 ++ c01b ++ X0 ++ r0a) b5)
    (h02 : IsFactorInf (l0b ++ X0 ++ c02a ++ X2 ++ c02b ++ X0 ++ r0b) b5)
    (h12 : IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5) :
    feasible8 c01a c01b c02a c02b c12a c12b l0s r0s = true := by
  rcases b5_occ_7coords h01 with
    ⟨a1, a2, a3, a4, a5, a6, ha2, ha3, ha4, ha5, ha6, hL0a', hC01a, hl01a, hL01a, hC01b, hl01b, hL01b, hR0a',
     hX0a1, hX1a, hX0a2, ea2, ea3, ea4, ea5, ea6⟩
  rcases b5_occ_7coords h02 with
    ⟨b1, b2, b3, b4, b5_, b6, hb2, hb3, hb4, hb5, hb6, hL0b', hC02a, hl02a, hL02a, hC02b, hl02b, hL02b, hR0b',
     hX0b1, hX2b, hX0b2, eb2, eb3, eb4, eb5, eb6⟩
  rcases b5_occ_7coords (show IsFactorInf ([] ++ X1 ++ c12a ++ X2 ++ c12b ++ X1 ++ []) b5 by simpa using h12) with
    ⟨g1, g2, g3, g4, g5, g6, hg2, hg3, hg4, hg5, hg6, _, hC12a, hl12a, hL12a, hC12b, hl12b, hL12b, _,
     hX1g1, hX2g, hX1g2, eg2, eg3, eg4, eg5, eg6⟩
  have hL0a : (ZIv.hull (l0s.map lcyl)).mem (lambda' (prefixOf b5 a1)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨l0a, hl0a, rfl⟩) hL0a'
  have hR0a : (ZIv.hull (r0s.map fun r => (cyl r).1)).mem (lambda' (prefixOf b5 a6)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨r0a, hr0a, rfl⟩) hR0a'
  have hL0b : (ZIv.hull (l0s.map lcyl)).mem (lambda' (prefixOf b5 b1)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨l0b, hl0b, rfl⟩) hL0b'
  have hR0b : (ZIv.hull (r0s.map fun r => (cyl r).1)).mem (lambda' (prefixOf b5 b6)) :=
    ZIv.mem_hull (List.mem_map.mpr ⟨r0b, hr0b, rfl⟩) hR0b'
  have hdom0 := ZIv.mem_inter
    (ZIv.mem_inter (mem_of_eq (ZIv.mem_sub hC01a hL0a) (by linarith : _ = lambda' X0))
                   (mem_of_eq (ZIv.mem_sub hR0a hL01b) (by linarith : _ = lambda' X0)))
    (ZIv.mem_inter (mem_of_eq (ZIv.mem_sub hC02a hL0b) (by linarith : _ = lambda' X0))
                   (mem_of_eq (ZIv.mem_sub hR0b hL02b) (by linarith : _ = lambda' X0)))
  have hdom1 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hC01b hL01a) (by linarith : _ = lambda' X1))
    (ZIv.mem_inter (mem_of_eq (ZIv.mem_sub hC12a (b5_prefix_mem_fullJ g1)) (by linarith : _ = lambda' X1))
                   (mem_of_eq (ZIv.mem_sub (b5_prefix_mem_fullJ g6) hL12b) (by linarith : _ = lambda' X1)))
  have hdom2 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hC02b hL02a) (by linarith : _ = lambda' X2))
    (mem_of_eq (ZIv.mem_sub hC12b hL12a) (by linarith : _ = lambda' X2))
  have hd01 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hL01b hL0a) (by simp only [ZPhiS.toReal_add, hl01a, hl01b]; linarith : _ = lambda' X0 + lambda' X1 + (ZPhiS.add (cyl c01a).2 (cyl c01b).2).toReal))
    (mem_of_eq (ZIv.mem_sub hR0a hC01a) (by simp only [ZPhiS.toReal_add, hl01a, hl01b]; linarith : _ = lambda' X0 + lambda' X1 + (ZPhiS.add (cyl c01a).2 (cyl c01b).2).toReal))
  have hd02 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hL02b hL0b) (by simp only [ZPhiS.toReal_add, hl02a, hl02b]; linarith : _ = lambda' X0 + lambda' X2 + (ZPhiS.add (cyl c02a).2 (cyl c02b).2).toReal))
    (mem_of_eq (ZIv.mem_sub hR0b hC02a) (by simp only [ZPhiS.toReal_add, hl02a, hl02b]; linarith : _ = lambda' X0 + lambda' X2 + (ZPhiS.add (cyl c02a).2 (cyl c02b).2).toReal))
  have hd12 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hL12b (b5_prefix_mem_fullJ g1)) (by simp only [ZPhiS.toReal_add, hl12a, hl12b]; linarith : _ = lambda' X1 + lambda' X2 + (ZPhiS.add (cyl c12a).2 (cyl c12b).2).toReal))
    (mem_of_eq (ZIv.mem_sub (b5_prefix_mem_fullJ g6) hC12a) (by simp only [ZPhiS.toReal_add, hl12a, hl12b]; linarith : _ = lambda' X1 + lambda' X2 + (ZPhiS.add (cyl c12a).2 (cyl c12b).2).toReal))
  let lb0 := ZPhiS.maxB (ZPhiS.maxB (ZIv.minDist (ZIv.hull (l0s.map lcyl)) ((cyl c01b).1.addPt (cyl c01b).2))
        (ZIv.minDist (ZIv.hull (l0s.map lcyl)) ((cyl c02b).1.addPt (cyl c02b).2)))
      (ZPhiS.maxB (ZIv.minDist ((cyl c01b).1.addPt (cyl c01b).2) ((cyl c02b).1.addPt (cyl c02b).2))
        (ZPhiS.maxB (ZIv.minDist (ZIv.hull (r0s.map fun r => (cyl r).1)) (cyl c01a).1)
          (ZPhiS.maxB (ZIv.minDist (ZIv.hull (r0s.map fun r => (cyl r).1)) (cyl c02a).1) (ZIv.minDist (cyl c01a).1 (cyl c02a).1))))
  let lb1 := ZPhiS.maxB (ZIv.minDist ((cyl c01a).1.addPt (cyl c01a).2) ((cyl c12b).1.addPt (cyl c12b).2))
      (ZIv.minDist (cyl c01b).1 (cyl c12a).1)
  let lb2 := ZPhiS.maxB (ZIv.minDist ((cyl c02a).1.addPt (cyl c02a).2) ((cyl c12a).1.addPt (cyl c12a).2))
      (ZIv.minDist (cyl c02b).1 (cyl c12b).1)
  have hlb0_lt : lb0.toReal < |lambda' X0| := by
    simp only [lb0, ZPhiS.maxB_toReal, max_lt_iff]
    refine ⟨⟨minDist_lt_of_occ h0ne hX0a1 hX0a2 hL0a hL01b,
             minDist_lt_of_occ h0ne hX0b1 hX0b2 hL0b hL02b⟩,
            minDist_lt_of_occ h0ne hX0a2 hX0b2 hL01b hL02b,
            minDist_lt_of_occ_end h0ne hX0a2 hX0a1 (by rwa [← ha6]) (by rwa [← ha2]),
            minDist_lt_of_occ_end h0ne hX0b2 hX0b1 (by rwa [← hb6]) (by rwa [← hb2]),
            minDist_lt_of_occ_end h0ne hX0a1 hX0b1 (by rwa [← ha2]) (by rwa [← hb2])⟩
  have hlb1_lt : lb1.toReal < |lambda' X1| := by
    simp only [lb1, ZPhiS.maxB_toReal, max_lt_iff]
    exact ⟨minDist_lt_of_occ h1ne hX1a hX1g2 hL01a hL12b,
           minDist_lt_of_occ_end h1ne hX1a hX1g1 (by rwa [← ha4]) (by rwa [← hg2])⟩
  have hlb2_lt : lb2.toReal < |lambda' X2| := by
    simp only [lb2, ZPhiS.maxB_toReal, max_lt_iff]
    exact ⟨minDist_lt_of_occ h2ne hX2b hX2g hL02a hL12a,
           minDist_lt_of_occ_end h2ne hX2b hX2g (by rwa [← hb4]) (by rwa [← hg4])⟩
  have hlb0_nn : 0 ≤ lb0.toReal := by
    simp only [lb0, ZPhiS.maxB_toReal]; exact le_trans (minDist_nonneg _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlb1_nn : 0 ≤ lb1.toReal := by
    simp only [lb1, ZPhiS.maxB_toReal]; exact le_trans (minDist_nonneg _ _) (le_max_left _ _)
  have hlb2_nn : 0 ≤ lb2.toReal := by
    simp only [lb2, ZPhiS.maxB_toReal]; exact le_trans (minDist_nonneg _ _) (le_max_left _ _)
  have ho01 : |lambda' X0 + lambda' X1 + (ZPhiS.add (cyl c01a).2 (cyl c01b).2).toReal| < |lambda' X0| := by
    have h := (b5_uvu_opposite_signs h0ne (by simp [h1ne] : c01a ++ X1 ++ c01b ≠ [])
      (isFactorInf_sub (by simpa [List.append_assoc] using h01))).2.2.2
    simp only [lambdaPrime_append] at h; simp only [ZPhiS.toReal_add, hl01a, hl01b]; convert h using 2; ring
  have ho02 : |lambda' X0 + lambda' X2 + (ZPhiS.add (cyl c02a).2 (cyl c02b).2).toReal| < |lambda' X0| := by
    have h := (b5_uvu_opposite_signs h0ne (by simp [h2ne] : c02a ++ X2 ++ c02b ≠ [])
      (isFactorInf_sub (by simpa [List.append_assoc] using h02))).2.2.2
    simp only [lambdaPrime_append] at h; simp only [ZPhiS.toReal_add, hl02a, hl02b]; convert h using 2; ring
  have ho12 : |lambda' X1 + lambda' X2 + (ZPhiS.add (cyl c12a).2 (cyl c12b).2).toReal| < |lambda' X1| := by
    have h := (b5_uvu_opposite_signs h1ne (by simp [h2ne] : c12a ++ X2 ++ c12b ≠ [])
      (by simpa [List.append_assoc] using h12)).2.2.2
    simp only [lambdaPrime_append] at h; simp only [ZPhiS.toReal_add, hl12a, hl12b]; convert h using 2; ring
  have hprop := prop3Feasible_sound hdom0 hdom1 hdom2
    (lambdaPrime_abs_lt_jSpan ⟨a1, hX0a1⟩) (lambdaPrime_abs_lt_jSpan ⟨a3, hX1a⟩) (lambdaPrime_abs_lt_jSpan ⟨b3, hX2b⟩)
    hlb0_nn hlb1_nn hlb2_nn hlb0_lt hlb1_lt hlb2_lt hd01 hd02 hd12 ho01 ho02 ho12
  dsimp only [lb0, lb1, lb2] at hprop
  clear lb0 lb1 lb2 hlb0_lt hlb1_lt hlb2_lt hlb0_nn hlb1_nn hlb2_nn ho01 ho02 ho12
  unfold feasible8 feasible8Fast
  simp only [cylFast, NatBST.lookup]
  simp only [ZIv.isEmpty_eq_false_of_mem hL0a, ZIv.isEmpty_eq_false_of_mem hR0a,
      ZIv.isEmpty_eq_false_of_mem hC01a, ZIv.isEmpty_eq_false_of_mem hC01b,
      ZIv.isEmpty_eq_false_of_mem hC02a, ZIv.isEmpty_eq_false_of_mem hC02b,
      ZIv.isEmpty_eq_false_of_mem hC12a, ZIv.isEmpty_eq_false_of_mem hC12b,
      ZIv.isEmpty_eq_false_of_mem hdom0, ZIv.isEmpty_eq_false_of_mem hdom1,
      ZIv.isEmpty_eq_false_of_mem hdom2, ZIv.isEmpty_eq_false_of_mem hd01,
      ZIv.isEmpty_eq_false_of_mem hd02, ZIv.isEmpty_eq_false_of_mem hd12,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact hprop

theorem feasible2Var_sound {l1 r1 l2 r2 c12a c12b X1 X2 : List (Fin 5)}
    (h1ne : X1 ≠ []) (h2ne : X2 ≠ [])
    (h1 : IsFactorInf (l1 ++ X1 ++ r1) b5)
    (h2 : IsFactorInf (l2 ++ X2 ++ r2) b5)
    (h12 : IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5) :
    feasible2Var l1 r1 l2 r2 c12a c12b = true := by
  rcases b5_occ_3coords h1 with ⟨a1, a2, ha2, hL1, hR1, hX1a, ea2⟩
  rcases b5_occ_3coords h2 with ⟨b1, b2, hb2, hL2, hR2, hX2b, eb2⟩
  rcases b5_occ_7coords (show IsFactorInf ([] ++ X1 ++ c12a ++ X2 ++ c12b ++ X1 ++ []) b5 by simpa using h12) with
    ⟨g1, g2, g3, g4, g5, g6, hg2, hg3, hg4, hg5, hg6, _, hC12a, hl12a, hL12a, hC12b, hl12b, hL12b, _,
     hX1g1, hX2g, hX1g2, eg2, eg3, eg4, eg5, eg6⟩
  have hI1 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hR1 hL1) (by linarith : _ = lambda' X1))
    (ZIv.mem_inter (mem_of_eq (ZIv.mem_sub hC12a (b5_prefix_mem_fullJ g1)) (by linarith : _ = lambda' X1))
                   (mem_of_eq (ZIv.mem_sub (b5_prefix_mem_fullJ g6) hL12b) (by linarith : _ = lambda' X1)))
  have hI2 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hR2 hL2) (by linarith : _ = lambda' X2))
    (mem_of_eq (ZIv.mem_sub hC12b hL12a) (by linarith : _ = lambda' X2))
  have hd12 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hL12b (b5_prefix_mem_fullJ g1)) (by simp only [ZPhiS.toReal_add, hl12a, hl12b]; linarith : _ = lambda' X1 + lambda' X2 + (ZPhiS.add (cyl c12a).2 (cyl c12b).2).toReal))
    (mem_of_eq (ZIv.mem_sub (b5_prefix_mem_fullJ g6) hC12a) (by simp only [ZPhiS.toReal_add, hl12a, hl12b]; linarith : _ = lambda' X1 + lambda' X2 + (ZPhiS.add (cyl c12a).2 (cyl c12b).2).toReal))
  let lb1 := ZPhiS.maxB (ZIv.minDist (lcyl l1) ((cyl c12b).1.addPt (cyl c12b).2))
      (ZIv.minDist (cyl r1).1 (cyl c12a).1)
  let lb2 := ZPhiS.maxB (ZIv.minDist (lcyl l2) ((cyl c12a).1.addPt (cyl c12a).2))
      (ZIv.minDist (cyl r2).1 (cyl c12b).1)
  have hlb1_lt : lb1.toReal < |lambda' X1| := by
    simp only [lb1, ZPhiS.maxB_toReal, max_lt_iff]
    exact ⟨minDist_lt_of_occ h1ne hX1a hX1g2 hL1 hL12b,
           minDist_lt_of_occ_end h1ne hX1a hX1g1 (by rwa [← ha2]) (by rwa [← hg2])⟩
  have hlb2_lt : lb2.toReal < |lambda' X2| := by
    simp only [lb2, ZPhiS.maxB_toReal, max_lt_iff]
    exact ⟨minDist_lt_of_occ h2ne hX2b hX2g hL2 hL12a,
           minDist_lt_of_occ_end h2ne hX2b hX2g (by rwa [← hb2]) (by rwa [← hg4])⟩
  have hlb1_nn : 0 ≤ lb1.toReal := by
    simp only [lb1, ZPhiS.maxB_toReal]; exact le_trans (minDist_nonneg _ _) (le_max_left _ _)
  have hlb2_nn : 0 ≤ lb2.toReal := by
    simp only [lb2, ZPhiS.maxB_toReal]; exact le_trans (minDist_nonneg _ _) (le_max_left _ _)
  have ho12 : |lambda' X1 + lambda' X2 + (ZPhiS.add (cyl c12a).2 (cyl c12b).2).toReal| < |lambda' X1| := by
    have h := (b5_uvu_opposite_signs h1ne (by simp [h2ne] : c12a ++ X2 ++ c12b ≠ [])
      (by simpa [List.append_assoc] using h12)).2.2.2
    simp only [lambdaPrime_append] at h; simp only [ZPhiS.toReal_add, hl12a, hl12b]; convert h using 2; ring
  have hprop := prop2Feasible_sound hI1 hI2
    (lambdaPrime_abs_lt_jSpan ⟨a1, hX1a⟩) (lambdaPrime_abs_lt_jSpan ⟨b1, hX2b⟩)
    hlb1_nn hlb2_nn hlb1_lt hlb2_lt hd12 ho12
  dsimp only [lb1, lb2] at hprop
  clear lb1 lb2 hlb1_lt hlb2_lt hlb1_nn hlb2_nn ho12
  unfold feasible2Var
  rcases hc12a : cyl c12a with ⟨C12a, l12a⟩
  rcases hc12b : cyl c12b with ⟨C12b, l12b⟩
  simp only [hc12a, hc12b] at hC12a hC12b hI1 hI2 hd12 hprop ⊢
  simp only [ZIv.isEmpty_eq_false_of_mem hL1, ZIv.isEmpty_eq_false_of_mem hR1,
      ZIv.isEmpty_eq_false_of_mem hL2, ZIv.isEmpty_eq_false_of_mem hR2,
      ZIv.isEmpty_eq_false_of_mem hC12a, ZIv.isEmpty_eq_false_of_mem hC12b,
      ZIv.isEmpty_eq_false_of_mem hI1, ZIv.isEmpty_eq_false_of_mem hI2,
      ZIv.isEmpty_eq_false_of_mem hd12, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact hprop

/-- Soundness of `x2IvCheck`: any `X2 ≠ []` occurring in both `l0 X2 r0` and `l1 X2 r1`
with opposite-sign bounds `|s0 + λ'(X2)| < abs0` and `|s1 + λ'(X2)| < abs1` lies in `x2IvCheck`. -/
theorem x2IvCheck_sound {l0 r0 l1 r1 X2 : List (Fin 5)} {abs0 s0 abs1 s1 : ZPhiS}
    (h2ne : X2 ≠ [])
    (h0 : IsFactorInf (l0 ++ X2 ++ r0) b5) (h1 : IsFactorInf (l1 ++ X2 ++ r1) b5)
    (hb0 : |s0.toReal + lambda' X2| < abs0.toReal)
    (hb1 : |s1.toReal + lambda' X2| < abs1.toReal) :
    (x2IvCheck l0 r0 l1 r1 abs0 s0 abs1 s1).mem (lambda' X2) := by
  rcases b5_occ_3coords h0 with ⟨a1, a2, ha2, hL0, hR0, hXa, ea2⟩
  rcases b5_occ_3coords h1 with ⟨b1, b2, hb2, hL1, hR1, hXb, eb2⟩
  let D0 := ZIv.inter (ZIv.sub (cyl r0).1 (lcyl l0)) (ZIv.sub (cyl r1).1 (lcyl l1))
  have hD0 : D0.mem (lambda' X2) := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hR0 hL0) (by linarith))
    (mem_of_eq (ZIv.mem_sub hR1 hL1) (by linarith))
  let D1 := ZIv.inter D0 ⟨ZPhiS.sub (ZPhiS.neg abs0) s0, ZPhiS.sub abs0 s0⟩
  have hD1 : D1.mem (lambda' X2) := ZIv.mem_inter hD0 ⟨by simp [ZPhiS.toReal_sub, ZPhiS.toReal_neg]; linarith [(abs_lt.mp hb0).1],
                                 by simp [ZPhiS.toReal_sub]; linarith [(abs_lt.mp hb0).2]⟩
  let D2 := ZIv.inter D1 ⟨ZPhiS.sub (ZPhiS.neg abs1) s1, ZPhiS.sub abs1 s1⟩
  have hD2 : D2.mem (lambda' X2) := ZIv.mem_inter hD1 ⟨by simp [ZPhiS.toReal_sub, ZPhiS.toReal_neg]; linarith [(abs_lt.mp hb1).1],
                                 by simp [ZPhiS.toReal_sub]; linarith [(abs_lt.mp hb1).2]⟩
  let lb := ZPhiS.maxB (ZIv.minDist (lcyl l0) (lcyl l1)) (ZIv.minDist (cyl r0).1 (cyl r1).1)
  have hlb_lt : lb.toReal < |lambda' X2| := by
    simp only [lb, ZPhiS.maxB_toReal, max_lt_iff]
    exact ⟨minDist_lt_of_occ h2ne hXa hXb hL0 hL1,
           minDist_lt_of_occ_end h2ne hXa hXb (by rwa [← ha2]) (by rwa [← hb2])⟩
  have hsp := abs_lt.mp (lambdaPrime_abs_lt_jSpan ⟨a1, hXa⟩)
  have hpn : (ZIv.inter D2 ⟨lb, ZPhiS.jSpan⟩).isEmpty = false ∨
      (ZIv.inter D2 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩).isEmpty = false := by
    rcases lt_or_gt_of_ne (lambdaPrime_ne_zero_of_ne_nil h2ne) with hn | hp
    · rw [abs_of_neg hn] at hlb_lt
      right
      exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_inter hD2
        ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hsp.1], by simp [ZPhiS.toReal_neg]; linarith⟩)
    · rw [abs_of_pos hp] at hlb_lt
      left
      exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_inter hD2 ⟨hlb_lt, hsp.2⟩)
  unfold x2IvCheck
  dsimp only
  dsimp only [D2, D1, D0, lb] at hD2 hpn
  simp only [ZIv.isEmpty_eq_false_of_mem hL0, ZIv.isEmpty_eq_false_of_mem hR0,
      ZIv.isEmpty_eq_false_of_mem hL1, ZIv.isEmpty_eq_false_of_mem hR1,
      ZIv.isEmpty_eq_false_of_mem hD2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases hpn with hp | hn
  · simp [hp, hD2]
  · simp [hn, hD2]

/-- Soundness of `x2SoundFeasS2`. -/
theorem x2SoundFeasS2_sound {l2 r2 x1 c12a c12b X2 : List (Fin 5)}
    (hx1 : x1 ≠ []) (h2ne : X2 ≠ [])
    (h0 : IsFactorInf (l2 ++ X2 ++ r2) b5)
    (h1 : IsFactorInf (x1 ++ c12a ++ X2 ++ c12b ++ x1) b5) :
    x2SoundFeasS2 l2 r2 x1 c12a c12b = true := by
  have h1' : IsFactorInf ((x1 ++ c12a) ++ X2 ++ (c12b ++ x1)) b5 := by simpa [List.append_assoc] using h1
  rcases b5_occ_3coords h0 with ⟨a1, a2, ha2, hL0, hR0, hXa, ea2⟩
  rcases b5_occ_3coords h1' with ⟨b1, b2, hb2, hL1, hR1, hXb, eb2⟩
  have hD0 := ZIv.mem_inter
    (mem_of_eq (ZIv.mem_sub hR0 hL0) (by linarith : _ = lambda' X2))
    (mem_of_eq (ZIv.mem_sub hR1 hL1) (by linarith : _ = lambda' X2))
  have hsh_x1 : (cyl x1).2.toReal = lambda' x1 := (b5_occ_mem_cyl (isFactorInf_left (isFactorInf_left (isFactorInf_left (isFactorInf_left h1)))).choose_spec).2
  have hsh_a : (cyl c12a).2.toReal = lambda' c12a :=
    (b5_occ_mem_cyl (isFactorInf_right (isFactorInf_left (isFactorInf_left (isFactorInf_left h1)))).choose_spec).2
  have hsh_b : (cyl c12b).2.toReal = lambda' c12b :=
    (b5_occ_mem_cyl (isFactorInf_right (isFactorInf_left h1)).choose_spec).2
  have hopp := (b5_uvu_opposite_signs hx1 (by simp [h2ne] : c12a ++ X2 ++ c12b ≠ [])
    (by simpa [List.append_assoc] using h1)).2.2.2
  simp only [lambdaPrime_append] at hopp
  have hb1 : |(ZPhiS.add (cyl x1).2 (ZPhiS.add (cyl c12a).2 (cyl c12b).2)).toReal + lambda' X2| <
      (ZPhiS.absB (cyl x1).2).toReal := by
    rw [ZPhiS.absB_toReal, ZPhiS.toReal_add, ZPhiS.toReal_add, hsh_x1, hsh_a, hsh_b]
    convert hopp using 2; ring
  have hD1 := ZIv.mem_inter hD0
    (I2 := ⟨ZPhiS.sub (ZPhiS.neg (ZPhiS.absB (cyl x1).2)) (ZPhiS.add (cyl x1).2 (ZPhiS.add (cyl c12a).2 (cyl c12b).2)),
            ZPhiS.sub (ZPhiS.absB (cyl x1).2) (ZPhiS.add (cyl x1).2 (ZPhiS.add (cyl c12a).2 (cyl c12b).2))⟩)
    ⟨by simp only [ZPhiS.toReal_sub, ZPhiS.toReal_neg]; linarith [(abs_lt.mp hb1).1],
     by simp only [ZPhiS.toReal_sub]; linarith [(abs_lt.mp hb1).2]⟩
  have hlb_lt : (ZPhiS.maxB (ZIv.minDist (lcyl l2) (lcyl (x1 ++ c12a)))
      (ZIv.minDist (cyl r2).1 (cyl (c12b ++ x1)).1)).toReal < |lambda' X2| := by
    simp only [ZPhiS.maxB_toReal, max_lt_iff]
    exact ⟨minDist_lt_of_occ h2ne hXa hXb hL0 hL1,
           minDist_lt_of_occ_end h2ne hXa hXb (by rwa [← ha2]) (by rwa [← hb2])⟩
  have hsp := abs_lt.mp (lambdaPrime_abs_lt_jSpan ⟨a1, hXa⟩)
  unfold x2SoundFeasS2
  dsimp only
  simp only [ZIv.isEmpty_eq_false_of_mem hL0, ZIv.isEmpty_eq_false_of_mem hR0,
      ZIv.isEmpty_eq_false_of_mem hL1, ZIv.isEmpty_eq_false_of_mem hR1,
      ZIv.isEmpty_eq_false_of_mem hD1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true']
  rcases lt_or_gt_of_ne (lambdaPrime_ne_zero_of_ne_nil h2ne) with hn | hp
  · rw [abs_of_neg hn] at hlb_lt
    right
    exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_inter hD1
      ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hsp.1], by simp [ZPhiS.toReal_neg]; linarith⟩)
  · rw [abs_of_pos hp] at hlb_lt
    left
    exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_inter hD1 ⟨hlb_lt, hsp.2⟩)

/-- Helper: 1-step `fB5` desub of `l ++ X ++ r` (`6 ≤ |X|`). -/
private theorem b5_fB5_desub_lxr {l X r : List (Fin 5)} (hX6 : 6 ≤ X.length)
    (hocc : IsFactorInf (l ++ X ++ r) b5) :
    ∃ X' nl nr : List (Fin 5),
      1 ≤ X'.length ∧ X'.length < X.length ∧
      X = sOf X ++ applyMorph fB5 X' ++ pOf X ∧
      nl ∈ flcov (l ++ sOf X) ∧ nr ∈ frcov (pOf X ++ r) ∧
      IsFactorInf (nl ++ X' ++ nr) b5 := by
  rcases hocc with ⟨q, hq⟩
  have hXocc : ∀ j (hj : j < X.length), b5 (q + l.length + j) = X[j] := fun j hj => by
    have h := hq (l.length + j) (by simp; omega)
    rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  rcases fB5_sync_factor (by omega : 3 ≤ X.length) hXocc with ⟨p₁, p₂, X', hp12, hb1, hb2, hX'len, hX'occ, hXeq, hshr⟩
  have hls : ∀ j (hj : j < (l ++ sOf X).length), b5 (q + j) = (l ++ sOf X)[j] := by
    intro j hj
    by_cases h1 : j < l.length
    · rw [List.getElem_append_left h1]
      have h := hq j (by simp; omega); rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left h1] at h; exact h
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - l.length < (sOf X).length := by simp at hj; omega
      rw [show q + j = q + l.length + (j - l.length) by omega, hXocc _ (by have := sOf_length_le_one X; omega)]
      rw [getElem_eq_of_eq hXeq]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases b5_lcov_step (by simp; omega : q + (l ++ sOf X).length = blockStart p₁) hls with ⟨nl, hnl_mem, hnl_le, hnl_occ⟩
  have hpr : ∀ j (hj : j < (pOf X ++ r).length), b5 (blockStart p₂ + j) = (pOf X ++ r)[j] := by
    intro j hj
    by_cases h1 : j < (pOf X).length
    · rw [List.getElem_append_left h1]
      have hps : (pOf X).length ≤ X.length := by have := pOf_length_le_one X; omega
      rw [show blockStart p₂ + j = q + l.length + (X.length - (pOf X).length + j) by omega, hXocc _ (by omega)]
      have hlen_X := congrArg List.length hXeq; simp only [List.length_append] at hlen_X
      rw [getElem_eq_of_eq hXeq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · rw [List.getElem_append_right (by omega)]
      rw [show blockStart p₂ + j = q + (l.length + X.length + (j - (pOf X).length)) by have := pOf_length_le_one X; omega]
      have h := hq (l.length + X.length + (j - (pOf X).length)) (by simp at hj ⊢; omega)
      have hge : (l ++ X).length ≤ l.length + X.length + (j - (pOf X).length) := by simp
      rw [List.getElem_append_right hge] at h
      have hsub : l.length + X.length + (j - (pOf X).length) - (l ++ X).length = j - (pOf X).length := by simp
      rw [getElem_idx_eq hsub] at h; exact h
  rcases b5_rcov_step hpr with ⟨nr, hnr_mem, hnr_occ⟩
  refine ⟨X', nl, nr, by omega, hshr hX6, hXeq, hnl_mem, hnr_mem, ?_⟩
  refine ⟨p₁ - nl.length, fun j hj => ?_⟩
  by_cases h1 : j < nl.length
  · rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_left h1]; exact hnl_occ j h1
  · by_cases h2 : j < nl.length + X'.length
    · rw [getElem_eq_of_eq (List.append_assoc _ _ _), List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      rw [show p₁ - nl.length + j = p₁ + (j - nl.length) by omega]; exact hX'occ _ (by omega)
    · rw [List.getElem_append_right (by simp; omega)]
      rw [getElem_idx_eq (show j - (nl ++ X').length = j - nl.length - X'.length by simp; omega)]
      rw [show p₁ - nl.length + j = p₂ + (j - nl.length - X'.length) by omega]; exact hnr_occ _ (by simp at hj; omega)

/-- Helper: 1-step `fB5` desub of `l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r` (`6 ≤ |X|, 6 ≤ |Y|`). -/
private theorem b5_fB5_desub_xcycx {l X c1 Y c2 r : List (Fin 5)} (hX6 : 6 ≤ X.length) (hY6 : 6 ≤ Y.length)
    (hocc : IsFactorInf (l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r) b5) :
    ∃ X' Y' nl c1' c2' nr : List (Fin 5),
      1 ≤ X'.length ∧ X'.length < X.length ∧ 1 ≤ Y'.length ∧ Y'.length < Y.length ∧
      X = sOf X ++ applyMorph fB5 X' ++ pOf X ∧
      Y = sOf Y ++ applyMorph fB5 Y' ++ pOf Y ∧
      nl ∈ flcov (l ++ sOf X) ∧ nr ∈ frcov (pOf X ++ r) ∧
      c1' ∈ fdec (pOf X ++ c1 ++ sOf Y) ∧ c2' ∈ fdec (pOf Y ++ c2 ++ sOf X) ∧
      IsFactorInf (nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr) b5 := by
  rcases hocc with ⟨q, hq⟩
  have hX1 : ∀ j (hj : j < X.length), b5 (q + l.length + j) = X[j] := fun j hj => by
    have h := hq (l.length + j) (by simp; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = l ++ (X ++ (c1 ++ Y ++ c2 ++ X ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at h
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using h
  have hY : ∀ j (hj : j < Y.length), b5 (q + l.length + X.length + c1.length + j) = Y[j] := fun j hj => by
    have h := hq (l.length + X.length + c1.length + j) (by simp only [List.length_append]; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X ++ c1) ++ (Y ++ (c2 ++ X ++ r)) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h
    have hsub : l.length + X.length + c1.length + j - (l ++ X ++ c1).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  have hX2 : ∀ j (hj : j < X.length), b5 (q + l.length + X.length + c1.length + Y.length + c2.length + j) = X[j] := fun j hj => by
    have h := hq (l.length + X.length + c1.length + Y.length + c2.length + j) (by simp only [List.length_append]; omega)
    have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X ++ c1 ++ Y ++ c2) ++ (X ++ r) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h
    have hsub : l.length + X.length + c1.length + Y.length + c2.length + j - (l ++ X ++ c1 ++ Y ++ c2).length = j := by simp only [List.length_append]; omega
    rw [getElem_idx_eq hsub] at h; simpa [Nat.add_assoc] using h
  rcases fB5_sync_factor (by omega : 3 ≤ X.length) hX1 with ⟨p1, p2, X', hp12, hb1, hb2, hX'len, hX'occ, hXeq, hXshr⟩
  rcases fB5_sync_factor (by omega : 3 ≤ Y.length) hY with ⟨p3, p4, Y', hp34, hb3, hb4, hY'len, hY'occ, hYeq, hYshr⟩
  rcases fB5_sync_factor (by omega : 3 ≤ X.length) hX2 with ⟨p5, p6, X'', hp56, hb5, hb6, hX''len, hX''occ, hXeq2, _⟩
  have hXeq' : X'' = X' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hXeq.symm.trans hXeq2))).symm
  subst X''
  have hp23 : p2 ≤ p3 := by
    have := pOf_length_le_one X; have := sOf_length_le_one Y
    have hbl : blockStart p2 ≤ blockStart p3 := by omega
    by_contra hgt; have := blockStart_strictMono (Nat.lt_of_not_ge hgt); omega
  have hp45 : p4 ≤ p5 := by
    have := pOf_length_le_one Y; have := sOf_length_le_one X
    have hbl : blockStart p4 ≤ blockStart p5 := by omega
    by_contra hgt; have := blockStart_strictMono (Nat.lt_of_not_ge hgt); omega
  have hc1_occ : ∀ j (hj : j < (pOf X ++ c1 ++ sOf Y).length), b5 (blockStart p2 + j) = (pOf X ++ c1 ++ sOf Y)[j] := by
    intro j hj
    have hpsX := pOf_length_le_one X; have hssY := sOf_length_le_one Y
    by_cases a1 : j < (pOf X).length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left a1]
      rw [show blockStart p2 + j = q + l.length + (X.length - (pOf X).length + j) by omega, hX1 _ (by omega)]
      have hl := congrArg List.length hXeq; simp only [List.length_append] at hl
      rw [getElem_eq_of_eq hXeq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · by_cases a2 : j < (pOf X).length + c1.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [show blockStart p2 + j = q + (l.length + X.length + (j - (pOf X).length)) by omega]
        have h := hq (l.length + X.length + (j - (pOf X).length)) (by simp only [List.length_append]; omega)
        have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X) ++ (c1 ++ (Y ++ c2 ++ X ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h
        have hsub : l.length + X.length + (j - (pOf X).length) - (l ++ X).length = j - (pOf X).length := by simp only [List.length_append]; omega
        rw [getElem_idx_eq hsub] at h; exact h
      · rw [List.getElem_append_right (by simp; omega)]
        have hj' : j - (pOf X ++ c1).length < (sOf Y).length := by simp at hj ⊢; omega
        rw [show blockStart p2 + j = q + l.length + X.length + c1.length + (j - (pOf X ++ c1).length) by simp; omega,
            hY _ (by omega)]
        rw [getElem_eq_of_eq hYeq]; rw [List.getElem_append_left (by simp only [List.length_append] at hj' ⊢; omega), List.getElem_append_left hj']
  rcases b5_fdec_step hp23 (by have := pOf_length_le_one X; have := sOf_length_le_one Y; simp; omega) hc1_occ with
    ⟨hc1'_mem, hc1'_len, hc1'_occ⟩
  set c1' := List.ofFn (fun i : Fin (p3 - p2) => b5 (p2 + i.val))
  have hc2_occ : ∀ j (hj : j < (pOf Y ++ c2 ++ sOf X).length), b5 (blockStart p4 + j) = (pOf Y ++ c2 ++ sOf X)[j] := by
    intro j hj
    have hpsY := pOf_length_le_one Y; have hssX := sOf_length_le_one X
    by_cases a1 : j < (pOf Y).length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left a1]
      rw [show blockStart p4 + j = q + l.length + X.length + c1.length + (Y.length - (pOf Y).length + j) by omega, hY _ (by omega)]
      have hl := congrArg List.length hYeq; simp only [List.length_append] at hl
      rw [getElem_eq_of_eq hYeq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · by_cases a2 : j < (pOf Y).length + c2.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [show blockStart p4 + j = q + (l.length + X.length + c1.length + Y.length + (j - (pOf Y).length)) by omega]
        have h := hq (l.length + X.length + c1.length + Y.length + (j - (pOf Y).length)) (by simp only [List.length_append]; omega)
        have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = (l ++ X ++ c1 ++ Y) ++ (c2 ++ (X ++ r)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega)] at h
        have hsub : l.length + X.length + c1.length + Y.length + (j - (pOf Y).length) - (l ++ X ++ c1 ++ Y).length =
            j - (pOf Y).length := by simp only [List.length_append]; omega
        rw [getElem_idx_eq hsub] at h; exact h
      · rw [List.getElem_append_right (by simp; omega)]
        have hj' : j - (pOf Y ++ c2).length < (sOf X).length := by simp at hj ⊢; omega
        rw [show blockStart p4 + j = q + l.length + X.length + c1.length + Y.length + c2.length + (j - (pOf Y ++ c2).length) by simp; omega,
            hX2 _ (by omega)]
        rw [getElem_eq_of_eq hXeq]; rw [List.getElem_append_left (by simp only [List.length_append] at hj' ⊢; omega), List.getElem_append_left hj']
  rcases b5_fdec_step hp45 (by have := pOf_length_le_one Y; have := sOf_length_le_one X; simp; omega) hc2_occ with
    ⟨hc2'_mem, hc2'_len, hc2'_occ⟩
  set c2' := List.ofFn (fun i : Fin (p5 - p4) => b5 (p4 + i.val))
  have hls : ∀ j (hj : j < (l ++ sOf X).length), b5 (q + j) = (l ++ sOf X)[j] := by
    intro j hj
    by_cases a1 : j < l.length
    · rw [List.getElem_append_left a1]
      have h := hq j (by simp; omega)
      have hrw : l ++ X ++ c1 ++ Y ++ c2 ++ X ++ r = l ++ (X ++ c1 ++ Y ++ c2 ++ X ++ r) := by simp [List.append_assoc]
      rw [getElem_eq_of_eq hrw, List.getElem_append_left a1] at h; exact h
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - l.length < (sOf X).length := by simp at hj; omega
      rw [show q + j = q + l.length + (j - l.length) by omega, hX1 _ (by have := sOf_length_le_one X; omega)]
      rw [getElem_eq_of_eq hXeq]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
  rcases b5_lcov_step (by simp; omega : q + (l ++ sOf X).length = blockStart p1) hls with ⟨nl, hnl_mem, hnl_le, hnl_occ⟩
  have hpr : ∀ j (hj : j < (pOf X ++ r).length), b5 (blockStart p6 + j) = (pOf X ++ r)[j] := by
    intro j hj
    by_cases a1 : j < (pOf X).length
    · rw [List.getElem_append_left a1]
      have hps := pOf_length_le_one X
      rw [show blockStart p6 + j = q + l.length + X.length + c1.length + Y.length + c2.length + (X.length - (pOf X).length + j) by omega,
          hX2 _ (by omega)]
      have hl := congrArg List.length hXeq; simp only [List.length_append] at hl
      rw [getElem_eq_of_eq hXeq]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    · rw [List.getElem_append_right (by omega)]
      rw [show blockStart p6 + j = q + (l.length + X.length + c1.length + Y.length + c2.length + X.length + (j - (pOf X).length)) by have := pOf_length_le_one X; omega]
      have h := hq (l.length + X.length + c1.length + Y.length + c2.length + X.length + (j - (pOf X).length)) (by simp at hj ⊢; omega)
      have hge : (l ++ X ++ c1 ++ Y ++ c2 ++ X).length ≤ l.length + X.length + c1.length + Y.length + c2.length + X.length + (j - (pOf X).length) := by
        simp only [List.length_append]; omega
      rw [List.getElem_append_right hge] at h
      have hsub : l.length + X.length + c1.length + Y.length + c2.length + X.length + (j - (pOf X).length) - (l ++ X ++ c1 ++ Y ++ c2 ++ X).length =
          j - (pOf X).length := by simp only [List.length_append]; omega
      rw [getElem_idx_eq hsub] at h; exact h
  rcases b5_rcov_step hpr with ⟨nr, hnr_mem, hnr_occ⟩
  refine ⟨X', Y', nl, c1', c2', nr, by omega, hXshr hX6, by omega, hYshr hY6,
    hXeq, hYeq, hnl_mem, hnr_mem, hc1'_mem, hc2'_mem, ?_⟩
  refine ⟨p1 - nl.length, fun j hj => ?_⟩
  by_cases a1 : j < nl.length
  · have hrw : nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr = nl ++ (X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr) := by simp [List.append_assoc]
    rw [getElem_eq_of_eq hrw, List.getElem_append_left a1]; exact hnl_occ j a1
  · by_cases a2 : j < nl.length + X'.length
    · have hrw : nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr = nl ++ (X' ++ (c1' ++ Y' ++ c2' ++ X' ++ nr)) := by simp [List.append_assoc]
      rw [getElem_eq_of_eq hrw, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      rw [show p1 - nl.length + j = p1 + (j - nl.length) by omega]; exact hX'occ _ (by omega)
    · by_cases a3 : j < nl.length + X'.length + c1'.length
      · have hrw : nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr = (nl ++ X') ++ (c1' ++ (Y' ++ c2' ++ X' ++ nr)) := by simp [List.append_assoc]
        rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
        rw [getElem_idx_eq (show j - (nl ++ X').length = j - nl.length - X'.length by simp; omega)]
        rw [show p1 - nl.length + j = p2 + (j - nl.length - X'.length) by omega]; exact hc1'_occ _ (by omega)
      · by_cases a4 : j < nl.length + X'.length + c1'.length + Y'.length
        · have hrw : nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr = (nl ++ X' ++ c1') ++ (Y' ++ (c2' ++ X' ++ nr)) := by simp [List.append_assoc]
          rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
          rw [getElem_idx_eq (show j - (nl ++ X' ++ c1').length = j - nl.length - X'.length - c1'.length by simp; omega)]
          rw [show p1 - nl.length + j = p3 + (j - nl.length - X'.length - c1'.length) by omega]; exact hY'occ _ (by omega)
        · by_cases a5 : j < nl.length + X'.length + c1'.length + Y'.length + c2'.length
          · have hrw : nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr = (nl ++ X' ++ c1' ++ Y') ++ (c2' ++ (X' ++ nr)) := by simp [List.append_assoc]
            rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
            rw [getElem_idx_eq (show j - (nl ++ X' ++ c1' ++ Y').length = j - nl.length - X'.length - c1'.length - Y'.length by simp; omega)]
            rw [show p1 - nl.length + j = p4 + (j - nl.length - X'.length - c1'.length - Y'.length) by omega]; exact hc2'_occ _ (by omega)
          · by_cases a6 : j < nl.length + X'.length + c1'.length + Y'.length + c2'.length + X'.length
            · have hrw : nl ++ X' ++ c1' ++ Y' ++ c2' ++ X' ++ nr = (nl ++ X' ++ c1' ++ Y' ++ c2') ++ (X' ++ nr) := by simp [List.append_assoc]
              rw [getElem_eq_of_eq hrw, List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
              rw [getElem_idx_eq (show j - (nl ++ X' ++ c1' ++ Y' ++ c2').length = j - nl.length - X'.length - c1'.length - Y'.length - c2'.length by simp; omega)]
              rw [show p1 - nl.length + j = p5 + (j - nl.length - X'.length - c1'.length - Y'.length - c2'.length) by omega]; exact hX''occ _ (by omega)
            · rw [List.getElem_append_right (by simp; omega)]
              rw [getElem_idx_eq (show j - (nl ++ X' ++ c1' ++ Y' ++ c2' ++ X').length = j - nl.length - X'.length - c1'.length - Y'.length - c2'.length - X'.length by simp; omega)]
              rw [show p1 - nl.length + j = p6 + (j - nl.length - X'.length - c1'.length - Y'.length - c2'.length - X'.length) by omega]
              exact hnr_occ _ (by simp at hj; omega)

/-- Helper: truncate outer context `(nl, nr)` of `nl ++ mid ++ nr` to `(takeLast k nl, nr.take k)`. -/
private theorem isFactorInf_trunc {nl mid nr : List (Fin 5)} (k : ℕ)
    (h : IsFactorInf (nl ++ mid ++ nr) b5) :
    IsFactorInf (takeLast k nl ++ mid ++ nr.take k) b5 := by
  have h1 : nl ++ mid ++ nr = nl.take (nl.length - k) ++ (takeLast k nl ++ mid ++ nr.take k) ++ nr.drop k := by
    unfold takeLast
    simp only [← List.append_assoc, List.take_append_drop]
    simp only [List.append_assoc, List.take_append_drop]
  rw [h1] at h; exact isFactorInf_sub h

/-- Soundness of `killX2Desub`: 100% sound exact `-φ`-propagated 1-var `fB5`-desub killer! -/
theorem killX2Desub_sound :
    ∀ (fuel : ℕ) (l0 r0 l1 r1 : List (Fin 5)) (D : ZIv) (X2 : List (Fin 5)),
      killX2Desub fuel l0 r0 l1 r1 D = true →
      X2 ≠ [] →
      IsFactorInf (l0 ++ X2 ++ r0) b5 →
      IsFactorInf (l1 ++ X2 ++ r1) b5 →
      D.mem (lambda' X2) → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro l0 r0 l1 r1 D X2 hchk h2ne h0 h1 hD
    unfold killX2Desub at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨hsh, hstep⟩
    by_cases h6 : X2.length < 6
    · have hX2m : X2 ∈ shortsB5 := shortsB5_complete (isFactorInf_sub h0) (List.length_pos_of_ne_nil h2ne) (by omega)
      have hs := hsh X2 hX2m
      have hshX : (cyl X2).2.toReal = lambda' X2 := (b5_occ_mem_cyl (isFactorInf_sub h0).choose_spec).2
      have hlt1 : ZPhiS.ltB D.lo (cyl X2).2 = true := ZPhiS.ltB_iff_toReal_lt.mpr (by rw [hshX]; exact hD.1)
      have hlt2 : ZPhiS.ltB (cyl X2).2 D.hi = true := ZPhiS.ltB_iff_toReal_lt.mpr (by rw [hshX]; exact hD.2)
      simp only [hlt1, hlt2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        isFactorInf_b5_cylNonEmpty h0, isFactorInf_b5_cylNonEmpty h1, Bool.or_self] at hs
    · rcases b5_fB5_desub_lxr (by omega : 6 ≤ X2.length) h0 with ⟨X2', nl0, nr0, h1', _, hXeq, hnl0, hnr0, h0'⟩
      rcases b5_fB5_desub_lxr (by omega : 6 ≤ X2.length) h1 with ⟨X2'', nl1, nr1, _, _, hXeq2, hnl1, hnr1, h1'⟩
      have hXeq' : X2'' = X2' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hXeq.symm.trans hXeq2))).symm
      subst X2''
      have htp := hstep (sOf X2, pOf X2) (sOf_mem_typesB5 X2)
      dsimp only at htp
      have hne_lists : (flcov (l0 ++ sOf X2)).isEmpty = false ∧ (frcov (pOf X2 ++ r0)).isEmpty = false ∧
          (flcov (l1 ++ sOf X2)).isEmpty = false ∧ (frcov (pOf X2 ++ r1)).isEmpty = false := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases h : flcov (l0 ++ sOf X2) with | nil => rw [h] at hnl0; cases hnl0 | cons _ _ => rfl
        · cases h : frcov (pOf X2 ++ r0) with | nil => rw [h] at hnr0; cases hnr0 | cons _ _ => rfl
        · cases h : flcov (l1 ++ sOf X2) with | nil => rw [h] at hnl1; cases hnl1 | cons _ _ => rfl
        · cases h : frcov (pOf X2 ++ r1) with | nil => rw [h] at hnr1; cases hnr1 | cons _ _ => rfl
      simp only [hne_lists.1, hne_lists.2.1, hne_lists.2.2.1, hne_lists.2.2.2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at htp
      have hch := htp nl0 hnl0 nr0 hnr0 nl1 hnl1 nr1 hnr1
      -- Exact -phi propagation of D!
      have hs_sh : (cyl (sOf X2)).2.toReal = lambda' (sOf X2) := by
        have hf : IsFactorInf (sOf X2) b5 := by
          have h := isFactorInf_sub h0; rw [hXeq] at h; exact isFactorInf_left (isFactorInf_left h)
        exact (b5_occ_mem_cyl hf.choose_spec).2
      have hp_sh : (cyl (pOf X2)).2.toReal = lambda' (pOf X2) := by
        have hf : IsFactorInf (pOf X2) b5 := by
          have h := isFactorInf_sub h0; rw [hXeq] at h; exact isFactorInf_right h
        exact (b5_occ_mem_cyl hf.choose_spec).2
      have hlam_eq : lambda' X2 = lambda' (sOf X2) + (-1 / φ) * lambda' X2' + lambda' (pOf X2) := by
        conv_lhs => rw [hXeq]
        rw [lambdaPrime_append, lambdaPrime_append, lambdaPrime_applyMorph_fB5]
      have hlam'_eq : lambda' X2' = (-φ) * (lambda' X2 - (lambda' (sOf X2) + lambda' (pOf X2))) := by
        have hne : φ ≠ 0 := ne_of_gt phi_pos
        rw [hlam_eq]; field_simp [hne]; ring
      let Dsub : ZIv := ⟨ZPhiS.mulNegPhi (ZPhiS.sub D.hi (ZPhiS.add (cyl (sOf X2)).2 (cyl (pOf X2)).2)),
                         ZPhiS.mulNegPhi (ZPhiS.sub D.lo (ZPhiS.add (cyl (sOf X2)).2 (cyl (pOf X2)).2))⟩
      have hDsub : Dsub.mem (lambda' X2') := by
        unfold ZIv.mem
        rw [ZPhiS.mulNegPhi_toReal, ZPhiS.mulNegPhi_toReal, ZPhiS.toReal_sub, ZPhiS.toReal_sub,
            ZPhiS.toReal_add, hs_sh, hp_sh, hlam'_eq]
        have hph := phi_pos
        exact ⟨by nlinarith [hD.2], by nlinarith [hD.1]⟩
      rcases b5_occ_3coords h0' with ⟨a1, a2, ha2, hL0, hR0, hXa, ea2⟩
      rcases b5_occ_3coords h1' with ⟨b1, b2, hb2, hL1, hR1, hXb, eb2⟩
      let D2 := ZIv.inter Dsub (ZIv.inter (ZIv.sub (cyl nr0).1 (lcyl nl0)) (ZIv.sub (cyl nr1).1 (lcyl nl1)))
      have hD2 : D2.mem (lambda' X2') := ZIv.mem_inter hDsub
        (ZIv.mem_inter (mem_of_eq (ZIv.mem_sub hR0 hL0) (by linarith))
                       (mem_of_eq (ZIv.mem_sub hR1 hL1) (by linarith)))
      have hX2'ne : X2' ≠ [] := List.ne_nil_of_length_pos (by omega)
      let lb := ZPhiS.maxB (ZIv.minDist (lcyl nl0) (lcyl nl1)) (ZIv.minDist (cyl nr0).1 (cyl nr1).1)
      have hlb_lt : lb.toReal < |lambda' X2'| := by
        simp only [lb, ZPhiS.maxB_toReal, max_lt_iff]
        exact ⟨minDist_lt_of_occ hX2'ne hXa hXb hL0 hL1,
               minDist_lt_of_occ_end hX2'ne hXa hXb (by rwa [← ha2]) (by rwa [← hb2])⟩
      have hsp := abs_lt.mp (lambdaPrime_abs_lt_jSpan ⟨a1, hXa⟩)
      have hpn : (ZIv.inter D2 ⟨lb, ZPhiS.jSpan⟩).isEmpty = false ∨
          (ZIv.inter D2 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩).isEmpty = false := by
        rcases lt_or_gt_of_ne (lambdaPrime_ne_zero_of_ne_nil hX2'ne) with hn | hp
        · rw [abs_of_neg hn] at hlb_lt
          right; exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_inter hD2
            ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hsp.1], by simp [ZPhiS.toReal_neg]; linarith⟩)
        · rw [abs_of_pos hp] at hlb_lt
          left; exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_inter hD2 ⟨hlb_lt, hsp.2⟩)
      have hD2_ne : D2.isEmpty = false := ZIv.isEmpty_eq_false_of_mem hD2
      change (if D2.isEmpty = true then true else if (ZIv.inter D2 ⟨lb, ZPhiS.jSpan⟩).isEmpty = true ∧ (ZIv.inter D2 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩).isEmpty = true then true else killX2Desub fuel nl0 nr0 nl1 nr1 D2) = true at hch
      simp only [hD2_ne, Bool.false_eq_true, ↓reduceIte] at hch
      have hkill' : killX2Desub fuel nl0 nr0 nl1 nr1 D2 = true := by
        rcases hpn with hp | hn
        · simpa [hp] using hch
        · simpa [hn] using hch
      exact ih nl0 nr0 nl1 nr1 D2 X2' hkill' hX2'ne h0' h1' hD2

/-- Helper: 1-step `fB5`-desub of a 2-var state `(l1, r1, l2, r2, c12a, c12b)` lands in `s2List`. -/
private theorem bc0_or_s2_step {l1 r1 l2 r2 c12a c12b X1 X2 : List (Fin 5)}
    (hstep : checkBC0ToS2Slice fdecSmallTbl s2Tree [(l1, r1, l2, r2, c12a, c12b)] = true)
    (h1_6 : 6 ≤ X1.length) (h2_6 : 6 ≤ X2.length)
    (h1 : IsFactorInf (l1 ++ X1 ++ r1) b5)
    (h2 : IsFactorInf (l2 ++ X2 ++ r2) b5)
    (h12 : IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5) :
    ∃ (nl1 nr1 nl2 nr2 n12a n12b X1' X2' : List (Fin 5)),
      X1' ≠ [] ∧ X2' ≠ [] ∧ X1'.length + X2'.length < X1.length + X2.length ∧
      (nl1, nr1, nl2, nr2, n12a, n12b) ∈ s2List ∧
      IsFactorInf (nl1 ++ X1' ++ nr1) b5 ∧
      IsFactorInf (nl2 ++ X2' ++ nr2) b5 ∧
      IsFactorInf (X1' ++ n12a ++ X2' ++ n12b ++ X1') b5 := by
  rcases b5_fB5_desub_lxr h1_6 h1 with ⟨X1', nl1, nr1, h1pos, h1lt, hX1eq, hnl1, hnr1, h1'⟩
  rcases b5_fB5_desub_lxr h2_6 h2 with ⟨X2', nl2, nr2, h2pos, h2lt, hX2eq, hnl2, hnr2, h2'⟩
  rcases b5_fB5_desub_xcycx h1_6 h2_6 (show IsFactorInf ([] ++ X1 ++ c12a ++ X2 ++ c12b ++ X1 ++ []) b5 by simpa using h12) with
    ⟨X1'', X2'', _, n12a, n12b, _, _, _, _, _, hX1eq2, hX2eq2, _, _, hn12a, hn12b, h12'⟩
  have heq1 : X1'' = X1' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hX1eq.symm.trans hX1eq2))).symm
  have heq2 : X2'' = X2' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hX2eq.symm.trans hX2eq2))).symm
  subst X1'' X2''
  have h1'_tr : IsFactorInf (takeLast 6 nl1 ++ X1' ++ nr1.take 6) b5 := isFactorInf_trunc 6 h1'
  have h2'_tr : IsFactorInf (takeLast 6 nl2 ++ X2' ++ nr2.take 6) b5 := isFactorInf_trunc 6 h2'
  have h12'_sub : IsFactorInf (X1' ++ n12a ++ X2' ++ n12b ++ X1') b5 := by
    have := isFactorInf_sub (by simpa [List.append_assoc] using h12' : IsFactorInf (_ ++ (X1' ++ n12a ++ X2' ++ n12b ++ X1') ++ _) b5)
    exact this
  have hX1'ne : X1' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hX2'ne : X2' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hfeas' := feasible2Var_sound hX1'ne hX2'ne h1'_tr h2'_tr h12'_sub
  unfold checkBC0ToS2Slice at hstep
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
  have htp1 := (List.all_eq_true.mp hstep.2) (sOf X1, pOf X1) (sOf_mem_typesB5 X1)
  dsimp only at htp1
  have hne1 : ((flcov (l1 ++ sOf X1)).map (takeLast 6)).isEmpty = false ∧
      ((frcov (pOf X1 ++ r1)).map (List.take 6)).isEmpty = false := by
    constructor
    · cases h : flcov (l1 ++ sOf X1) with | nil => rw [h] at hnl1; cases hnl1 | cons _ _ => rfl
    · cases h : frcov (pOf X1 ++ r1) with | nil => rw [h] at hnr1; cases hnr1 | cons _ _ => rfl
  simp only [hne1.1, hne1.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at htp1
  have htp2 := htp1 (sOf X2, pOf X2) (sOf_mem_typesB5 X2)
  dsimp only at htp2
  rw [fdecFast_eq, fdecFast_eq] at htp2
  have hne2 : (fdec (pOf X1 ++ c12a ++ sOf X2)).isEmpty = false ∧
      (fdec (pOf X2 ++ c12b ++ sOf X1)).isEmpty = false ∧
      ((flcov (l2 ++ sOf X2)).map (takeLast 6)).isEmpty = false ∧
      ((frcov (pOf X2 ++ r2)).map (List.take 6)).isEmpty = false := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases h : fdec (pOf X1 ++ c12a ++ sOf X2) with | nil => rw [h] at hn12a; cases hn12a | cons _ _ => rfl
    · cases h : fdec (pOf X2 ++ c12b ++ sOf X1) with | nil => rw [h] at hn12b; cases hn12b | cons _ _ => rfl
    · cases h : flcov (l2 ++ sOf X2) with | nil => rw [h] at hnl2; cases hnl2 | cons _ _ => rfl
    · cases h : frcov (pOf X2 ++ r2) with | nil => rw [h] at hnr2; cases hnr2 | cons _ _ => rfl
  simp only [hne2.1, hne2.2.1, hne2.2.2.1, hne2.2.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at htp2
  have hch := htp2 (takeLast 6 nl1) (List.mem_map.mpr ⟨nl1, hnl1, rfl⟩)
    (nr1.take 6) (List.mem_map.mpr ⟨nr1, hnr1, rfl⟩)
    (takeLast 6 nl2) (List.mem_map.mpr ⟨nl2, hnl2, rfl⟩)
    (nr2.take 6) (List.mem_map.mpr ⟨nr2, hnr2, rfl⟩) n12a hn12a n12b hn12b
  simp only [hfeas', Bool.not_true, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hch
  rcases hch with ⟨⟨hn12a3, hn12b3⟩, ⟨u, hlu⟩⟩
  rcases exists_of_bstMatchesList s2_tree_match hlu with ⟨⟨a1, b1, a2, b2, d1, d2⟩, hmem2, hkey2, _⟩
  dsimp only at hkey2
  have hent2 := (List.all_eq_true.mp s2_all_ok) (a1, b1, a2, b2, d1, d2) hmem2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent2
  rcases packS2_inj hent2.1.1.1.1.1.1.1.2 hent2.1.1.1.1.1.1.2 hent2.1.1.1.1.1.2 hent2.1.1.1.1.2 hent2.1.1.1.2
      (by simp : (nr1.take 6).length ≤ 6) (by simp only [takeLast, List.length_drop]; omega) (by simp : (nr2.take 6).length ≤ 6)
      hn12a3 hn12b3 hkey2 with ⟨ha1, hb1, ha2, hb2, hd1, hd2⟩
  rw [ha1, hb1, ha2, hb2, hd1, hd2] at hmem2
  exact ⟨takeLast 6 nl1, nr1.take 6, takeLast 6 nl2, nr2.take 6, n12a, n12b, X1', X2', hX1'ne, hX2'ne, by omega, hmem2, h1'_tr, h2'_tr, h12'_sub⟩

/-- **2-var `K2 = 6` Closure Unsatisfiability (`s2_no_solution`)**: ZERO solutions in `s2List`. -/
theorem s2_no_solution :
    ∀ (N : ℕ) (l1 r1 l2 r2 c12a c12b X1 X2 : List (Fin 5)),
      X1.length + X2.length = N → X1 ≠ [] → X2 ≠ [] →
      (l1, r1, l2, r2, c12a, c12b) ∈ s2List →
      IsFactorInf (l1 ++ X1 ++ r1) b5 →
      IsFactorInf (l2 ++ X2 ++ r2) b5 →
      IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro l1 r1 l2 r2 c12a c12b X1 X2 hN h1ne h2ne hmem h1 h2 h12
    have hent := (List.all_eq_true.mp s2_all_ok) (l1, r1, l2, r2, c12a, c12b) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
    rcases hent with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hc12a3⟩, hc12b3⟩, hbx1⟩, hbx2⟩, hstep⟩
    by_cases hx1 : X1.length < 6
    · have h1m := shortsB5_complete (isFactorInf_sub h1) (List.length_pos_of_ne_nil h1ne) (by omega)
      have hb := (List.all_eq_true.mp hbx1) X1 h1m
      simp only [isFactorInf_b5_cylNonEmpty h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        x2SoundFeasS2_sound h1ne h2ne h2 h12] at hb
    · by_cases hx2 : X2.length < 6
      · have h2m := shortsB5_complete (isFactorInf_sub h2) (List.length_pos_of_ne_nil h2ne) (by omega)
        have hb := (List.all_eq_true.mp hbx2) X2 h2m
        simp only [isFactorInf_b5_cylNonEmpty h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.all_eq_true] at hb
        have hX1sol : X1 ∈ getSSols sSolsTree (c12a ++ X2 ++ c12b) :=
          getSSols_complete (by simp; have := List.length_pos_of_ne_nil h2ne; omega)
            (by simp; omega) h1ne (by simpa [List.append_assoc] using h12)
        have hemp := hb X1 hX1sol
        rw [isFactorInf_b5_cylNonEmpty h1] at hemp; cases hemp
      · rcases bc0_or_s2_step hstep (by omega) (by omega) h1 h2 h12 with
          ⟨nl1, nr1, nl2, nr2, n12a, n12b, X1', X2', h1'ne, h2'ne, hlt, hmem', h1', h2', h12'⟩
        exact ih (X1'.length + X2'.length) (by omega) nl1 nr1 nl2 nr2 n12a n12b X1' X2' rfl h1'ne h2'ne hmem' h1' h2' h12'

theorem bc0_no_solution {l1 r1 l2 r2 c12a c12b X1 X2 : List (Fin 5)}
    (hmem : (l1, r1, l2, r2, c12a, c12b) ∈ bc0List)
    (h1_6 : 6 ≤ X1.length) (h2_6 : 6 ≤ X2.length)
    (h1 : IsFactorInf (l1 ++ X1 ++ r1) b5)
    (h2 : IsFactorInf (l2 ++ X2 ++ r2) b5)
    (h12 : IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5) : False := by
  have hstep : checkBC0ToS2Slice fdecSmallTbl s2Tree [(l1, r1, l2, r2, c12a, c12b)] = true := by
    have h := (List.all_eq_true.mp bc0_to_s2_all_ok) (l1, r1, l2, r2, c12a, c12b) hmem
    unfold checkBC0ToS2Slice
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact h
  rcases bc0_or_s2_step hstep h1_6 h2_6 h1 h2 h12 with
    ⟨nl1, nr1, nl2, nr2, n12a, n12b, X1', X2', h1'ne, h2'ne, _, hmem', h1', h2', h12'⟩
  exact s2_no_solution _ nl1 nr1 nl2 nr2 n12a n12b X1' X2' rfl h1'ne h2'ne hmem' h1' h2' h12'

/-- For each state in `s3List`, the three factor constraints have no solution with nonempty
`X0`, `X1`, `X2` and with `3 ≤ X0.length` whenever `inD1 = false`. The two outer context
pairs may be chosen independently from the indexed sets. -/
theorem s3_no_solution :
    ∀ (N : ℕ) (c01a c01b c02a c02b c12a c12b : List (Fin 5)) (l0Id r0Id : ℕ) (inD1 : Bool)
      (l0a r0a l0b r0b X0 X1 X2 : List (Fin 5)),
      X0.length + X1.length + X2.length = N →
      X0 ≠ [] → X1 ≠ [] → X2 ≠ [] →
      (inD1 = false → 3 ≤ X0.length) →
      (c01a, c01b, c02a, c02b, c12a, c12b, l0Id, r0Id, inD1) ∈ s3List →
      l0a ∈ l0Sets.getD l0Id [] → r0a ∈ r0Sets.getD r0Id [] →
      l0b ∈ l0Sets.getD l0Id [] → r0b ∈ r0Sets.getD r0Id [] →
      IsFactorInf (l0a ++ X0 ++ c01a ++ X1 ++ c01b ++ X0 ++ r0a) b5 →
      IsFactorInf (l0b ++ X0 ++ c02a ++ X2 ++ c02b ++ X0 ++ r0b) b5 →
      IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c01a c01b c02a c02b c12a c12b l0Id r0Id inD1 l0a r0a l0b r0b X0 X1 X2
      hN h0ne h1ne h2ne hmin0 hmem hl0a hr0a hl0b hr0b h01 h02 h12
    have hent := (List.all_eq_true.mp s3List_all_ok) (c01a, c01b, c02a, c02b, c12a, c12b, l0Id, r0Id, inD1) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hent
    rcases hent with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc01a3, hc01b3⟩, hc02a3⟩, hc02b3⟩, hc12a3⟩, hc12b3⟩, hlId⟩, hrId⟩, _⟩, ⟨_, hbr6lu⟩⟩,
      hbx1⟩, hbx0⟩, hstep⟩
    -- Case A: X2 < 6 -> br6 Base X2 < 6!
    by_cases hx2 : X2.length < 6
    · rcases exists_of_bstMatchesList br6_tree_match hbr6lu with ⟨⟨a1, b1, a2, b2, d1, d2⟩, hbm, hbkey, _⟩
      dsimp only at hbkey
      have hbent := (List.all_eq_true.mp br6_x2_all_ok) (a1, b1, a2, b2, d1, d2) hbm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbent
      rcases packBr6_inj hbent.1.1.1.1.1.2 hbent.1.1.1.1.2 hbent.1.1.1.2 hbent.1.1.2 hbent.1.2
          hc01b3 hc02a3 hc02b3 hc12a3 hc12b3 hbkey with ⟨ha1e, hb1e, ha2e, hb2e, hd1e, hd2e⟩
      have h2m := shortsB5_complete (isFactorInf_sub (by simpa [List.append_assoc] using h12 : IsFactorInf ((X1 ++ c12a) ++ X2 ++ (c12b ++ X1)) b5))
        (List.length_pos_of_ne_nil h2ne) (by omega)
      have hb2 := (List.all_eq_true.mp hbent.2) X2 h2m
      rw [ha1e, hb1e, ha2e, hb2e, hd1e, hd2e] at hb2
      have hX0sol : X0 ∈ getSSols sSolsTree (c02a ++ X2 ++ c02b) :=
        getSSols_complete (by simp; have := List.length_pos_of_ne_nil h2ne; omega) (by simp; omega) h0ne
          (isFactorInf_sub (by simpa [List.append_assoc] using h02))
      have hX1sol : X1 ∈ getSSols sSolsTree (c12a ++ X2 ++ c12b) :=
        getSSols_complete (by simp; have := List.length_pos_of_ne_nil h2ne; omega) (by simp; omega) h1ne
          (by simpa [List.append_assoc] using h12)
      have hs0ne : (getSSols sSolsTree (c02a ++ X2 ++ c02b)).isEmpty = false := by
        cases h : getSSols sSolsTree (c02a ++ X2 ++ c02b) with | nil => rw [h] at hX0sol; cases hX0sol | cons _ _ => rfl
      have hs1ne : (getSSols sSolsTree (c12a ++ X2 ++ c12b)).isEmpty = false := by
        cases h : getSSols sSolsTree (c12a ++ X2 ++ c12b) with | nil => rw [h] at hX1sol; cases hX1sol | cons _ _ => rfl
      simp only [hs0ne, hs1ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hb2
      have hemp := hb2 X0 hX0sol X1 hX1sol
      have h01_sub : IsFactorInf (X0 ++ c01a ++ X1 ++ c01b ++ X0) b5 :=
        isFactorInf_sub (by simpa [List.append_assoc] using h01)
      rw [isFactorInf_b5_cylNonEmpty h01_sub] at hemp; cases hemp
    -- Case B: X1 < 6 -> 100% sound x2IvCheck + killX2Desub!
    · by_cases hx1 : X1.length < 6
      · have h1m := shortsB5_complete (isFactorInf_left (isFactorInf_left (isFactorInf_left (isFactorInf_left h12))))
          (List.length_pos_of_ne_nil h1ne) (by omega)
        have hX0sol : X0 ∈ getSSolsFast sSolsTree (c01a ++ X1 ++ c01b) :=
          getSSolsFast_complete (by simp; have := List.length_pos_of_ne_nil h1ne; omega) (by simp; omega) h0ne
            (isFactorInf_sub (by simpa [List.append_assoc] using h01))
        have h1m_sh : (X1, (cyl X1).2) ∈ shortsB5ShiftLit := by
          rw [beq_iff_eq.mp shortsB5ShiftLit_eq]; exact List.mem_map.mpr ⟨X1, h1m, rfl⟩
        have hb1 := (List.all_eq_true.mp hbx1) (X1, (cyl X1).2) h1m_sh
        dsimp only at hb1
        rw [l0SetsAt_eq hlId, r0SetsAt_eq hrId] at hb1
        cases hs0 : getSSolsFast sSolsTree (c01a ++ X1 ++ c01b) with
        | nil => rw [hs0] at hX0sol; cases hX0sol
        | cons shd stl =>
          rw [hs0] at hb1
          dsimp only at hb1
          have hch0 := (List.all_eq_true.mp hb1) X0 (by rwa [← hs0])
          have h1'_ctx : IsFactorInf ((l0a ++ X0 ++ c01a) ++ X1 ++ (c01b ++ X0 ++ r0a)) b5 := by
            simpa [List.append_assoc] using h01
          have hl1ne_b : cylNonEmpty (l0a ++ X0 ++ c01a) = true :=
            isFactorInf_b5_cylNonEmpty (isFactorInf_left (isFactorInf_left h1'_ctx))
          have hr1ne_b : cylNonEmpty (c01b ++ X0 ++ r0a) = true :=
            isFactorInf_b5_cylNonEmpty (isFactorInf_right h1'_ctx)
          have h01_not_all : ((l0Sets.getD l0Id []).all fun l =>
              if !cylNonEmpty (l ++ X0 ++ c01a) then true
              else (r0Sets.getD r0Id []).all fun r =>
                !cylNonEmpty (c01b ++ X0 ++ r) ||
                !cylNonEmpty (l ++ X0 ++ c01a ++ X1 ++ c01b ++ X0 ++ r)) = false := by
            cases hq : ((l0Sets.getD l0Id []).all fun l =>
                if !cylNonEmpty (l ++ X0 ++ c01a) then true
                else (r0Sets.getD r0Id []).all fun r =>
                  !cylNonEmpty (c01b ++ X0 ++ r) ||
                  !cylNonEmpty (l ++ X0 ++ c01a ++ X1 ++ c01b ++ X0 ++ r)) with
            | false => rfl
            | true =>
              have hc1 := (List.all_eq_true.mp hq) l0a hl0a
              simp only [hl1ne_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc1
              have hc2 := (List.all_eq_true.mp hc1) r0a hr0a
              rw [hr1ne_b, isFactorInf_b5_cylNonEmpty h01] at hc2; cases hc2
          rw [h01_not_all] at hch0
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hch0
          have hch := hch0 l0b hl0b r0b hr0b
          simp only [cylFast_eq] at hch
          have h0' : IsFactorInf ((l0b ++ X0 ++ c02a) ++ X2 ++ (c02b ++ X0 ++ r0b)) b5 := by simpa [List.append_assoc] using h02
          have h1' : IsFactorInf ((X1 ++ c12a) ++ X2 ++ (c12b ++ X1)) b5 := by simpa [List.append_assoc] using h12
          have hsh_x0 : (cyl X0).2.toReal = lambda' X0 := (b5_occ_mem_cyl (isFactorInf_sub (by simpa [List.append_assoc] using h01 : IsFactorInf (l0a ++ X0 ++ _) b5)).choose_spec).2
          have hsh_x1 : (cyl X1).2.toReal = lambda' X1 := (b5_occ_mem_cyl (isFactorInf_left (isFactorInf_left (isFactorInf_left (isFactorInf_left h12)))).choose_spec).2
          have hsh_02a : (cyl c02a).2.toReal = lambda' c02a := (b5_occ_mem_cyl (isFactorInf_sub (by simpa [List.append_assoc] using h02 : IsFactorInf ((l0b ++ X0) ++ c02a ++ _) b5)).choose_spec).2
          have hsh_02b : (cyl c02b).2.toReal = lambda' c02b := (b5_occ_mem_cyl (isFactorInf_sub (by simpa [List.append_assoc] using h02 : IsFactorInf ((l0b ++ X0 ++ c02a ++ X2) ++ c02b ++ _) b5)).choose_spec).2
          have hsh_12a : (cyl c12a).2.toReal = lambda' c12a := (b5_occ_mem_cyl (isFactorInf_right (isFactorInf_left (isFactorInf_left (isFactorInf_left h12)))).choose_spec).2
          have hsh_12b : (cyl c12b).2.toReal = lambda' c12b := (b5_occ_mem_cyl (isFactorInf_right (isFactorInf_left h12)).choose_spec).2
          have ho0 : |(ZPhiS.add (cyl X0).2 (ZPhiS.add (cyl c02a).2 (cyl c02b).2)).toReal + lambda' X2| <
              (ZPhiS.absB (cyl X0).2).toReal := by
            have h := (b5_uvu_opposite_signs h0ne (by simp [h2ne] : c02a ++ X2 ++ c02b ≠ [])
              (isFactorInf_sub (by simpa [List.append_assoc] using h02))).2.2.2
            simp only [lambdaPrime_append] at h
            rw [ZPhiS.absB_toReal, ZPhiS.toReal_add, ZPhiS.toReal_add, hsh_x0, hsh_02a, hsh_02b]
            convert h using 2; ring
          have ho1 : |(ZPhiS.add (cyl X1).2 (ZPhiS.add (cyl c12a).2 (cyl c12b).2)).toReal + lambda' X2| <
              (ZPhiS.absB (cyl X1).2).toReal := by
            have h := (b5_uvu_opposite_signs h1ne (by simp [h2ne] : c12a ++ X2 ++ c12b ≠ [])
              (by simpa [List.append_assoc] using h12)).2.2.2
            simp only [lambdaPrime_append] at h
            rw [ZPhiS.absB_toReal, ZPhiS.toReal_add, ZPhiS.toReal_add, hsh_x1, hsh_12a, hsh_12b]
            convert h using 2; ring
          have hD := x2IvCheck_sound h2ne h0' h1' ho0 ho1
          rcases hDeq : x2IvCheck (l0b ++ X0 ++ c02a) (c02b ++ X0 ++ r0b) (X1 ++ c12a) (c12b ++ X1)
              (ZPhiS.absB (cyl X0).2) (ZPhiS.add (cyl X0).2 (ZPhiS.add (cyl c02a).2 (cyl c02b).2))
              (ZPhiS.absB (cyl X1).2) (ZPhiS.add (cyl X1).2 (ZPhiS.add (cyl c12a).2 (cyl c12b).2)) with ⟨loD, hiD⟩
          rw [hDeq] at hD hch
          dsimp only at hch
          rw [ZIv.isEmpty_eq_false_of_mem hD] at hch
          simp only [Bool.false_eq_true, ↓reduceIte] at hch
          rw [killX2DesubFast_eq] at hch
          exact killX2Desub_sound 5 _ _ _ _ _ X2 hch h2ne h0' h1' hD
      -- Case C: X0 < 6 (with 6 ≤ X1, 6 ≤ X2) -> bc0_no_solution!
      · by_cases hx0 : X0.length < 6
        · have h0m := shortsB5_complete (isFactorInf_sub (by simpa [List.append_assoc] using h01 : IsFactorInf (l0a ++ X0 ++ _) b5))
            (List.length_pos_of_ne_nil h0ne) (by omega)
          have h0m_if : X0 ∈ (if inD1 = true then shortsB5Lit else shortsB5Len3Lit) := by
            cases inD1 with
            | true => simp [beq_iff_eq.mp shortsB5Lit_eq, h0m]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mp shortsB5Len3Lit_eq, List.mem_filter,
                decide_eq_true_eq]
              exact ⟨h0m, hmin0 rfl⟩
          have hb0 := (List.all_eq_true.mp hbx0) X0 h0m_if
          rw [l0SetsAt_eq hlId, r0SetsAt_eq hrId] at hb0
          have h1' : IsFactorInf ((l0a ++ X0 ++ c01a) ++ X1 ++ (c01b ++ X0 ++ r0a)) b5 := by simpa [List.append_assoc] using h01
          have h2' : IsFactorInf ((l0b ++ X0 ++ c02a) ++ X2 ++ (c02b ++ X0 ++ r0b)) b5 := by simpa [List.append_assoc] using h02
          have hl1_fac : IsFactorInf (l0a ++ X0 ++ c01a) b5 := isFactorInf_left (isFactorInf_left h1')
          have hr1_fac : IsFactorInf (c01b ++ X0 ++ r0a) b5 := isFactorInf_right h1'
          have hl2_fac : IsFactorInf (l0b ++ X0 ++ c02a) b5 := isFactorInf_left (isFactorInf_left h2')
          have hr2_fac : IsFactorInf (c02b ++ X0 ++ r0b) b5 := isFactorInf_right h2'
          have hl1ne : cylNonEmpty (l0a ++ X0 ++ c01a) = true := isFactorInf_b5_cylNonEmpty hl1_fac
          have hr1ne : cylNonEmpty (c01b ++ X0 ++ r0a) = true := isFactorInf_b5_cylNonEmpty hr1_fac
          have hl2ne : cylNonEmpty (l0b ++ X0 ++ c02a) = true := isFactorInf_b5_cylNonEmpty hl2_fac
          have hr2ne : cylNonEmpty (c02b ++ X0 ++ r0b) = true := isFactorInf_b5_cylNonEmpty hr2_fac
          have hpre1 : cylNonEmpty (X0 ++ c01a) = true :=
            isFactorInf_b5_cylNonEmpty (isFactorInf_right (by simpa [List.append_assoc] using hl1_fac : IsFactorInf (l0a ++ (X0 ++ c01a)) b5))
          have hpre2 : cylNonEmpty (c01b ++ X0) = true :=
            isFactorInf_b5_cylNonEmpty (isFactorInf_left hr1_fac)
          have hpre3 : cylNonEmpty (X0 ++ c02a) = true :=
            isFactorInf_b5_cylNonEmpty (isFactorInf_right (by simpa [List.append_assoc] using hl2_fac : IsFactorInf (l0b ++ (X0 ++ c02a)) b5))
          have hpre4 : cylNonEmpty (c02b ++ X0) = true :=
            isFactorInf_b5_cylNonEmpty (isFactorInf_left hr2_fac)
          simp only [hpre1, hpre2, hpre3, hpre4, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hb0
          have hb1' := (List.all_eq_true.mp hb0) l0a hl0a
          simp only [hl1ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1'
          have hb2' := (List.all_eq_true.mp hb1') r0a hr0a
          simp only [hr1ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb2'
          have hb3' := (List.all_eq_true.mp hb2') l0b hl0b
          simp only [hl2ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb3'
          have hb0' := (List.all_eq_true.mp hb3') r0b hr0b
          simp only [hr2ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb0'
          have hfeas2 := feasible2Var_sound h1ne h2ne h1' h2' h12
          simp only [hfeas2, Bool.not_true, Bool.or_false, Option.isSome_iff_exists] at hb0'
          rcases hb0' with ⟨_, hlu⟩
          rcases exists_of_bstMatchesList bc0_tree_match hlu with ⟨⟨a1, b1, a2, b2, d1, d2⟩, hbm, hbkey, _⟩
          have hbent := (List.all_eq_true.mp bc0_to_s2_all_ok) (a1, b1, a2, b2, d1, d2) hbm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbent
          have hl0a2 := l0_mem_len_le hl0a; have hr0a2 := r0_mem_len_le hr0a
          have hl0b2 := l0_mem_len_le hl0b; have hr0b2 := r0_mem_len_le hr0b
          rcases packBC0_inj hbent.1.1.1.1.1.2 hbent.1.1.1.1.2 hbent.1.1.1.2 hbent.1.1.2 hbent.1.2
              (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) hc12a3 hc12b3 hbkey with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact bc0_no_solution hbm (by omega) (by omega) h1' h2' h12
        -- Case D: 6 ≤ X0, X1, X2 -> simultaneous deterministic 3-var fB5 desub!
        · rcases b5_fB5_desub_xcycx (by omega : 6 ≤ X0.length) (by omega : 6 ≤ X1.length) h01 with
            ⟨X0', X1', nl0a, x01a, x01b, nr0a, h0'p, h0'lt, h1'p, h1'lt, hX0e1, hX1e1, hnl0a, hnr0a, hx01a, hx01b, h01'⟩
          rcases b5_fB5_desub_xcycx (by omega : 6 ≤ X0.length) (by omega : 6 ≤ X2.length) h02 with
            ⟨X0'', X2', nl0b, x02a, x02b, nr0b, _, _, h2'p, h2'lt, hX0e2, hX2e1, hnl0b, hnr0b, hx02a, hx02b, h02'⟩
          rcases b5_fB5_desub_xcycx (by omega : 6 ≤ X1.length) (by omega : 6 ≤ X2.length)
            (show IsFactorInf ([] ++ X1 ++ c12a ++ X2 ++ c12b ++ X1 ++ []) b5 by simpa using h12) with
            ⟨X1'', X2'', _, x12a, x12b, _, _, _, _, _, hX1e2, hX2e2, _, _, hx12a, hx12b, h12'⟩
          have e0 : X0'' = X0' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hX0e1.symm.trans hX0e2))).symm
          have e1 : X1'' = X1' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hX1e1.symm.trans hX1e2))).symm
          have e2 : X2'' = X2' := applyMorph_fB5_injective (List.append_cancel_left (List.append_cancel_right (hX2e1.symm.trans hX2e2))).symm
          subst X0'' X1'' X2''
          have h01'_tr : IsFactorInf (takeLast 2 nl0a ++ X0' ++ x01a ++ X1' ++ x01b ++ X0' ++ nr0a.take 2) b5 := by
            have := isFactorInf_trunc 2 (by simpa [List.append_assoc] using h01' : IsFactorInf (nl0a ++ (X0' ++ x01a ++ X1' ++ x01b ++ X0') ++ nr0a) b5)
            simpa [List.append_assoc] using this
          have h02'_tr : IsFactorInf (takeLast 2 nl0b ++ X0' ++ x02a ++ X2' ++ x02b ++ X0' ++ nr0b.take 2) b5 := by
            have := isFactorInf_trunc 2 (by simpa [List.append_assoc] using h02' : IsFactorInf (nl0b ++ (X0' ++ x02a ++ X2' ++ x02b ++ X0') ++ nr0b) b5)
            simpa [List.append_assoc] using this
          have h12'_sub : IsFactorInf (X1' ++ x12a ++ X2' ++ x12b ++ X1') b5 :=
            isFactorInf_sub (by simpa [List.append_assoc] using h12' : IsFactorInf (_ ++ (X1' ++ x12a ++ X2' ++ x12b ++ X1') ++ _) b5)
          have htp0 := sOf_mem_typesB5 X0
          have hs0_mem : sOf X0 ∈ ([[], [1], [3]] : List (List (Fin 5))) ∧ pOf X0 ∈ ([[], [0], [2]] : List (List (Fin 5))) := by
            unfold typesB5 at htp0
            rw [List.mem_flatMap] at htp0
            rcases htp0 with ⟨s, hs, hp⟩
            rw [List.mem_map] at hp
            rcases hp with ⟨p, hp, hpe⟩
            cases hpe; exact ⟨hs, hp⟩
          set nlId := l0StepIdx l0Id (sOf X0)
          set nrId := r0StepIdx r0Id (pOf X0)
          have hnl0a_m : takeLast 2 nl0a ∈ l0Sets.getD nlId [] := l0Step_mem hlId hs0_mem.1 hl0a hnl0a
          have hnl0b_m : takeLast 2 nl0b ∈ l0Sets.getD nlId [] := l0Step_mem hlId hs0_mem.1 hl0b hnl0b
          have hnr0a_m : nr0a.take 2 ∈ r0Sets.getD nrId [] := r0Step_mem hrId hs0_mem.2 hr0a hnr0a
          have hnr0b_m : nr0b.take 2 ∈ r0Sets.getD nrId [] := r0Step_mem hrId hs0_mem.2 hr0b hnr0b
          have hnlId_lt : nlId < l0Sets.length := lt_length_of_mem_getD hnl0a_m
          have hnrId_lt : nrId < r0Sets.length := lt_length_of_mem_getD hnr0a_m
          have hX0'ne : X0' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hX1'ne : X1' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hX2'ne : X2' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hfeas' := feasible8_sound hX0'ne hX1'ne hX2'ne hnl0a_m hnr0a_m hnl0b_m hnr0b_m h01'_tr h02'_tr h12'_sub
          rcases b5_occ_7coords h01'_tr with ⟨a1, _, _, _, _, a6, _, _, _, _, _, hL0a', _, _, _, _, _, _, hR0a', _⟩
          have hiL0_ne : (l0Hulls.getD nlId ZIv.empty).isEmpty = false := by
            rw [l0Hulls_getD_eq hnlId_lt]
            exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_hull (List.mem_map.mpr ⟨takeLast 2 nl0a, hnl0a_m, rfl⟩) hL0a')
          have hiR0_ne : (r0Hulls.getD nrId ZIv.empty).isEmpty = false := by
            rw [r0Hulls_getD_eq hnrId_lt]
            exact ZIv.isEmpty_eq_false_of_mem (ZIv.mem_hull (List.mem_map.mpr ⟨nr0a.take 2, hnr0a_m, rfl⟩) hR0a')
          have hmemT : ∀ (u : List (Fin 5)), (sOf u, pOf u, ZPhiS.add (cyl (sOf u)).2 (cyl (pOf u)).2) ∈ typesB5ShiftLit := fun u => by
            rw [beq_iff_eq.mp typesB5ShiftLit_eq]
            exact List.mem_map.mpr ⟨(sOf u, pOf u), sOf_mem_typesB5 u, rfl⟩
          have hst0 := (List.all_eq_true.mp hstep) _ (hmemT X0)
          dsimp only at hst0
          simp only [show l0StepIdx l0Id (sOf X0) = nlId from rfl, show r0StepIdx r0Id (pOf X0) = nrId from rfl,
            l0HullsAt_eq hnlId_lt, r0HullsAt_eq hnrId_lt,
            hiL0_ne, hiR0_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hst0
          have hst1 := (List.all_eq_true.mp hst0) _ (hmemT X1)
          dsimp only at hst1
          rw [fdecFast_eq, fdecFast_eq] at hst1
          cases hd01a : fdec (pOf X0 ++ c01a ++ sOf X1) with
          | nil => rw [hd01a] at hx01a; cases hx01a
          | cons _ _ =>
            cases hd01b : fdec (pOf X1 ++ c01b ++ sOf X0) with
            | nil => rw [hd01b] at hx01b; cases hx01b
            | cons _ _ =>
              rw [hd01a, hd01b] at hst1
              dsimp only at hst1
              have hst2 := (List.all_eq_true.mp hst1) _ (hmemT X2)
              dsimp only at hst2
              rw [fdecFast_eq, fdecFast_eq, fdecFast_eq, fdecFast_eq] at hst2
              cases hd02a : fdec (pOf X0 ++ c02a ++ sOf X2) with
              | nil => rw [hd02a] at hx02a; cases hx02a
              | cons _ _ =>
                cases hd02b : fdec (pOf X2 ++ c02b ++ sOf X0) with
                | nil => rw [hd02b] at hx02b; cases hx02b
                | cons _ _ =>
                  cases hd12a : fdec (pOf X1 ++ c12a ++ sOf X2) with
                  | nil => rw [hd12a] at hx12a; cases hx12a
                  | cons _ _ =>
                    cases hd12b : fdec (pOf X2 ++ c12b ++ sOf X1) with
                    | nil => rw [hd12b] at hx12b; cases hx12b
                    | cons _ _ =>
                      rw [hd02a, hd02b, hd12a, hd12b] at hst2
                      dsimp only at hst2
                      have hch := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
                        ((List.all_eq_true.mp ((List.all_eq_true.mp hst2) x01a (by rwa [← hd01a])))
                          x01b (by rwa [← hd01b]))) x02a (by rwa [← hd02a])))
                          x02b (by rwa [← hd02b]))) x12a (by rwa [← hd12a]))) x12b (by rwa [← hd12b])
                      rw [feasible8Fast_eq _ _ _ _ _ _ hnlId_lt hnrId_lt] at hch
                      simp only [hfeas', Bool.not_true, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
                      rcases hch with ⟨⟨⟨⟨⟨⟨hx01a3, hx01b3⟩, hx02a3⟩, hx02b3⟩, hx12a3⟩, hx12b3⟩, hlu⟩
                      rcases exists_of_bstMatchesList s3_tree_match hlu with ⟨⟨a1, b1, a2, b2, d1, d2, li, ri, fl⟩, hmem', hkey', hval'⟩
                      have hent' := (List.all_eq_true.mp s3List_all_ok) (a1, b1, a2, b2, d1, d2, li, ri, fl) hmem'
                      dsimp only at hent' hkey' hval'
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hent'
                      rcases hent' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hb1⟩, ha2⟩, hb2⟩, hd1⟩, hd2⟩, hli⟩, hri⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                      have hl32 := l0Sets_len_le; have hr32 := r0Sets_len_le
                      rcases packS3_inj hb1 ha2 hb2 hd1 hd2 (by omega) (by omega)
                          hx01b3 hx02a3 hx02b3 hx12a3 hx12b3 (by omega) (by omega) hkey' with
                        ⟨ha1e, hb1e, ha2e, hb2e, hd1e, hd2e, hlie, hrie⟩
                      rw [ha1e, hb1e, ha2e, hb2e, hd1e, hd2e, hlie, hrie, hval'] at hmem'
                      exact ih (X0'.length + X1'.length + X2'.length) (by omega)
                        x01a x01b x02a x02b x12a x12b nlId nrId true (takeLast 2 nl0a) (nr0a.take 2) (takeLast 2 nl0b) (nr0b.take 2)
                        X0' X1' X2' rfl hX0'ne hX1'ne hX2'ne (fun hc => by cases hc) hmem'
                        hnl0a_m hnr0a_m hnl0b_m hnr0b_m h01'_tr h02'_tr h12'_sub

/-- **Case 3+ (`no_tt3_3long`)**: No `TT 3` occurrence in `U` has all 3 vertices long (`≥ 16`). -/
theorem no_tt3_3long {u0 u1 u2 : List Bool}
    (hu0 : 16 ≤ u0.length) (hu1 : 16 ≤ u1.length) (hu2 : 16 ≤ u2.length)
    (h01 : IsFactorInf (u0 ++ u1 ++ u0) U)
    (h02 : IsFactorInf (u0 ++ u2 ++ u0) U)
    (h12 : IsFactorInf (u1 ++ u2 ++ u1) U) : False := by
  rcases isFactorInf_left (isFactorInf_left h01) with ⟨q0, hq0⟩
  rcases isFactorInf_sub h01 with ⟨q1, hq1⟩
  rcases isFactorInf_sub h02 with ⟨q2, hq2⟩
  rcases tau_sync_factor hu0 hq0 with ⟨p0_, p0__, X0, htp0, _, _, hp0_, _, _, hX0len, hX0occ, hu0_eq⟩
  rcases tau_sync_factor hu1 hq1 with ⟨p1_, p1__, X1, htp1, _, _, hp1_, _, _, hX1len, hX1occ, hu1_eq⟩
  rcases tau_sync_factor hu2 hq2 with ⟨p2_, p2__, X2, htp2, _, _, hp2_, _, _, hX2len, hX2occ, hu2_eq⟩
  have hX0fac : IsFactorInf X0 b5 := ⟨p0_, hX0occ⟩
  have hX1fac : IsFactorInf X1 b5 := ⟨p1_, hX1occ⟩
  have hX2fac : IsFactorInf X2 b5 := ⟨p2_, hX2occ⟩
  have hX0ne : X0 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hX1ne : X1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hX2ne : X2 ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases tau_extract_u1u2u1 hu0 hu1 hX0fac hX1fac hu0_eq hu1_eq h01 with
    ⟨_, _, _, _, _, _, l0a, c01a, c01b, r0a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hl0a_m, _, _, hc01a_m, hc01b_m, hr0a_m, _, hbig01⟩
  rcases tau_extract_u1u2u1 hu0 hu2 hX0fac hX2fac hu0_eq hu2_eq h02 with
    ⟨_, _, _, _, _, _, l0b, c02a, c02b, r0b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hl0b_m, _, _, hc02a_m, hc02b_m, hr0b_m, _, hbig02⟩
  rcases tau_extract_u1u2u1 hu1 hu2 hX1fac hX2fac hu1_eq hu2_eq h12 with
    ⟨_, _, _, _, _, _, _, c12a, c12b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, hc12a_m, hc12b_m, _, _, hbig12⟩
  have h01_tr : IsFactorInf (takeLast 2 l0a ++ X0 ++ c01a ++ X1 ++ c01b ++ X0 ++ r0a.take 2) b5 := by
    have := isFactorInf_trunc 2 (by simpa [List.append_assoc] using hbig01 : IsFactorInf (l0a ++ (X0 ++ c01a ++ X1 ++ c01b ++ X0) ++ r0a) b5)
    simpa [List.append_assoc] using this
  have h02_tr : IsFactorInf (takeLast 2 l0b ++ X0 ++ c02a ++ X2 ++ c02b ++ X0 ++ r0b.take 2) b5 := by
    have := isFactorInf_trunc 2 (by simpa [List.append_assoc] using hbig02 : IsFactorInf (l0b ++ (X0 ++ c02a ++ X2 ++ c02b ++ X0) ++ r0b) b5)
    simpa [List.append_assoc] using this
  have h12_sub : IsFactorInf (X1 ++ c12a ++ X2 ++ c12b ++ X1) b5 :=
    isFactorInf_sub (by simpa [List.append_assoc] using hbig12 : IsFactorInf (_ ++ (X1 ++ c12a ++ X2 ++ c12b ++ X1) ++ _) b5)
  have hsp0 : sTau u0 ∈ sListTau ∧ pTau u0 ∈ pListTau := by
    unfold typesTau at htp0
    rw [List.mem_flatMap] at htp0
    rcases htp0 with ⟨s, hs, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨p, hp, hpe⟩
    cases hpe; exact ⟨hs, hp⟩
  set lId := l0InitIdx (sTau u0)
  set rId := r0InitIdx (pTau u0)
  have hl0a_s : takeLast 2 l0a ∈ l0Sets.getD lId [] := l0Init_mem hsp0.1 hl0a_m
  have hl0b_s : takeLast 2 l0b ∈ l0Sets.getD lId [] := l0Init_mem hsp0.1 hl0b_m
  have hr0a_s : r0a.take 2 ∈ r0Sets.getD rId [] := r0Init_mem hsp0.2 hr0a_m
  have hr0b_s : r0b.take 2 ∈ r0Sets.getD rId [] := r0Init_mem hsp0.2 hr0b_m
  have hlId_lt : lId < l0Sets.length := lt_length_of_mem_getD hl0a_s
  have hrId_lt : rId < r0Sets.length := lt_length_of_mem_getD hr0a_s
  have hfeas := feasible8_sound hX0ne hX1ne hX2ne hl0a_s hr0a_s hl0b_s hr0b_s h01_tr h02_tr h12_sub
  have hi0 := (List.all_eq_true.mp init8_all_ok) (sTau u0, pTau u0) htp0
  dsimp only at hi0
  have hi1 := (List.all_eq_true.mp hi0) (sTau u1, pTau u1) htp1
  dsimp only at hi1
  rw [tauDecFast_eq, tauDecFast_eq] at hi1
  have hc01_ne : (tauDec (pTau u0 ++ sTau u1)).isEmpty = false ∧ (tauDec (pTau u1 ++ sTau u0)).isEmpty = false := by
    constructor
    · cases h : tauDec (pTau u0 ++ sTau u1) with | nil => rw [h] at hc01a_m; cases hc01a_m | cons _ _ => rfl
    · cases h : tauDec (pTau u1 ++ sTau u0) with | nil => rw [h] at hc01b_m; cases hc01b_m | cons _ _ => rfl
  simp only [hc01_ne.1, hc01_ne.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hi1
  have hi2 := hi1 (sTau u2, pTau u2) htp2
  dsimp only at hi2
  rw [tauDecFast_eq, tauDecFast_eq, tauDecFast_eq, tauDecFast_eq] at hi2
  have hc02_ne : (tauDec (pTau u0 ++ sTau u2)).isEmpty = false ∧ (tauDec (pTau u2 ++ sTau u0)).isEmpty = false ∧
      (tauDec (pTau u1 ++ sTau u2)).isEmpty = false ∧ (tauDec (pTau u2 ++ sTau u1)).isEmpty = false := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases h : tauDec (pTau u0 ++ sTau u2) with | nil => rw [h] at hc02a_m; cases hc02a_m | cons _ _ => rfl
    · cases h : tauDec (pTau u2 ++ sTau u0) with | nil => rw [h] at hc02b_m; cases hc02b_m | cons _ _ => rfl
    · cases h : tauDec (pTau u1 ++ sTau u2) with | nil => rw [h] at hc12a_m; cases hc12a_m | cons _ _ => rfl
    · cases h : tauDec (pTau u2 ++ sTau u1) with | nil => rw [h] at hc12b_m; cases hc12b_m | cons _ _ => rfl
  simp only [hc02_ne.1, hc02_ne.2.1, hc02_ne.2.2.1, hc02_ne.2.2.2,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hi2
  have hch := hi2 c01a hc01a_m c01b hc01b_m c02a hc02a_m c02b hc02b_m c12a hc12a_m c12b hc12b_m
  simp only [show l0InitIdx (sTau u0) = lId from rfl, show r0InitIdx (pTau u0) = rId from rfl,
    feasible8Fast_eq _ _ _ _ _ _ hlId_lt hrId_lt,
    hfeas, Bool.not_true, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hch
  rcases hch with ⟨⟨⟨⟨⟨⟨hc01a3, hc01b3⟩, hc02a3⟩, hc02b3⟩, hc12a3⟩, hc12b3⟩, ⟨inD1, hlu⟩⟩
  rcases exists_of_bstMatchesList s3_tree_match hlu with ⟨⟨a1, b1, a2, b2, d1, d2, li, ri, fl⟩, hmem', hkey', hval'⟩
  have hent' := (List.all_eq_true.mp s3List_all_ok) (a1, b1, a2, b2, d1, d2, li, ri, fl) hmem'
  dsimp only at hent' hkey' hval'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent'
  rcases hent' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hb1⟩, ha2⟩, hb2⟩, hd1⟩, hd2⟩, hli⟩, hri⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hl32 := l0Sets_len_le; have hr32 := r0Sets_len_le
  rcases packS3_inj hb1 ha2 hb2 hd1 hd2 (by omega) (by omega)
      hc01b3 hc02a3 hc02b3 hc12a3 hc12b3 (by omega) (by omega) hkey' with
    ⟨ha1e, hb1e, ha2e, hb2e, hd1e, hd2e, hlie, hrie⟩
  rw [ha1e, hb1e, ha2e, hb2e, hd1e, hd2e, hlie, hrie] at hmem'
  exact s3_no_solution _ c01a c01b c02a c02b c12a c12b lId rId fl
    (takeLast 2 l0a) (r0a.take 2) (takeLast 2 l0b) (r0b.take 2)
    X0 X1 X2 rfl hX0ne hX1ne hX2ne (fun _ => by omega) hmem'
    hl0a_s hr0a_s hl0b_s hr0b_s h01_tr h02_tr h12_sub

/-! ### Section 4: Unconditional Main Theorem `U_avoids_tt5` and `tt5_avoidable2` -/

/-- **Main Theorem (`U_avoids_tt5`)**: The infinite binary morphic word `U = τ(b5)` avoids `F_{TT5}`
unconditionally inside Lean 4's pure kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only). -/
theorem U_avoids_tt5 : AvoidsDigraphInf (TT 5) U := by
  rintro ⟨h, hne, hadj⟩
  let L : List (Fin 5) := (List.finRange 5).filter (fun v => decide (16 ≤ (h v).length))
  have hmem_L : ∀ v : Fin 5, v ∈ L ↔ 16 ≤ (h v).length := fun v => by
    simp [L, List.mem_filter, List.mem_finRange]
  have hpw : L.Pairwise (fun a b : Fin 5 => a.val < b.val) :=
    (by decide : (List.finRange 5).Pairwise (fun a b : Fin 5 => a.val < b.val)).filter _
  match hL : L with
  | [] =>
    exact no_tt5_5short hne hadj (fun v => by
      have hnot : ¬ (16 ≤ (h v).length) := by rw [← hmem_L]; simp
      omega)
  | [k] =>
    have hk : 16 ≤ (h k).length := (hmem_L k).mp (by simp)
    exact no_tt5_case1 hne hadj k hk (fun v hv => by
      have hnot : ¬ (16 ≤ (h v).length) := by rw [← hmem_L]; simp [hv]
      omega)
  | [i, j] =>
    have hij : i.val < j.val := (List.pairwise_cons.mp hpw).1 j (by simp)
    have hi : 16 ≤ (h i).length := (hmem_L i).mp (by simp)
    have hj : 16 ≤ (h j).length := (hmem_L j).mp (by simp)
    exact no_tt5_case2 hne hadj i j hij hi hj (fun v hvi hvj => by
      have hnot : ¬ (16 ≤ (h v).length) := by rw [← hmem_L]; simp [hvi, hvj]
      omega)
  | i :: j :: k :: _ =>
    rcases List.pairwise_cons.mp hpw with ⟨hi_lt, hpw_jk⟩
    have hij : i.val < j.val := hi_lt j (by simp)
    have hik : i.val < k.val := hi_lt k (by simp)
    have hjk : j.val < k.val := (List.pairwise_cons.mp hpw_jk).1 k (by simp)
    have hi : 16 ≤ (h i).length := (hmem_L i).mp (by simp)
    have hj : 16 ≤ (h j).length := (hmem_L j).mp (by simp)
    have hk : 16 ≤ (h k).length := (hmem_L k).mp (by simp)
    exact no_tt3_3long hi hj hk (hadj i j hij) (hadj i k hik) (hadj j k hjk)

/-- **Corollary (`tt5_avoidable2`)**: `TT 5` is 2-avoidable (witnessed by `U = τ(b5)`). -/
theorem tt5_avoidable2 : Avoidable2 (TT 5) := ⟨U, U_avoids_tt5⟩

end XYXAvoid
