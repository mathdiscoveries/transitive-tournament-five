/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.Descent
public import XYXAvoid.IETCheck
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace XYXAvoid

/-!
# Exact 5-Interval Coding of `b5`, `ℤ[φ]/1024` Soundness, and `fB5` Synchronization

This module proves unconditionally in Lean 4's pure kernel (`0 sorry`, `0 native_decide`):
1. Irrationality of `√5` / `φ` and exact soundness of `ZPhiS`, `ZIv`, `cyl`, `lcyl`,
   `prop2Feasible`, and `prop3Feasible` from `XYXAvoid/IETCheck.lean`.
2. **5-Interval Coding** follows from `b5_prefix_mem_fullJ`, `b5_prefix_in_letter_interval`
   and `inLetterInterval_unique`. For each natural `p`, the prefix coordinate
   `lambda' (prefixOf b5 p)` lies in `(-φ²/2, φ³/2)` and in exactly one letter interval,
   that of `b5 p`.
3. **Cylinder Necessity** (`b5_occ_mem_cyl`, `b5_occ_mem_lcyl`). If `w` occurs at `p` in `b5`,
   its starting coordinate lies in `(cyl w).1` and its ending coordinate lies in `lcyl w`.
   The lemma `isFactorInf_b5_cyl_nonempty` gives nonemptiness of the starting cylinder.
4. **Opposite-Sign Convexity Law (`b5_uvu_opposite_signs_of_not_square`)** and cylinder
   separation bound (`cyl_dist_lt_abs_lambda_of_not_square`).
5. **Exact `fB5` Block-Boundary Synchronization (`b5_block_boundary_iff`, `fB5_sync_factor`)**:
   because `{0, 2, 4} ∩ {1, 3} = ∅`, a position `q` in `b5` is a block boundary `blockStart p`
   if and only if `b5 q ∈ {0, 2, 4}`, yielding exact deterministic synchronization of every
   factor `u` of `b5` (`|u| ≥ 3`) with `sOf u ∈ {[], [1], [3]}` and `pOf u ∈ {[], [0], [2]}`.
-/

/-! ### Section 1: Golden Ratio `φ` and Irrationality of `√5` -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt5_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

theorem two_lt_sqrt5 : 2 < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

theorem sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

theorem phi_pos : 0 < φ := by unfold φ; linarith [sqrt5_pos]
theorem one_lt_phi : 1 < φ := by unfold φ; linarith [two_lt_sqrt5]
theorem phi_lt_two : φ < 2 := by unfold φ; linarith [sqrt5_lt_three]

theorem phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ; nlinarith [sqrt5_sq]

theorem phi_cube : φ ^ 3 = 2 * φ + 1 := by
  calc
    φ ^ 3 = φ ^ 2 * φ := by ring
    _ = (φ + 1) * φ := by rw [phi_sq]
    _ = φ ^ 2 + φ := by ring
    _ = 2 * φ + 1 := by rw [phi_sq]; ring

theorem neg_inv_phi : -1 / φ = 1 - φ := by
  have hne : φ ≠ 0 := ne_of_gt phi_pos
  rw [div_eq_iff hne]
  nlinarith [phi_sq]

theorem five_dvd_of_five_dvd_sq {k : ℤ} (h : 5 ∣ k ^ 2) : 5 ∣ k := by
  have hmod : k ^ 2 % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have hsq : k ^ 2 % 5 = (k % 5) * (k % 5) % 5 := by rw [sq, Int.mul_emod]
  rw [hsq] at hmod
  set r := k % 5
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by decide)
  have hr5 : r < 5 := Int.emod_lt_of_pos k (by decide)
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with hr | hr | hr | hr | hr
  · exact Int.dvd_of_emod_eq_zero hr
  all_goals rw [hr] at hmod; norm_num at hmod

theorem int_sq_eq_five_mul_sq_aux :
    ∀ K : ℕ, ∀ m n : ℤ, m.natAbs ≤ K → m ^ 2 = 5 * n ^ 2 → m = 0 ∧ n = 0 := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro m n hm hsq
    by_cases hm0 : m = 0
    · subst hm0
      have hn2 : n ^ 2 = 0 := by omega
      exact ⟨rfl, sq_eq_zero_iff.mp hn2⟩
    · have hdvd_m : 5 ∣ m := five_dvd_of_five_dvd_sq ⟨n ^ 2, hsq⟩
      rcases hdvd_m with ⟨m₁, rfl⟩
      have hn_sq : n ^ 2 = 5 * m₁ ^ 2 := by linarith
      have hdvd_n : 5 ∣ n := five_dvd_of_five_dvd_sq ⟨m₁ ^ 2, hn_sq⟩
      rcases hdvd_n with ⟨n₁, rfl⟩
      have hm1_sq : m₁ ^ 2 = 5 * n₁ ^ 2 := by linarith
      have hm1_pos : 0 < m₁.natAbs := Int.natAbs_pos.mpr (by intro h; apply hm0; simp [h])
      have h5m : (5 * m₁).natAbs = 5 * m₁.natAbs := by
        rw [Int.natAbs_mul]; rfl
      have hlt : m₁.natAbs < K := by omega
      rcases ih m₁.natAbs hlt m₁ n₁ (le_refl _) hm1_sq with ⟨rfl, rfl⟩
      exact ⟨by ring, by ring⟩

theorem int_sq_eq_five_mul_sq {m n : ℤ} (h : m ^ 2 = 5 * n ^ 2) : m = 0 ∧ n = 0 :=
  int_sq_eq_five_mul_sq_aux m.natAbs m n (le_refl _) h

theorem int_add_int_mul_phi_eq_zero {a b : ℤ} (h : (a : ℝ) + (b : ℝ) * φ = 0) :
    a = 0 ∧ b = 0 := by
  have h1 : ((2 * a + b : ℤ) : ℝ) = -((b : ℤ) : ℝ) * Real.sqrt 5 := by
    push_cast; unfold φ at h; linarith
  have hsqR : ((2 * a + b : ℤ) : ℝ) ^ 2 = 5 * ((b : ℤ) : ℝ) ^ 2 := by
    calc
      ((2 * a + b : ℤ) : ℝ) ^ 2 = (-((b : ℤ) : ℝ) * Real.sqrt 5) ^ 2 := by rw [h1]
      _ = ((b : ℤ) : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = 5 * ((b : ℤ) : ℝ) ^ 2 := by rw [sqrt5_sq]; ring
  have hsqZ : (2 * a + b) ^ 2 = 5 * b ^ 2 := by exact_mod_cast hsqR
  rcases int_sq_eq_five_mul_sq hsqZ with ⟨h2ab, hb⟩
  exact ⟨by omega, hb⟩

/-! ### Section 2: Exact Semantics of `ZPhiS` and `ZIv` in `ℝ` -/

namespace ZPhiS

noncomputable def toReal (z : ZPhiS) : ℝ :=
  ((z.a : ℝ) + (z.b : ℝ) * φ) / 1024

@[simp] theorem toReal_zero : zero.toReal = 0 := by simp [toReal, zero]

@[simp] theorem toReal_add (x y : ZPhiS) : (add x y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add]; change (((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * φ) / 1024 = _
  push_cast; ring

@[simp] theorem toReal_sub (x y : ZPhiS) : (sub x y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub]; change (((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * φ) / 1024 = _
  push_cast; ring

@[simp] theorem toReal_neg (x : ZPhiS) : (neg x).toReal = -x.toReal := by
  simp only [toReal, neg]; change (((-x.a : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * φ) / 1024 = _
  push_cast; ring

theorem isPos_iff_toReal_pos {z : ZPhiS} : z.isPos = true ↔ 0 < z.toReal := by
  have hrew : z.toReal = (((Int.add (Int.add z.a z.a) z.b : ℤ) : ℝ) + (z.b : ℝ) * Real.sqrt 5) / 2048 := by
    unfold toReal φ
    change ((z.a : ℝ) + (z.b : ℝ) * ((1 + Real.sqrt 5) / 2)) / 1024 =
      (((z.a + z.a + z.b : ℤ) : ℝ) + (z.b : ℝ) * Real.sqrt 5) / 2048
    push_cast; ring
  rw [hrew]
  unfold isPos
  have h5 : 0 < Real.sqrt 5 := sqrt5_pos
  cases hp : Int.add (Int.add z.a z.a) z.b with
  | ofNat pm =>
    cases hq : z.b with
    | ofNat qm =>
      dsimp only
      have h1 : (Bool.not (Nat.beq pm 0 && Nat.beq qm 0) = true) ↔ (pm ≠ 0 ∨ qm ≠ 0) := by
        cases pm <;> cases qm <;> simp [Nat.beq]
      have h2 : (((Int.ofNat pm : ℤ) : ℝ) + ((Int.ofNat qm : ℤ) : ℝ) * Real.sqrt 5) / 2048 =
          ((pm : ℝ) + (qm : ℝ) * Real.sqrt 5) / 2048 := by simp
      rw [h1, h2]
      constructor
      · rintro (h | h)
        · have : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
          have : (0 : ℝ) ≤ (qm : ℝ) := Nat.cast_nonneg qm
          nlinarith
        · have : (0 : ℝ) ≤ (pm : ℝ) := Nat.cast_nonneg pm
          have : (0 : ℝ) < (qm : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
          nlinarith
      · intro hpos
        by_contra hnot
        have hpm0 : pm = 0 := by tauto
        have hqm0 : qm = 0 := by tauto
        rw [hpm0, hqm0] at hpos; norm_num at hpos
    | negSucc qm1 =>
      simp only [Nat.blt_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
      set qm := qm1 + 1
      have hcast : ((Int.negSucc qm1 : ℤ) : ℝ) = -(qm : ℝ) := by
        simp [Int.negSucc_eq, qm]
      rw [hcast]
      change 5 * (qm * qm) < pm * pm ↔ 0 < ((pm : ℝ) + -(qm : ℝ) * Real.sqrt 5) / 2048
      have hpm0 : (0 : ℝ) ≤ (pm : ℝ) := Nat.cast_nonneg pm
      have hqm0 : (0 : ℝ) < (qm : ℝ) := Nat.cast_pos.mpr (by omega)
      constructor
      · intro hsq
        have hsqR : 5 * ((qm : ℝ) * (qm : ℝ)) < (pm : ℝ) * (pm : ℝ) := by exact_mod_cast hsq
        have hsq5 : ((qm : ℝ) * Real.sqrt 5) ^ 2 < (pm : ℝ) ^ 2 := by nlinarith [sqrt5_sq]
        nlinarith [mul_pos hqm0 h5]
      · intro hpos
        have hlt : (qm : ℝ) * Real.sqrt 5 < (pm : ℝ) := by linarith
        have hsqR : 5 * ((qm : ℝ) * (qm : ℝ)) < (pm : ℝ) * (pm : ℝ) := by
          have : ((qm : ℝ) * Real.sqrt 5) ^ 2 < (pm : ℝ) ^ 2 := by nlinarith [mul_pos hqm0 h5]
          nlinarith [sqrt5_sq]
        exact_mod_cast hsqR
  | negSucc pm1 =>
    set pm := pm1 + 1
    have hpcast : ((Int.negSucc pm1 : ℤ) : ℝ) = -(pm : ℝ) := by
      simp [Int.negSucc_eq, pm]
    cases hq : z.b with
    | ofNat qm =>
      cases qm with
      | zero =>
        rw [hpcast]; simp only [Bool.false_eq_true, false_iff]
        have hpm0 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr (by omega)
        have hz : ((Int.ofNat 0 : ℤ) : ℝ) = 0 := by simp
        rw [hz]; linarith
      | succ qm1 =>
        set qm := qm1 + 1
        have hqcast : ((Int.ofNat (Nat.succ qm1) : ℤ) : ℝ) = (qm : ℝ) := by simp [qm]
        change Nat.blt (pm * pm) (5 * (qm * qm)) = true ↔
          0 < (((Int.negSucc pm1 : ℤ) : ℝ) + ((Int.ofNat (Nat.succ qm1) : ℤ) : ℝ) * Real.sqrt 5) / 2048
        rw [hpcast, hqcast, Nat.blt_eq]
        change pm * pm < 5 * (qm * qm) ↔ 0 < (-(pm : ℝ) + (qm : ℝ) * Real.sqrt 5) / 2048
        have hpm0 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr (by omega)
        have hqm0 : (0 : ℝ) < (qm : ℝ) := Nat.cast_pos.mpr (by omega)
        constructor
        · intro hsq
          have hsqR : (pm : ℝ) * (pm : ℝ) < 5 * ((qm : ℝ) * (qm : ℝ)) := by exact_mod_cast hsq
          have hsq5 : (pm : ℝ) ^ 2 < ((qm : ℝ) * Real.sqrt 5) ^ 2 := by nlinarith [sqrt5_sq]
          nlinarith [mul_pos hqm0 h5]
        · intro hpos
          have hlt : (pm : ℝ) < (qm : ℝ) * Real.sqrt 5 := by linarith
          have hsqR : (pm : ℝ) * (pm : ℝ) < 5 * ((qm : ℝ) * (qm : ℝ)) := by
            have : (pm : ℝ) ^ 2 < ((qm : ℝ) * Real.sqrt 5) ^ 2 := by nlinarith [mul_pos hqm0 h5]
            nlinarith [sqrt5_sq]
          exact_mod_cast hsqR
    | negSucc qm1 =>
      set qm := qm1 + 1
      have hqcast : ((Int.negSucc qm1 : ℤ) : ℝ) = -(qm : ℝ) := by
        simp [Int.negSucc_eq, qm]
      rw [hpcast, hqcast]; simp only [Bool.false_eq_true, false_iff]
      have hpm0 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqm0 : (0 : ℝ) < (qm : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith

theorem ltB_iff_toReal_lt {x y : ZPhiS} : ltB x y = true ↔ x.toReal < y.toReal := by
  rw [ltB, isPos_iff_toReal_pos, toReal_sub, sub_pos]

theorem leB_iff_toReal_le {x y : ZPhiS} : leB x y = true ↔ x.toReal ≤ y.toReal := by
  unfold leB
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ltB_iff_toReal_lt, not_lt]

theorem maxB_toReal (x y : ZPhiS) : (maxB x y).toReal = max x.toReal y.toReal := by
  unfold maxB
  cases h : ltB x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : y.toReal ≤ x.toReal := not_lt.mp (fun hlt => by rw [ltB_iff_toReal_lt.mpr hlt] at h; cases h)
    exact (max_eq_left hle).symm
  · simp only [↓reduceIte]
    have hlt : x.toReal < y.toReal := ltB_iff_toReal_lt.mp h
    exact (max_eq_right (le_of_lt hlt)).symm

theorem minB_toReal (x y : ZPhiS) : (minB x y).toReal = min x.toReal y.toReal := by
  unfold minB
  cases h : ltB x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : y.toReal ≤ x.toReal := not_lt.mp (fun hlt => by rw [ltB_iff_toReal_lt.mpr hlt] at h; cases h)
    exact (min_eq_right hle).symm
  · simp only [↓reduceIte]
    have hlt : x.toReal < y.toReal := ltB_iff_toReal_lt.mp h
    exact (min_eq_left (le_of_lt hlt)).symm

theorem absB_toReal (x : ZPhiS) : (absB x).toReal = |x.toReal| := by
  unfold absB
  cases h : x.isPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : x.toReal ≤ 0 := not_lt.mp (fun hp => by rw [isPos_iff_toReal_pos.mpr hp] at h; cases h)
    rw [toReal_neg, abs_of_nonpos hle]
  · simp only [↓reduceIte]
    have hp : 0 < x.toReal := isPos_iff_toReal_pos.mp h
    rw [abs_of_pos hp]

theorem mulNegPhi_toReal (x : ZPhiS) : (mulNegPhi x).toReal = (-φ) * x.toReal := by
  unfold mulNegPhi toReal
  change (((-x.b : ℤ) : ℝ) + ((-(x.a + x.b) : ℤ) : ℝ) * φ) / 1024 = (-φ) * (((x.a : ℝ) + (x.b : ℝ) * φ) / 1024)
  push_cast
  linear_combination ((x.b : ℝ) / 1024) * phi_sq

private theorem two_mul_ediv_le (a : Int) : 2 * Int.ediv a 2 ≤ a := by
  change 2 * (a / 2) ≤ a
  omega

private theorem le_two_mul_ediv_add_one (a : Int) : a ≤ 2 * Int.ediv (a + 1) 2 := by
  change a ≤ 2 * ((a + 1) / 2)
  omega

theorem halfLo_le (x : ZPhiS) : (halfLo x).toReal ≤ x.toReal / 2 := by
  unfold halfLo toReal
  have ha : (2 : ℝ) * (Int.ediv x.a 2 : ℝ) ≤ (x.a : ℝ) := by exact_mod_cast two_mul_ediv_le x.a
  have hb : (2 : ℝ) * (Int.ediv x.b 2 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast two_mul_ediv_le x.b
  nlinarith [phi_pos]

theorem le_halfHi (x : ZPhiS) : x.toReal / 2 ≤ (halfHi x).toReal := by
  unfold halfHi toReal
  change (((x.a : ℝ) + (x.b : ℝ) * φ) / 1024) / 2 ≤
    (((Int.ediv (x.a + 1) 2 : ℤ) : ℝ) + ((Int.ediv (x.b + 1) 2 : ℤ) : ℝ) * φ) / 1024
  have ha : (x.a : ℝ) ≤ (2 : ℝ) * (Int.ediv (x.a + 1) 2 : ℝ) := by
    exact_mod_cast le_two_mul_ediv_add_one x.a
  have hb : (x.b : ℝ) ≤ (2 : ℝ) * (Int.ediv (x.b + 1) 2 : ℝ) := by
    exact_mod_cast le_two_mul_ediv_add_one x.b
  nlinarith [phi_pos]

theorem jLo_toReal : jLo.toReal = -φ ^ 2 / 2 := by
  unfold jLo toReal; push_cast; nlinarith [phi_sq]

theorem jHi_toReal : jHi.toReal = φ ^ 3 / 2 := by
  unfold jHi toReal; push_cast; nlinarith [phi_cube]

end ZPhiS

namespace ZIv

def mem (x : ℝ) (I : ZIv) : Prop :=
  I.lo.toReal < x ∧ x < I.hi.toReal

theorem isEmpty_eq_false_of_mem {x : ℝ} {I : ZIv} (h : I.mem x) : I.isEmpty = false := by
  unfold isEmpty
  have hlt : I.lo.toReal < I.hi.toReal := lt_trans h.1 h.2
  rw [ZPhiS.ltB_iff_toReal_lt.mpr hlt]; rfl

theorem mem_inter {x : ℝ} {I1 I2 : ZIv} (h1 : I1.mem x) (h2 : I2.mem x) :
    (ZIv.inter I1 I2).mem x := by
  unfold mem inter at *
  rw [ZPhiS.maxB_toReal, ZPhiS.minB_toReal]
  exact ⟨max_lt h1.1 h2.1, lt_min h1.2 h2.2⟩

theorem mem_add {x y : ℝ} {I1 I2 : ZIv} (h1 : I1.mem x) (h2 : I2.mem y) :
    (ZIv.add I1 I2).mem (x + y) := by
  unfold add
  rw [isEmpty_eq_false_of_mem h1, isEmpty_eq_false_of_mem h2]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, mem, ZPhiS.toReal_add]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem mem_sub {x y : ℝ} {I1 I2 : ZIv} (h1 : I1.mem x) (h2 : I2.mem y) :
    (ZIv.sub I1 I2).mem (x - y) := by
  unfold sub
  rw [isEmpty_eq_false_of_mem h1, isEmpty_eq_false_of_mem h2]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, mem, ZPhiS.toReal_sub]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem mem_addPt {x : ℝ} {I : ZIv} {pt : ZPhiS} (h : I.mem x) :
    (I.addPt pt).mem (x + pt.toReal) := by
  unfold addPt
  rw [isEmpty_eq_false_of_mem h]
  simp only [Bool.false_eq_true, ↓reduceIte, mem, ZPhiS.toReal_add]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem mem_subPt {x : ℝ} {I : ZIv} {pt : ZPhiS} (h : I.mem x) :
    (I.subPt pt).mem (x - pt.toReal) := by
  unfold subPt
  rw [isEmpty_eq_false_of_mem h]
  simp only [Bool.false_eq_true, ↓reduceIte, mem, ZPhiS.toReal_sub]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem mem_half {x : ℝ} {I : ZIv} (h : I.mem x) :
    (ZIv.half I).mem (x / 2) := by
  unfold half
  rw [isEmpty_eq_false_of_mem h]
  simp only [Bool.false_eq_true, ↓reduceIte, mem]
  exact ⟨lt_of_le_of_lt (ZPhiS.halfLo_le I.lo) (by linarith [h.1]),
         lt_of_lt_of_le (by linarith [h.2]) (ZPhiS.le_halfHi I.hi)⟩

theorem mem_hull {x : ℝ} : ∀ {ivs : List ZIv} {I : ZIv}, I ∈ ivs → I.mem x → (hull ivs).mem x
  | [], _, hmem, _ => by cases hmem
  | I0 :: rest, I, hmem, hx => by
    unfold hull
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [isEmpty_eq_false_of_mem hx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hx
      · simp only [mem, ZPhiS.minB_toReal, ZPhiS.maxB_toReal]
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hx.1, lt_of_lt_of_le hx.2 (le_max_left _ _)⟩
    · have hrec := mem_hull hrest hx
      split
      · exact hrec
      · dsimp only
        rw [isEmpty_eq_false_of_mem hrec]
        simp only [Bool.false_eq_true, ↓reduceIte, mem, ZPhiS.minB_toReal, ZPhiS.maxB_toReal]
        exact ⟨lt_of_le_of_lt (min_le_right _ _) hrec.1, lt_of_lt_of_le hrec.2 (le_max_right _ _)⟩

theorem minDist_lt_abs {x y : ℝ} {I1 I2 : ZIv} (h1 : I1.mem x) (h2 : I2.mem y) :
    (minDist I1 I2).toReal ≤ |x - y| := by
  unfold minDist
  cases h12 : ZPhiS.leB I1.hi I2.lo
  · cases h21 : ZPhiS.leB I2.hi I1.lo
    · simp [abs_nonneg]
    · simp only [Bool.false_eq_true, ↓reduceIte, ZPhiS.toReal_sub]
      have hlt : y < x := lt_of_lt_of_le h2.2 (le_trans (ZPhiS.leB_iff_toReal_le.mp h21) (le_of_lt h1.1))
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith [h1.1, h2.2]
  · simp only [↓reduceIte, ZPhiS.toReal_sub]
    have hlt : x < y := lt_of_lt_of_le h1.2 (le_trans (ZPhiS.leB_iff_toReal_le.mp h12) (le_of_lt h2.1))
    rw [abs_of_neg (sub_neg.mpr hlt)]
    linarith [h1.2, h2.1]

end ZIv

/-! ### Section 3: Fixed-Point Block Decomposition and 5-Interval Coding of `b5` -/

theorem prefixOf_zero {α : Type*} (W : ℕ → α) : prefixOf W 0 = [] := rfl

theorem prefixOf_succ {α : Type*} (W : ℕ → α) (n : ℕ) :
    prefixOf W (n + 1) = prefixOf W n ++ [W n] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < n
    · rw [prefixOf_getElem, List.getElem_append_left (by simp [hlt]), prefixOf_getElem]
    · have hi : i = n := by simp at hi1; omega
      subst hi
      rw [prefixOf_getElem, List.getElem_append_right (by simp)]
      simp

theorem prefixOf_add {α : Type*} (W : ℕ → α) (m n : ℕ) :
    prefixOf W (m + n) = prefixOf W m ++ List.ofFn (fun i : Fin n => W (m + i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < m
    · rw [prefixOf_getElem, List.getElem_append_left (by simp [hlt]), prefixOf_getElem]
    · rw [prefixOf_getElem, List.getElem_append_right (by simp; omega)]
      simp only [prefixOf_length, List.getElem_ofFn]
      congr 1; omega

theorem iterMorph_add {α : Type*} (f : α → List α) (m n : ℕ) (w : List α) :
    iterMorph f (m + n) w = iterMorph f m (iterMorph f n w) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterMorph_succ, iterMorph_succ, ih]

theorem fixedPoint_applyMorph_prefix_isPrefix {α : Type*}
    (f : α → List α) (a₀ : α) (hne : ∀ a, f a ≠ [])
    (hprol : ∃ t, f a₀ = a₀ :: t ∧ t ≠ []) (k p : ℕ) :
    applyMorph (fun a => iterMorph f k [a]) (prefixOf (fixedPoint f a₀ hne hprol) p) =
      prefixOf (fixedPoint f a₀ hne hprol)
        (applyMorph (fun a => iterMorph f k [a]) (prefixOf (fixedPoint f a₀ hne hprol) p)).length := by
  let W := fixedPoint f a₀ hne hprol
  let gk : α → List α := fun a => iterMorph f k [a]
  have hgk_eq : ∀ u : List α, applyMorph gk u = iterMorph f k u := by
    intro u
    induction u with
    | nil =>
      have : ∀ m, iterMorph f m ([] : List α) = [] := fun m => by
        induction m with | zero => rfl | succ m ihm => simp [iterMorph_succ, ihm]
      exact (this k).symm
    | cons a t ih =>
      calc
        applyMorph gk (a :: t) = iterMorph f k [a] ++ applyMorph gk t := rfl
        _ = iterMorph f k [a] ++ iterMorph f k t := by rw [ih]
        _ = iterMorph f k ([a] ++ t) := (iterMorph_append f k [a] t).symm
        _ = iterMorph f k (a :: t) := rfl
  have hlen : p ≤ (iterMorph f p [a₀]).length := Nat.le_of_lt (lt_iterMorph_length f a₀ hne hprol p)
  have hpref : prefixOf W p <+: iterMorph f p [a₀] := by
    rw [← fixedPoint_prefix_eq f a₀ hne hprol p]
    exact prefixOf_prefix_of_le W hlen
  rcases hpref with ⟨rest, hrest⟩
  have himg : applyMorph gk (prefixOf W p) <+: prefixOf W (iterMorph f (k + p) [a₀]).length := by
    rw [fixedPoint_prefix_eq f a₀ hne hprol (k + p), iterMorph_add, ← hrest,
      iterMorph_append, ← hgk_eq]
    exact ⟨iterMorph f k rest, rfl⟩
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [prefixOf_getElem]
    have hi_big : i < (prefixOf W (iterMorph f (k + p) [a₀]).length).length := by
      rcases himg with ⟨t, ht⟩
      have hlen_eq := congrArg List.length ht
      dsimp only [W, gk] at hi1 hlen_eq ⊢
      simp only [List.length_append, prefixOf_length] at hi1 hlen_eq ⊢
      omega
    have hg := getElem_eq_of_prefix himg hi1 hi_big
    simpa [prefixOf_getElem] using hg

theorem fB5_length_bounds (a : Fin 5) : 1 ≤ (fB5 a).length ∧ (fB5 a).length ≤ 2 := by
  fin_cases a <;> decide

@[simp] theorem b5_zero : b5 0 = 0 := rfl

/-- Block-boundary position `s_p = |fB5(b5[0..p))|` in `b5 = fB5(b5)`. -/
def blockStart (p : ℕ) : ℕ :=
  (applyMorph fB5 (prefixOf b5 p)).length

@[simp] theorem blockStart_zero : blockStart 0 = 0 := rfl

theorem blockStart_succ (p : ℕ) :
    blockStart (p + 1) = blockStart p + (fB5 (b5 p)).length := by
  simp [blockStart, prefixOf_succ, applyMorph_append]

theorem blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ fun p => ?_
  rw [blockStart_succ]
  have h1 := (fB5_length_bounds (b5 p)).1
  omega

theorem blockStart_ge_succ_of_pos {p : ℕ} (hp : 1 ≤ p) : p + 1 ≤ blockStart p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hp0 : p = 0
    · subst hp0; simp [blockStart_succ, b5_zero, fB5]
    · have h1 := ih (by omega)
      have h2 := (fB5_length_bounds (b5 p)).1
      rw [blockStart_succ]; omega

theorem b5_prefix_blockStart (p : ℕ) :
    prefixOf b5 (blockStart p) = applyMorph fB5 (prefixOf b5 p) := by
  have h := fixedPoint_applyMorph_prefix_isPrefix fB5 0 fB5_nonempty fB5_prolongable 1 p
  have heq : (fun a => iterMorph fB5 1 [a]) = fB5 := by funext a; simp [iterMorph]
  rw [heq] at h
  exact h.symm

/-- Locate the block and offset of a position in `b5 = fB5(b5)` for the synchronization proof. -/
theorem exists_block_decomp (q : ℕ) :
    ∃ p o : ℕ, ∃ ho : o < (fB5 (b5 p)).length,
      q = blockStart p + o ∧
      b5 q = (fB5 (b5 p))[o]'ho ∧
      prefixOf b5 q = applyMorph fB5 (prefixOf b5 p) ++ (fB5 (b5 p)).take o ∧
      (1 ≤ q → p < q) := by
  have hex : ∃ p : ℕ, blockStart p ≤ q ∧ q < blockStart (p + 1) := by
    induction q with
    | zero => refine ⟨0, by simp, ?_⟩; simp [blockStart_succ, b5_zero, fB5]
    | succ q ih =>
      rcases ih with ⟨p, hle, hlt⟩
      by_cases hnext : q + 1 < blockStart (p + 1)
      · exact ⟨p, by omega, hnext⟩
      · have heq : q + 1 = blockStart (p + 1) := by omega
        refine ⟨p + 1, by omega, ?_⟩
        rw [heq, blockStart_succ (p + 1)]
        have hpos := (fB5_length_bounds (b5 (p + 1))).1
        omega
  rcases hex with ⟨p, hle, hlt⟩
  let o := q - blockStart p
  have ho : o < (fB5 (b5 p)).length := by have := blockStart_succ p; omega
  have hq_eq : q = blockStart p + o := by omega
  have hbig : prefixOf b5 (blockStart (p + 1)) =
      applyMorph fB5 (prefixOf b5 p) ++ fB5 (b5 p) := by
    rw [b5_prefix_blockStart (p + 1), prefixOf_succ, applyMorph_append, applyMorph_singleton]
  have hb5_q : b5 q = (fB5 (b5 p))[o]'ho := by
    have hget : (prefixOf b5 (blockStart (p + 1)))[q]'(by simp [hlt]) = b5 q :=
      prefixOf_getElem b5 (blockStart (p + 1)) q (by simp [hlt])
    rw [← hget]; simp only [hbig]
    rw [List.getElem_append_right (by change blockStart p ≤ q; omega)]
    congr 1
  have hpref_q : prefixOf b5 q = applyMorph fB5 (prefixOf b5 p) ++ (fB5 (b5 p)).take o := by
    have h1 : prefixOf b5 q = (prefixOf b5 (blockStart (p + 1))).take q := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2; simp
    rw [h1, hbig, hq_eq]
    change List.take ((applyMorph fB5 (prefixOf b5 p)).length + o)
      (applyMorph fB5 (prefixOf b5 p) ++ fB5 (b5 p)) = _
    rw [List.take_append]; simp
  have hp_lt_q : 1 ≤ q → p < q := by
    intro hq1
    by_cases hp0 : p = 0
    · subst hp0; omega
    · have hge := blockStart_ge_succ_of_pos (by omega : 1 ≤ p); omega
  exact ⟨p, o, ho, hq_eq, hb5_q, hpref_q, hp_lt_q⟩

/-- Real conjugate letter lengths `l' : Fin 5 → ℝ`. -/
noncomputable def l' : Fin 5 → ℝ
  | 0 => 1
  | 1 => -φ
  | 2 => 1 + φ
  | 3 => -φ
  | 4 => -φ

theorem lS_toReal (a : Fin 5) : (ZPhiS.lS a).toReal = l' a := by
  fin_cases a <;> simp [ZPhiS.lS, ZPhiS.toReal, l'] <;> ring

/-- Scaled integer conjugate length `lambdaS w : ZPhiS`. -/
def lambdaS (w : List (Fin 5)) : ZPhiS :=
  w.foldl (fun acc a => ZPhiS.add acc (ZPhiS.lS a)) ZPhiS.zero

/-- Real conjugate length sum `lambda' w : ℝ := (w.map l').sum`. -/
noncomputable def lambda' (w : List (Fin 5)) : ℝ :=
  (w.map l').sum

@[simp] theorem lambdaPrime_nil : lambda' [] = 0 := rfl

@[simp] theorem lambdaPrime_cons (a : Fin 5) (w : List (Fin 5)) :
    lambda' (a :: w) = l' a + lambda' w := by simp [lambda']

theorem lambdaPrime_append (u v : List (Fin 5)) :
    lambda' (u ++ v) = lambda' u + lambda' v := by
  simp [lambda', List.map_append, List.sum_append]

theorem lambdaS_foldl_toReal (acc : ZPhiS) (w : List (Fin 5)) :
    (w.foldl (fun s a => ZPhiS.add s (ZPhiS.lS a)) acc).toReal = acc.toReal + lambda' w := by
  induction w generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, ZPhiS.toReal_add, lS_toReal, lambdaPrime_cons]
    ring

theorem lambdaS_toReal (w : List (Fin 5)) : (lambdaS w).toReal = lambda' w := by
  unfold lambdaS
  rw [lambdaS_foldl_toReal, ZPhiS.toReal_zero, zero_add]

theorem lambdaS_coords (w : List (Fin 5)) :
    (lambdaS w).a = 1024 * ((w.count 0 + w.count 2 : ℕ) : ℤ) ∧
    (lambdaS w).b = 1024 * (((w.count 2 : ℕ) : ℤ) - (w.count 1 : ℕ) - (w.count 3 : ℕ) - (w.count 4 : ℕ)) := by
  have haux : ∀ acc : ZPhiS,
      (w.foldl (fun s a => ZPhiS.add s (ZPhiS.lS a)) acc).a =
        acc.a + 1024 * ((w.count 0 + w.count 2 : ℕ) : ℤ) ∧
      (w.foldl (fun s a => ZPhiS.add s (ZPhiS.lS a)) acc).b =
        acc.b + 1024 * (((w.count 2 : ℕ) : ℤ) - (w.count 1 : ℕ) - (w.count 3 : ℕ) - (w.count 4 : ℕ)) := by
    induction w with
    | nil => intro acc; simp
    | cons c t ih =>
      intro acc
      rcases ih (ZPhiS.add acc (ZPhiS.lS c)) with ⟨ha, hb⟩
      simp only [List.foldl_cons, ha, hb]
      rcases c with ⟨val, hval⟩
      interval_cases val <;>
        · simp only [ZPhiS.add, ZPhiS.lS, List.count_cons, beq_iff_eq, Fin.ext_iff,
            show ∀ x y : ℤ, Int.add x y = x + y from fun _ _ => rfl]
          constructor <;> (try norm_num) <;> (try ring)
  simpa [lambdaS, ZPhiS.zero] using haux ZPhiS.zero

/-- Every non-empty word over `Fin 5` has strictly non-zero conjugate step `lambda' w ≠ 0`. -/
theorem lambdaPrime_ne_zero_of_ne_nil {w : List (Fin 5)} (hw : w ≠ []) : lambda' w ≠ 0 := by
  rw [← lambdaS_toReal]
  intro h0
  unfold ZPhiS.toReal at h0
  have hnum : ((lambdaS w).a : ℝ) + ((lambdaS w).b : ℝ) * φ = 0 := by linarith
  rcases int_add_int_mul_phi_eq_zero hnum with ⟨ha0, hb0⟩
  rcases lambdaS_coords w with ⟨ha, hb⟩
  rw [ha0] at ha; rw [hb0] at hb
  have hc02 : w.count 0 + w.count 2 = 0 := by omega
  have hc134 : w.count 1 + w.count 3 + w.count 4 = 0 := by omega
  cases w with
  | nil => exact hw rfl
  | cons c t =>
    have hpos : 0 < (c :: t).count c := List.count_pos_iff.mpr List.mem_cons_self
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by fin_cases c <;> simp
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl <;> omega

theorem lambdaPrime_fB5_letter (a : Fin 5) :
    lambda' (fB5 a) = (-1 / φ) * l' a := by
  rw [neg_inv_phi]
  fin_cases a <;> simp [fB5, lambda', l'] <;> nlinarith [phi_sq]

theorem lambdaPrime_applyMorph_fB5 (w : List (Fin 5)) :
    lambda' (applyMorph fB5 w) = (-1 / φ) * lambda' w := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [applyMorph_cons, lambdaPrime_append, lambdaPrime_cons, lambdaPrime_fB5_letter, ih]
    ring

noncomputable def intervalLo (a : Fin 5) : ℝ :=
  match a with
  | 2 => -φ ^ 2 / 2
  | 0 => -1 / 2
  | 4 => (φ - 1) / 2
  | 1 => φ / 2
  | 3 => φ

noncomputable def intervalHi (a : Fin 5) : ℝ :=
  match a with
  | 2 => -1 / 2
  | 0 => (φ - 1) / 2
  | 4 => φ / 2
  | 1 => φ
  | 3 => φ ^ 3 / 2

theorem pLo_toReal (a : Fin 5) : (ZPhiS.pLo a).toReal = intervalLo a := by
  fin_cases a <;> simp [ZPhiS.pLo, ZPhiS.jLo, ZPhiS.toReal, intervalLo] <;> nlinarith [phi_sq]

theorem pHi_toReal (a : Fin 5) : (ZPhiS.pHi a).toReal = intervalHi a := by
  fin_cases a <;> simp [ZPhiS.pHi, ZPhiS.jHi, ZPhiS.toReal, intervalHi] <;> nlinarith [phi_cube]

def InLetterInterval (a : Fin 5) (x : ℝ) : Prop :=
  intervalLo a < x ∧ x < intervalHi a

theorem cut_chain :
    -φ ^ 2 / 2 < -1 / 2 ∧
    (-1 / 2 : ℝ) < (φ - 1) / 2 ∧
    (φ - 1) / 2 < φ / 2 ∧
    φ / 2 < φ ∧
    φ < φ ^ 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [one_lt_phi, phi_lt_two, phi_sq, phi_cube]

theorem inLetterInterval_unique {a b : Fin 5} {x : ℝ}
    (ha : InLetterInterval a x) (hb : InLetterInterval b x) : a = b := by
  rcases cut_chain with ⟨c1, c2, c3, c4, c5⟩
  rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
  interval_cases va <;> interval_cases vb <;>
    first
    | rfl
    | (exfalso; simp only [InLetterInterval, intervalLo, intervalHi] at ha hb; linarith)

theorem coding_step_inclusion (a : Fin 5) (o : ℕ) (ho : o < (fB5 a).length)
    {x : ℝ} (hx : InLetterInterval a x) :
    InLetterInterval ((fB5 a)[o]) ((-1 / φ) * x + lambda' ((fB5 a).take o)) := by
  rw [neg_inv_phi]
  have h1 : 1 < φ := one_lt_phi
  have h2 : φ < 2 := phi_lt_two
  have hsq : φ ^ 2 = φ + 1 := phi_sq
  have hcu : φ ^ 3 = 2 * φ + 1 := phi_cube
  rcases a with ⟨va, hva⟩
  interval_cases va
  · have ho2 : o = 0 ∨ o = 1 := by change o < ([0, 1] : List (Fin 5)).length at ho; simp at ho; omega
    rcases ho2 with rfl | rfl
    · simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
        List.sum_nil, add_zero, List.getElem_cons_zero] at hx ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
        List.sum_cons, List.sum_nil, l', List.getElem_cons_succ, List.getElem_cons_zero] at hx ⊢
      exact ⟨by nlinarith, by nlinarith⟩
  · have ho2 : o = 0 ∨ o = 1 := by change o < ([2, 3] : List (Fin 5)).length at ho; simp at ho; omega
    rcases ho2 with rfl | rfl
    · simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
        List.sum_nil, add_zero, List.getElem_cons_zero] at hx ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
        List.sum_cons, List.sum_nil, l', List.getElem_cons_succ, List.getElem_cons_zero] at hx ⊢
      exact ⟨by nlinarith, by nlinarith⟩
  · have ho1 : o = 0 := by change o < ([4] : List (Fin 5)).length at ho; simp at ho; omega
    subst ho1
    simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
      List.sum_nil, add_zero, List.getElem_cons_zero] at hx ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · have ho2 : o = 0 ∨ o = 1 := by change o < ([2, 1] : List (Fin 5)).length at ho; simp at ho; omega
    rcases ho2 with rfl | rfl
    · simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
        List.sum_nil, add_zero, List.getElem_cons_zero] at hx ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
        List.sum_cons, List.sum_nil, l', List.getElem_cons_succ, List.getElem_cons_zero] at hx ⊢
      exact ⟨by nlinarith, by nlinarith⟩
  · have ho1 : o = 0 := by change o < ([0] : List (Fin 5)).length at ho; simp at ho; omega
    subst ho1
    simp only [InLetterInterval, intervalLo, intervalHi, fB5, List.take, lambda', List.map,
      List.sum_nil, add_zero, List.getElem_cons_zero] at hx ⊢
    exact ⟨by nlinarith, by nlinarith⟩

/-- Core strong-induction theorem: for every `p : ℕ`, `lambda' (prefixOf b5 p)` lies in
the open interval `InLetterInterval (b5 p)`. -/
theorem b5_prefix_in_letter_interval (p : ℕ) :
    InLetterInterval (b5 p) (lambda' (prefixOf b5 p)) := by
  induction p using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq0 : q = 0
    · subst hq0
      simp only [b5_zero, prefixOf_zero, lambdaPrime_nil, InLetterInterval, intervalLo, intervalHi]
      exact ⟨by norm_num, by linarith [one_lt_phi]⟩
    · rcases exists_block_decomp q with ⟨p, o, ho, _, hb5_q, hpref_q, hp_lt_q⟩
      have ihp := ih p (hp_lt_q (by omega))
      rw [hb5_q, hpref_q, lambdaPrime_append, lambdaPrime_applyMorph_fB5]
      exact coding_step_inclusion (b5 p) o ho ihp

/-- Every `lambda' (prefixOf b5 p)` lies strictly inside `J = (-φ²/2, φ³/2)`. -/
theorem b5_prefix_mem_fullJ (p : ℕ) :
    ZIv.fullJ.mem (lambda' (prefixOf b5 p)) := by
  have hin := b5_prefix_in_letter_interval p
  rcases cut_chain with ⟨c1, c2, c3, c4, c5⟩
  unfold ZIv.mem ZIv.fullJ
  rw [ZPhiS.jLo_toReal, ZPhiS.jHi_toReal]
  rcases hp : b5 p with ⟨v, hv⟩
  rw [hp] at hin
  interval_cases v <;>
    (simp only [InLetterInterval, intervalLo, intervalHi] at hin; exact ⟨by linarith, by linarith⟩)

/-! ### Section 4: Cylinder Necessity (`b5_occ_mem_cyl`) & Convexity Sign Law -/

theorem prefixOf_b5_add_take {u : List (Fin 5)} {p k : ℕ} (hk : k ≤ u.length)
    (hmatch : ∀ j (hj : j < u.length), b5 (p + j) = u[j]) :
    prefixOf b5 (p + k) = prefixOf b5 p ++ u.take k := by
  rw [prefixOf_add]
  congr 1
  apply List.ext_getElem
  · simp [hk]
  · intro j hj1 hj2
    simp only [List.getElem_ofFn, List.getElem_take]
    exact hmatch j (by simp at hj1; omega)

theorem lambdaPrime_prefixOf_occ {u : List (Fin 5)} {p : ℕ}
    (hmatch : ∀ j (hj : j < u.length), b5 (p + j) = u[j]) :
    lambda' (prefixOf b5 (p + u.length)) = lambda' (prefixOf b5 p) + lambda' u := by
  have h := prefixOf_b5_add_take (le_refl u.length) hmatch
  rw [List.take_of_length_le (le_refl _)] at h
  rw [h, lambdaPrime_append]

private theorem cylAux_sound (w : List (Fin 5)) :
    ∀ (lo hi sh : ZPhiS) (x : ℝ) (p : ℕ),
      lo.toReal < x ∧ x < hi.toReal →
      lambda' (prefixOf b5 p) = x + sh.toReal →
      (∀ j (hj : j < w.length), b5 (p + j) = w[j]) →
      (cylAux lo hi sh w).1.mem x ∧ (cylAux lo hi sh w).2.toReal = sh.toReal + lambda' w := by
  induction w with
  | nil =>
    intro lo hi sh x p hlo _ _
    simp [cylAux, ZIv.mem, hlo]
  | cons a rest ih =>
    intro lo hi sh x p hlo hxp hmatch
    have ha : b5 p = a := by have h0 := hmatch 0 (by simp); simpa using h0
    have hin : InLetterInterval a (x + sh.toReal) := by
      rw [← hxp, ← ha]; exact b5_prefix_in_letter_interval p
    unfold InLetterInterval at hin
    rw [← pLo_toReal, ← pHi_toReal] at hin
    have hlo' : (ZPhiS.maxB lo (ZPhiS.sub (ZPhiS.pLo a) sh)).toReal < x ∧
        x < (ZPhiS.minB hi (ZPhiS.sub (ZPhiS.pHi a) sh)).toReal := by
      rw [ZPhiS.maxB_toReal, ZPhiS.minB_toReal, ZPhiS.toReal_sub, ZPhiS.toReal_sub]
      exact ⟨max_lt hlo.1 (by linarith [hin.1]), lt_min hlo.2 (by linarith [hin.2])⟩
    have hxp' : lambda' (prefixOf b5 (p + 1)) = x + (ZPhiS.add sh (ZPhiS.lS a)).toReal := by
      rw [prefixOf_succ, lambdaPrime_append, hxp, ha, ZPhiS.toReal_add, lS_toReal]
      simp [lambda']; ring
    have hmatch' : ∀ j (hj : j < rest.length), b5 (p + 1 + j) = rest[j] := by
      intro j hj
      have h := hmatch (j + 1) (by simp; omega)
      have hidx : p + (j + 1) = p + 1 + j := by omega
      rw [hidx] at h; simpa using h
    rcases ih _ _ _ x (p + 1) hlo' hxp' hmatch' with ⟨hm, hsh⟩
    refine ⟨hm, ?_⟩
    unfold cylAux
    rw [hsh, ZPhiS.toReal_add, lS_toReal, lambdaPrime_cons]
    ring

/-- Every occurrence of `w` at position `p` in `b5` has its starting coordinate inside `(cyl w).1`
and its shift equal to `(cyl w).2.toReal`. -/
theorem b5_occ_mem_cyl {w : List (Fin 5)} {p : ℕ}
    (hmatch : ∀ j (hj : j < w.length), b5 (p + j) = w[j]) :
    (cyl w).1.mem (lambda' (prefixOf b5 p)) ∧ (cyl w).2.toReal = lambda' w := by
  have hJ := b5_prefix_mem_fullJ p
  have h := cylAux_sound w ZPhiS.jLo ZPhiS.jHi ZPhiS.zero (lambda' (prefixOf b5 p)) p hJ
    (by simp) hmatch
  simpa [cyl] using h

/-- Ending coordinate of an occurrence of `w` at `p` lies in `lcyl w`. -/
theorem b5_occ_mem_lcyl {w : List (Fin 5)} {p : ℕ}
    (hmatch : ∀ j (hj : j < w.length), b5 (p + j) = w[j]) :
    (lcyl w).mem (lambda' (prefixOf b5 (p + w.length))) := by
  rcases b5_occ_mem_cyl hmatch with ⟨hmem, hsh⟩
  rw [lambdaPrime_prefixOf_occ hmatch, ← hsh]
  exact ZIv.mem_addPt hmem

/-- Necessity of non-empty exact cylinder for every factor of `b5`. -/
theorem isFactorInf_b5_cyl_nonempty {w : List (Fin 5)} (h : IsFactorInf w b5) :
    (cyl w).1.isEmpty = false := by
  rcases h with ⟨p, hp⟩
  exact ZIv.isEmpty_eq_false_of_mem (b5_occ_mem_cyl hp).1

theorem cylAux_append (u v : List (Fin 5)) :
    ∀ lo hi sh, cylAux lo hi sh (u ++ v) =
      let r := cylAux lo hi sh u
      cylAux r.1.lo r.1.hi r.2 v := by
  induction u with
  | nil => intro lo hi sh; rfl
  | cons a rest ih => intro lo hi sh; exact ih _ _ _

private theorem cylAux_mono (w : List (Fin 5)) :
    ∀ lo hi sh, lo.toReal ≤ (cylAux lo hi sh w).1.lo.toReal ∧
      (cylAux lo hi sh w).1.hi.toReal ≤ hi.toReal := by
  induction w with
  | nil => intro lo hi sh; exact ⟨le_refl _, le_refl _⟩
  | cons a rest ih =>
    intro lo hi sh
    rcases ih (ZPhiS.maxB lo (ZPhiS.sub (ZPhiS.pLo a) sh))
              (ZPhiS.minB hi (ZPhiS.sub (ZPhiS.pHi a) sh))
              (ZPhiS.add sh (ZPhiS.lS a)) with ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
    · rw [ZPhiS.maxB_toReal]; exact le_max_left _ _
    · rw [ZPhiS.minB_toReal]; exact min_le_left _ _

private theorem cylNonEmptyAux_of_cylAux (w : List (Fin 5)) :
    ∀ lo hi sh, (cylAux lo hi sh w).1.isEmpty = false → cylNonEmptyAux lo hi sh w = true := by
  induction w with
  | nil =>
    intro lo hi sh h
    unfold cylAux ZIv.isEmpty at h
    simpa [cylNonEmptyAux] using h
  | cons a rest ih =>
    intro lo hi sh h
    unfold cylAux at h
    set lo' := ZPhiS.maxB lo (ZPhiS.sub (ZPhiS.pLo a) sh)
    set hi' := ZPhiS.minB hi (ZPhiS.sub (ZPhiS.pHi a) sh)
    have hlt_res : (cylAux lo' hi' (ZPhiS.add sh (ZPhiS.lS a)) rest).1.lo.toReal <
        (cylAux lo' hi' (ZPhiS.add sh (ZPhiS.lS a)) rest).1.hi.toReal := by
      unfold ZIv.isEmpty at h
      simp only [Bool.not_eq_false'] at h
      exact ZPhiS.ltB_iff_toReal_lt.mp h
    rcases cylAux_mono rest lo' hi' (ZPhiS.add sh (ZPhiS.lS a)) with ⟨hm1, hm2⟩
    have hlt' : ZPhiS.ltB lo' hi' = true := ZPhiS.ltB_iff_toReal_lt.mpr (by linarith)
    unfold cylNonEmptyAux
    simp only [show ZPhiS.maxB lo (ZPhiS.sub (ZPhiS.pLo a) sh) = lo' from rfl,
      show ZPhiS.minB hi (ZPhiS.sub (ZPhiS.pHi a) sh) = hi' from rfl, hlt', ↓reduceIte]
    exact ih lo' hi' (ZPhiS.add sh (ZPhiS.lS a)) h

private theorem adj5B_of_cyl_nonempty (a b : Fin 5) :
    (cyl [a, b]).1.isEmpty = false → adj5B a b = true := by
  fin_cases a <;> fin_cases b <;> decide

private theorem adj5Word_of_isFactorInf (w : List (Fin 5)) :
    IsFactorInf w b5 → adj5Word w = true := by
  induction w with
  | nil => intro _; rfl
  | cons a rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons b tail =>
      intro h
      have h2 : IsFactorInf [a, b] b5 := by
        rcases h with ⟨p, hp⟩
        refine ⟨p, fun j hj => ?_⟩
        have h' := hp j (by simp at hj ⊢; omega)
        have hcases : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases hcases with rfl | rfl <;> simpa using h'
      have hrest : IsFactorInf (b :: tail) b5 := by
        rcases h with ⟨p, hp⟩
        refine ⟨p + 1, fun j hj => ?_⟩
        have h' := hp (j + 1) (by simp at hj ⊢; omega)
        have hidx : p + (j + 1) = p + 1 + j := by omega
        rw [hidx] at h'; simpa using h'
      simp [adj5Word, adj5B_of_cyl_nonempty a b (isFactorInf_b5_cyl_nonempty h2), ih hrest]

/-- Necessity of fast short-circuiting `cylNonEmpty w = true` for every factor of `b5`. -/
theorem isFactorInf_b5_cylNonEmpty {w : List (Fin 5)} (h : IsFactorInf w b5) :
    cylNonEmpty w = true := by
  unfold cylNonEmpty
  rw [adj5Word_of_isFactorInf w h, cylNonEmptyAux_of_cylAux w _ _ _ (isFactorInf_b5_cyl_nonempty h)]
  rfl

theorem occ_b5_of_between {u : List (Fin 5)} {p₁ p₂ q : ℕ}
    (h1 : ∀ j (hj : j < u.length), b5 (p₁ + j) = u[j])
    (h2 : ∀ j (hj : j < u.length), b5 (p₂ + j) = u[j])
    (hbet : min (lambda' (prefixOf b5 p₁)) (lambda' (prefixOf b5 p₂)) ≤ lambda' (prefixOf b5 q) ∧
            lambda' (prefixOf b5 q) ≤ max (lambda' (prefixOf b5 p₁)) (lambda' (prefixOf b5 p₂))) :
    ∀ j (hj : j < u.length), b5 (q + j) = u[j] := by
  intro j
  induction j using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hq_pref : prefixOf b5 (q + k) = prefixOf b5 q ++ u.take k := by
      rw [prefixOf_add]; congr 1
      apply List.ext_getElem
      · simp [le_of_lt hk]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_take]
        exact ih i (by simp at hi1; omega) (by simp at hi1; omega)
    have hp1_pref := prefixOf_b5_add_take (le_of_lt hk) h1
    have hp2_pref := prefixOf_b5_add_take (le_of_lt hk) h2
    have hx1 : InLetterInterval u[k] (lambda' (prefixOf b5 p₁) + lambda' (u.take k)) := by
      rw [← lambdaPrime_append, ← hp1_pref, ← h1 k hk]
      exact b5_prefix_in_letter_interval (p₁ + k)
    have hx2 : InLetterInterval u[k] (lambda' (prefixOf b5 p₂) + lambda' (u.take k)) := by
      rw [← lambdaPrime_append, ← hp2_pref, ← h2 k hk]
      exact b5_prefix_in_letter_interval (p₂ + k)
    unfold InLetterInterval at hx1 hx2
    have hxq : InLetterInterval u[k] (lambda' (prefixOf b5 (q + k))) := by
      rw [hq_pref, lambdaPrime_append]
      unfold InLetterInterval
      rcases le_total (lambda' (prefixOf b5 p₁)) (lambda' (prefixOf b5 p₂)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hbet
        exact ⟨by linarith [hx1.1, hbet.1], by linarith [hx2.2, hbet.2]⟩
      · rw [min_eq_right hle, max_eq_left hle] at hbet
        exact ⟨by linarith [hx2.1, hbet.1], by linarith [hx1.2, hbet.2]⟩
    exact inLetterInterval_unique (b5_prefix_in_letter_interval (q + k)) hxq

/-- Bound the distance between two occurrence coordinates by ruling out the factor `u ++ u`. -/
theorem cyl_dist_lt_abs_lambda_of_not_square {u : List (Fin 5)} {p₁ p₂ : ℕ}
    (hu : u ≠ []) (hnosq : ¬ IsFactorInf (u ++ u) b5)
    (h1 : ∀ j (hj : j < u.length), b5 (p₁ + j) = u[j])
    (h2 : ∀ j (hj : j < u.length), b5 (p₂ + j) = u[j]) :
    |lambda' (prefixOf b5 p₂) - lambda' (prefixOf b5 p₁)| < |lambda' u| := by
  have hlu : lambda' u ≠ 0 := lambdaPrime_ne_zero_of_ne_nil hu
  set x₁ := lambda' (prefixOf b5 p₁)
  set x₂ := lambda' (prefixOf b5 p₂)
  set D := lambda' u
  have hq1 : lambda' (prefixOf b5 (p₁ + u.length)) = x₁ + D := lambdaPrime_prefixOf_occ h1
  have hq2 : lambda' (prefixOf b5 (p₂ + u.length)) = x₂ + D := lambdaPrime_prefixOf_occ h2
  have mk_sq : ∀ p : ℕ,
      (∀ j (hj : j < u.length), b5 (p + j) = u[j]) →
      (∀ j (hj : j < u.length), b5 (p + u.length + j) = u[j]) →
      IsFactorInf (u ++ u) b5 := by
    intro p ha hb
    refine ⟨p, fun j hj => ?_⟩
    by_cases hju : j < u.length
    · rw [List.getElem_append_left hju]; exact ha j hju
    · rw [List.getElem_append_right (by omega)]
      have hidx : p + j = p + u.length + (j - u.length) := by omega
      rw [hidx]; exact hb (j - u.length) (by simp at hj; omega)
  by_contra hnot
  have hge : |D| ≤ |x₂ - x₁| := le_of_not_gt hnot
  rcases lt_or_gt_of_ne hlu with hDneg | hDpos
  · rw [abs_of_neg hDneg] at hge
    rcases le_abs.mp hge with hcase | hcase
    · have hbet : min x₁ x₂ ≤ lambda' (prefixOf b5 (p₂ + u.length)) ∧
          lambda' (prefixOf b5 (p₂ + u.length)) ≤ max x₁ x₂ := by
        have hle : x₁ ≤ x₂ := by linarith
        rw [min_eq_left hle, max_eq_right hle, hq2]; exact ⟨by linarith, by linarith⟩
      exact hnosq (mk_sq p₂ h2 (occ_b5_of_between h1 h2 hbet))
    · have hbet : min x₁ x₂ ≤ lambda' (prefixOf b5 (p₁ + u.length)) ∧
          lambda' (prefixOf b5 (p₁ + u.length)) ≤ max x₁ x₂ := by
        have hle : x₂ ≤ x₁ := by linarith
        rw [min_eq_right hle, max_eq_left hle, hq1]; exact ⟨by linarith, by linarith⟩
      exact hnosq (mk_sq p₁ h1 (occ_b5_of_between h1 h2 hbet))
  · rw [abs_of_pos hDpos] at hge
    rcases le_abs.mp hge with hcase | hcase
    · have hbet : min x₁ x₂ ≤ lambda' (prefixOf b5 (p₁ + u.length)) ∧
          lambda' (prefixOf b5 (p₁ + u.length)) ≤ max x₁ x₂ := by
        have hle : x₁ ≤ x₂ := by linarith
        rw [min_eq_left hle, max_eq_right hle, hq1]; exact ⟨by linarith, by linarith⟩
      exact hnosq (mk_sq p₁ h1 (occ_b5_of_between h1 h2 hbet))
    · have hbet : min x₁ x₂ ≤ lambda' (prefixOf b5 (p₂ + u.length)) ∧
          lambda' (prefixOf b5 (p₂ + u.length)) ≤ max x₁ x₂ := by
        have hle : x₂ ≤ x₁ := by linarith
        rw [min_eq_right hle, max_eq_left hle, hq2]; exact ⟨by linarith, by linarith⟩
      exact hnosq (mk_sq p₂ h2 (occ_b5_of_between h1 h2 hbet))

/-- General interval-coding convexity opposite-sign law: if `u, v ≠ []`, `¬ IsFactorInf (u ++ u) b5`,
and `IsFactorInf (u ++ v ++ u) b5`, then `lambda' u * lambda' v < 0` and
`|lambda' (u ++ v)| < |lambda' u|`. -/
theorem b5_uvu_opposite_signs_of_not_square {u v : List (Fin 5)}
    (hu : u ≠ []) (hv : v ≠ [])
    (hnosq : ¬ IsFactorInf (u ++ u) b5)
    (hfac : IsFactorInf (u ++ v ++ u) b5) :
    lambda' u ≠ 0 ∧ lambda' v ≠ 0 ∧
    lambda' u * lambda' v < 0 ∧
    |lambda' (u ++ v)| < |lambda' u| := by
  have hlu : lambda' u ≠ 0 := lambdaPrime_ne_zero_of_ne_nil hu
  have hlv : lambda' v ≠ 0 := lambdaPrime_ne_zero_of_ne_nil hv
  rcases hfac with ⟨p₁, hp₁⟩
  let p₂ := p₁ + u.length + v.length
  have hu1 : ∀ j (hj : j < u.length), b5 (p₁ + j) = u[j] := fun j hj => by
    have h := hp₁ j (by simp; omega)
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj] at h; exact h
  have huv1 : ∀ j (hj : j < (u ++ v).length), b5 (p₁ + j) = (u ++ v)[j] := fun j hj => by
    have h := hp₁ j (by simp at hj ⊢; omega)
    rw [List.getElem_append_left hj] at h; exact h
  have hu2 : ∀ j (hj : j < u.length), b5 (p₂ + j) = u[j] := fun j hj => by
    have h := hp₁ ((u ++ v).length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at h
    have hidx : p₁ + ((u ++ v).length + j) = p₂ + j := by simp only [List.length_append, p₂]; omega
    rw [hidx] at h; simpa [Nat.add_sub_cancel_left] using h
  have hdist := cyl_dist_lt_abs_lambda_of_not_square hu hnosq hu1 hu2
  have hx₂ : lambda' (prefixOf b5 p₂) = lambda' (prefixOf b5 p₁) + lambda' (u ++ v) := by
    have h := lambdaPrime_prefixOf_occ huv1
    have hp2 : p₁ + (u ++ v).length = p₂ := by simp only [List.length_append, p₂]; omega
    rwa [hp2] at h
  have habs : |lambda' (u ++ v)| < |lambda' u| := by
    rw [hx₂] at hdist; simpa [add_sub_cancel_left] using hdist
  have hsum : lambda' (u ++ v) = lambda' u + lambda' v := lambdaPrime_append u v
  have hopp : lambda' u * lambda' v < 0 := by
    rcases lt_or_gt_of_ne hlu with hDneg | hDpos
    · rw [abs_of_neg hDneg] at habs
      have h1 : lambda' u < lambda' (u ++ v) := by linarith [(abs_lt.mp habs).1]
      have h2 : 0 < lambda' v := by linarith
      nlinarith
    · rw [abs_of_pos hDpos] at habs
      have h1 : lambda' (u ++ v) < lambda' u := (abs_lt.mp habs).2
      have h2 : lambda' v < 0 := by linarith
      nlinarith
  exact ⟨hlu, hlv, hopp, habs⟩

/-! ### Section 5: Soundness of `prop2Feasible` and `prop3Feasible` -/

theorem oppStep_sound {xi_val xj_val : ℝ} {xi xj : ZIv} {c : ZPhiS}
    (hxi : xi.mem xi_val) (hxj : xj.mem xj_val)
    (hsgn : 0 ≤ xi.lo.toReal ∨ xi.hi.toReal ≤ 0)
    (hopp : |xi_val + xj_val + c.toReal| < |xi_val|) :
    (oppStep xi xj c).1.mem xi_val ∧ (oppStep xi xj c).2.mem xj_val ∧
    (0 ≤ (oppStep xi xj c).1.lo.toReal ∨ (oppStep xi xj c).1.hi.toReal ≤ 0) := by
  unfold oppStep
  cases hpos : ZPhiS.leB ZPhiS.zero xi.lo
  · have hneg_lo : xi.lo.toReal < 0 := by
      have hnot : ¬ (ZPhiS.zero.toReal ≤ xi.lo.toReal) :=
        fun h => by rw [ZPhiS.leB_iff_toReal_le.mpr h] at hpos; cases hpos
      simpa using hnot
    have hhi_le : xi.hi.toReal ≤ 0 := hsgn.resolve_left (by linarith)
    have hxi_neg : xi_val < 0 := lt_of_lt_of_le hxi.2 hhi_le
    rw [abs_of_neg hxi_neg] at hopp
    have habs := abs_lt.mp hopp
    have hxj_mem : (ZIv.inter xj ⟨ZPhiS.neg c, ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.lo xi.lo) c)⟩).mem xj_val := by
      refine ZIv.mem_inter hxj ⟨?_, ?_⟩
      · simp only [ZPhiS.toReal_neg]; linarith [habs.2]
      · simp only [ZPhiS.toReal_neg, ZPhiS.toReal_add]; linarith [habs.1, hxi.1]
    have hxi_mem : (ZIv.inter xi ⟨xi.lo, ZPhiS.halfHi (ZPhiS.neg (ZPhiS.add
        (ZIv.inter xj ⟨ZPhiS.neg c, ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.lo xi.lo) c)⟩).lo c))⟩).mem xi_val := by
      refine ZIv.mem_inter hxi ⟨hxi.1, ?_⟩
      have hhalf := ZPhiS.le_halfHi (ZPhiS.neg (ZPhiS.add
        (ZIv.inter xj ⟨ZPhiS.neg c, ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.lo xi.lo) c)⟩).lo c))
      simp only [ZPhiS.toReal_neg, ZPhiS.toReal_add] at hhalf
      linarith [habs.1, hxj_mem.1]
    have hsgn' : (ZIv.inter xi ⟨xi.lo, ZPhiS.halfHi (ZPhiS.neg (ZPhiS.add
        (ZIv.inter xj ⟨ZPhiS.neg c, ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.lo xi.lo) c)⟩).lo c))⟩).hi.toReal ≤ 0 := by
      simp only [ZIv.inter, ZPhiS.minB_toReal]
      exact le_trans (min_le_left _ _) hhi_le
    exact ⟨hxi_mem, hxj_mem, Or.inr hsgn'⟩
  · have hlo_ge : 0 ≤ xi.lo.toReal := by simpa using ZPhiS.leB_iff_toReal_le.mp hpos
    have hxi_pos : 0 < xi_val := lt_of_le_of_lt hlo_ge hxi.1
    rw [abs_of_pos hxi_pos] at hopp
    have habs := abs_lt.mp hopp
    have hxj_mem : (ZIv.inter xj ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.hi xi.hi) c), ZPhiS.neg c⟩).mem xj_val := by
      refine ZIv.mem_inter hxj ⟨?_, ?_⟩
      · simp only [ZPhiS.toReal_neg, ZPhiS.toReal_add]; linarith [habs.1, hxi.2]
      · simp only [ZPhiS.toReal_neg]; linarith [habs.2]
    have hxi_mem : (ZIv.inter xi ⟨ZPhiS.halfLo (ZPhiS.neg (ZPhiS.add
        (ZIv.inter xj ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.hi xi.hi) c), ZPhiS.neg c⟩).hi c)), xi.hi⟩).mem xi_val := by
      refine ZIv.mem_inter hxi ⟨?_, hxi.2⟩
      have hhalf := ZPhiS.halfLo_le (ZPhiS.neg (ZPhiS.add
        (ZIv.inter xj ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.hi xi.hi) c), ZPhiS.neg c⟩).hi c))
      simp only [ZPhiS.toReal_neg, ZPhiS.toReal_add] at hhalf
      linarith [habs.1, hxj_mem.2]
    have hsgn' : 0 ≤ (ZIv.inter xi ⟨ZPhiS.halfLo (ZPhiS.neg (ZPhiS.add
        (ZIv.inter xj ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.hi xi.hi) c), ZPhiS.neg c⟩).hi c)), xi.hi⟩).lo.toReal := by
      simp only [ZIv.inter, ZPhiS.maxB_toReal]
      exact le_trans hlo_ge (le_max_left _ _)
    exact ⟨hxi_mem, hxj_mem, Or.inl hsgn'⟩

theorem prop2Iter_sound (cPt : ZPhiS) (dIv : ZIv) (x1 x2 : ℝ)
    (hd : dIv.mem (x1 + x2 + cPt.toReal))
    (hopp : |x1 + x2 + cPt.toReal| < |x1|) :
    ∀ n (a1 a2 : ZIv), a1.mem x1 → a2.mem x2 →
      (0 ≤ a1.lo.toReal ∨ a1.hi.toReal ≤ 0) →
      prop2Iter cPt dIv n a1 a2 = true := by
  intro n
  induction n with
  | zero =>
    intro a1 a2 h1 h2 _
    simp [prop2Iter, ZIv.isEmpty_eq_false_of_mem h1, ZIv.isEmpty_eq_false_of_mem h2]
  | succ n ih =>
    intro a1 a2 h1 h2 hsgn
    unfold prop2Iter
    rw [ZIv.isEmpty_eq_false_of_mem h1, ZIv.isEmpty_eq_false_of_mem h2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases hpos : ZPhiS.leB ZPhiS.zero a1.lo
    · have hneg_lo : a1.lo.toReal < 0 := by
        have hnot : ¬ (ZPhiS.zero.toReal ≤ a1.lo.toReal) :=
          fun h => by rw [ZPhiS.leB_iff_toReal_le.mpr h] at hpos; cases hpos
        simpa using hnot
      have hhi_le : a1.hi.toReal ≤ 0 := hsgn.resolve_left (by linarith)
      have hx1_neg : x1 < 0 := lt_of_lt_of_le h1.2 hhi_le
      rw [abs_of_neg hx1_neg] at hopp
      have habs := abs_lt.mp hopp
      let de := ZIv.inter dIv ⟨a1.lo, ZPhiS.neg a1.lo⟩
      have hde : de.mem (x1 + x2 + cPt.toReal) :=
        ZIv.mem_inter hd ⟨by linarith [habs.1, h1.1], by simp [ZPhiS.toReal_neg]; linarith [habs.2, h1.1]⟩
      rw [ZIv.isEmpty_eq_false_of_mem hde]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum : (ZIv.sub (de.subPt cPt) a1).mem x2 := by
        have hsub := ZIv.mem_sub (ZIv.mem_subPt hde (pt := cPt)) h1
        convert hsub using 1; ring
      have hb2_0 : (ZIv.inter a2 ⟨ZPhiS.neg cPt, ZPhiS.neg (ZPhiS.add (ZPhiS.add a1.lo a1.lo) cPt)⟩).mem x2 := by
        refine ZIv.mem_inter h2 ⟨?_, ?_⟩
        · simp [ZPhiS.toReal_neg]; linarith [habs.2]
        · simp [ZPhiS.toReal_neg, ZPhiS.toReal_add]; linarith [habs.1, h1.1]
      let b2 := ZIv.inter (ZIv.inter a2 ⟨ZPhiS.neg cPt, ZPhiS.neg (ZPhiS.add (ZPhiS.add a1.lo a1.lo) cPt)⟩)
          (ZIv.sub (de.subPt cPt) a1)
      have hb2 : b2.mem x2 := ZIv.mem_inter hb2_0 hsum
      rw [ZIv.isEmpty_eq_false_of_mem hb2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb1_0 : (ZIv.inter a1 ⟨a1.lo, ZPhiS.halfHi (ZPhiS.neg (ZPhiS.add b2.lo cPt))⟩).mem x1 := by
        refine ZIv.mem_inter h1 ⟨h1.1, ?_⟩
        have hhalf := ZPhiS.le_halfHi (ZPhiS.neg (ZPhiS.add b2.lo cPt))
        simp only [ZPhiS.toReal_neg, ZPhiS.toReal_add] at hhalf
        linarith [habs.1, hb2.1]
      have hsum1 : (ZIv.sub (de.subPt cPt) b2).mem x1 := by
        have hsub := ZIv.mem_sub (ZIv.mem_subPt hde (pt := cPt)) hb2
        convert hsub using 1; ring
      let b1 := ZIv.inter (ZIv.inter a1 ⟨a1.lo, ZPhiS.halfHi (ZPhiS.neg (ZPhiS.add b2.lo cPt))⟩)
          (ZIv.sub (de.subPt cPt) b2)
      have hb1 : b1.mem x1 := ZIv.mem_inter hb1_0 hsum1
      have hsgn' : b1.hi.toReal ≤ (0 : ℝ) := by
        simp only [b1, ZIv.inter, ZPhiS.minB_toReal]
        exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hhi_le)
      exact ih b1 b2 hb1 hb2 (Or.inr hsgn')
    · have hlo_ge : 0 ≤ a1.lo.toReal := by simpa using ZPhiS.leB_iff_toReal_le.mp hpos
      have hx1_pos : 0 < x1 := lt_of_le_of_lt hlo_ge h1.1
      rw [abs_of_pos hx1_pos] at hopp
      have habs := abs_lt.mp hopp
      let de := ZIv.inter dIv ⟨ZPhiS.neg a1.hi, a1.hi⟩
      have hde : de.mem (x1 + x2 + cPt.toReal) :=
        ZIv.mem_inter hd ⟨by simp [ZPhiS.toReal_neg]; linarith [habs.1, h1.2], by linarith [habs.2, h1.2]⟩
      rw [ZIv.isEmpty_eq_false_of_mem hde]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum : (ZIv.sub (de.subPt cPt) a1).mem x2 := by
        have hsub := ZIv.mem_sub (ZIv.mem_subPt hde (pt := cPt)) h1
        convert hsub using 1; ring
      have hb2_0 : (ZIv.inter a2 ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add a1.hi a1.hi) cPt), ZPhiS.neg cPt⟩).mem x2 := by
        refine ZIv.mem_inter h2 ⟨?_, ?_⟩
        · simp [ZPhiS.toReal_neg, ZPhiS.toReal_add]; linarith [habs.1, h1.2]
        · simp [ZPhiS.toReal_neg]; linarith [habs.2]
      let b2 := ZIv.inter (ZIv.inter a2 ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add a1.hi a1.hi) cPt), ZPhiS.neg cPt⟩)
          (ZIv.sub (de.subPt cPt) a1)
      have hb2 : b2.mem x2 := ZIv.mem_inter hb2_0 hsum
      rw [ZIv.isEmpty_eq_false_of_mem hb2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb1_0 : (ZIv.inter a1 ⟨ZPhiS.halfLo (ZPhiS.neg (ZPhiS.add b2.hi cPt)), a1.hi⟩).mem x1 := by
        refine ZIv.mem_inter h1 ⟨?_, h1.2⟩
        have hhalf := ZPhiS.halfLo_le (ZPhiS.neg (ZPhiS.add b2.hi cPt))
        simp only [ZPhiS.toReal_neg, ZPhiS.toReal_add] at hhalf
        linarith [habs.1, hb2.2]
      have hsum1 : (ZIv.sub (de.subPt cPt) b2).mem x1 := by
        have hsub := ZIv.mem_sub (ZIv.mem_subPt hde (pt := cPt)) hb2
        convert hsub using 1; ring
      let b1 := ZIv.inter (ZIv.inter a1 ⟨ZPhiS.halfLo (ZPhiS.neg (ZPhiS.add b2.hi cPt)), a1.hi⟩)
          (ZIv.sub (de.subPt cPt) b2)
      have hb1 : b1.mem x1 := ZIv.mem_inter hb1_0 hsum1
      have hsgn' : (0 : ℝ) ≤ b1.lo.toReal := by
        simp only [b1, ZIv.inter, ZPhiS.maxB_toReal]
        exact le_trans hlo_ge (le_trans (le_max_left _ _) (le_max_left _ _))
      exact ih b1 b2 hb1 hb2 (Or.inl hsgn')

theorem prop2Feasible_sound {I1 I2 : ZIv} {cPt : ZPhiS} {dIv : ZIv} {lb1 lb2 : ZPhiS}
    {x1 x2 : ℝ}
    (h1 : I1.mem x1) (h2 : I2.mem x2)
    (h1_span : |x1| < ZPhiS.jSpan.toReal) (h2_span : |x2| < ZPhiS.jSpan.toReal)
    (hlb1_nn : 0 ≤ lb1.toReal) (hlb2_nn : 0 ≤ lb2.toReal)
    (hlb1 : lb1.toReal < |x1|) (hlb2 : lb2.toReal < |x2|)
    (hd : dIv.mem (x1 + x2 + cPt.toReal))
    (hopp : |x1 + x2 + cPt.toReal| < |x1|) :
    prop2Feasible I1 I2 cPt dIv lb1 lb2 = true := by
  unfold prop2Feasible
  have hx1_ne : x1 ≠ 0 := by intro h; rw [h, abs_zero] at hlb1; linarith
  have hx2_ne : x2 ≠ 0 := by intro h; rw [h, abs_zero] at hlb2; linarith
  have hs1 := abs_lt.mp h1_span
  have hs2 := abs_lt.mp h2_span
  rcases lt_or_gt_of_ne hx1_ne with hx1n | hx1p <;> rcases lt_or_gt_of_ne hx2_ne with hx2n | hx2p
  · rw [abs_of_neg hx1n] at hlb1; rw [abs_of_neg hx2n] at hlb2
    have m1 : (ZIv.inter I1 ⟨ZPhiS.negSpan, ZPhiS.neg lb1⟩).mem x1 :=
      ZIv.mem_inter h1 ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hs1.1],
                        by simp [ZPhiS.toReal_neg]; linarith⟩
    have m2 : (ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.neg lb2⟩).mem x2 :=
      ZIv.mem_inter h2 ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hs2.1],
                        by simp [ZPhiS.toReal_neg]; linarith⟩
    have hsgn : (ZIv.inter I1 ⟨ZPhiS.negSpan, ZPhiS.neg lb1⟩).hi.toReal ≤ 0 := by
      simp only [ZIv.inter, ZPhiS.minB_toReal, ZPhiS.toReal_neg]
      exact le_trans (min_le_right _ _) (by linarith)
    have hok := prop2Iter_sound cPt dIv x1 x2 hd hopp 3 _ _ m1 m2 (Or.inr hsgn)
    simp [hok]
  · rw [abs_of_neg hx1n] at hlb1; rw [abs_of_pos hx2p] at hlb2
    have m1 : (ZIv.inter I1 ⟨ZPhiS.negSpan, ZPhiS.neg lb1⟩).mem x1 :=
      ZIv.mem_inter h1 ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hs1.1],
                        by simp [ZPhiS.toReal_neg]; linarith⟩
    have m2 : (ZIv.inter I2 ⟨lb2, ZPhiS.jSpan⟩).mem x2 :=
      ZIv.mem_inter h2 ⟨hlb2, hs2.2⟩
    have hsgn : (ZIv.inter I1 ⟨ZPhiS.negSpan, ZPhiS.neg lb1⟩).hi.toReal ≤ 0 := by
      simp only [ZIv.inter, ZPhiS.minB_toReal, ZPhiS.toReal_neg]
      exact le_trans (min_le_right _ _) (by linarith)
    have hok := prop2Iter_sound cPt dIv x1 x2 hd hopp 3 _ _ m1 m2 (Or.inr hsgn)
    simp [hok]
  · rw [abs_of_pos hx1p] at hlb1; rw [abs_of_neg hx2n] at hlb2
    have m1 : (ZIv.inter I1 ⟨lb1, ZPhiS.jSpan⟩).mem x1 := ZIv.mem_inter h1 ⟨hlb1, hs1.2⟩
    have m2 : (ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.neg lb2⟩).mem x2 :=
      ZIv.mem_inter h2 ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hs2.1],
                        by simp [ZPhiS.toReal_neg]; linarith⟩
    have hsgn : 0 ≤ (ZIv.inter I1 ⟨lb1, ZPhiS.jSpan⟩).lo.toReal := by
      simp only [ZIv.inter, ZPhiS.maxB_toReal]
      exact le_trans hlb1_nn (le_max_right _ _)
    have hok := prop2Iter_sound cPt dIv x1 x2 hd hopp 3 _ _ m1 m2 (Or.inl hsgn)
    simp [hok]
  · rw [abs_of_pos hx1p] at hlb1; rw [abs_of_pos hx2p] at hlb2
    have m1 : (ZIv.inter I1 ⟨lb1, ZPhiS.jSpan⟩).mem x1 := ZIv.mem_inter h1 ⟨hlb1, hs1.2⟩
    have m2 : (ZIv.inter I2 ⟨lb2, ZPhiS.jSpan⟩).mem x2 := ZIv.mem_inter h2 ⟨hlb2, hs2.2⟩
    have hsgn : 0 ≤ (ZIv.inter I1 ⟨lb1, ZPhiS.jSpan⟩).lo.toReal := by
      simp only [ZIv.inter, ZPhiS.maxB_toReal]
      exact le_trans hlb1_nn (le_max_right _ _)
    have hok := prop2Iter_sound cPt dIv x1 x2 hd hopp 3 _ _ m1 m2 (Or.inl hsgn)
    simp [hok]

theorem prop3Iter_sound (c01 c02 c12 : ZPhiS) (d01 d02 d12 : ZIv) (v0 v1 v2 : ℝ)
    (hd01 : d01.mem (v0 + v1 + c01.toReal))
    (hd02 : d02.mem (v0 + v2 + c02.toReal))
    (hd12 : d12.mem (v1 + v2 + c12.toReal))
    (ho01 : |v0 + v1 + c01.toReal| < |v0|)
    (ho02 : |v0 + v2 + c02.toReal| < |v0|)
    (ho12 : |v1 + v2 + c12.toReal| < |v1|) :
    ∀ n (x0 x1 x2 : ZIv), x0.mem v0 → x1.mem v1 → x2.mem v2 →
      (0 ≤ x0.lo.toReal ∨ x0.hi.toReal ≤ 0) →
      (0 ≤ x1.lo.toReal ∨ x1.hi.toReal ≤ 0) →
      prop3Iter c01 c02 c12 d01 d02 d12 n x0 x1 x2 = true := by
  intro n
  induction n with
  | zero =>
    intro x0 x1 x2 h0 h1 h2 _ _
    simp [prop3Iter, ZIv.isEmpty_eq_false_of_mem h0, ZIv.isEmpty_eq_false_of_mem h1,
      ZIv.isEmpty_eq_false_of_mem h2]
  | succ n ih =>
    intro x0 x1 x2 h0 h1 h2 hs0 hs1
    unfold prop3Iter
    rw [ZIv.isEmpty_eq_false_of_mem h0, ZIv.isEmpty_eq_false_of_mem h1,
        ZIv.isEmpty_eq_false_of_mem h2]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hbound : ∀ (xi : ZIv) (vi w : ℝ), xi.mem vi → (0 ≤ xi.lo.toReal ∨ xi.hi.toReal ≤ 0) →
        |w| < |vi| →
        (if ZPhiS.leB ZPhiS.zero xi.lo then (⟨ZPhiS.neg xi.hi, xi.hi⟩ : ZIv) else ⟨xi.lo, ZPhiS.neg xi.lo⟩).mem w := by
      intro xi vi w hxi hsi hlt
      cases hp : ZPhiS.leB ZPhiS.zero xi.lo
      · have hneg_lo : xi.lo.toReal < 0 := by
          have hnot : ¬ (ZPhiS.zero.toReal ≤ xi.lo.toReal) :=
            fun h => by rw [ZPhiS.leB_iff_toReal_le.mpr h] at hp; cases hp
          simpa using hnot
        have hhi_le : xi.hi.toReal ≤ 0 := hsi.resolve_left (by linarith)
        have hvi_neg : vi < 0 := lt_of_lt_of_le hxi.2 hhi_le
        rw [abs_of_neg hvi_neg] at hlt
        have habs := abs_lt.mp hlt
        simp only [Bool.false_eq_true, ↓reduceIte, ZIv.mem, ZPhiS.toReal_neg]
        exact ⟨by linarith [habs.1, hxi.1], by linarith [habs.2, hxi.1]⟩
      · have hlo_ge : 0 ≤ xi.lo.toReal := by simpa using ZPhiS.leB_iff_toReal_le.mp hp
        have hvi_pos : 0 < vi := lt_of_le_of_lt hlo_ge hxi.1
        rw [abs_of_pos hvi_pos] at hlt
        have habs := abs_lt.mp hlt
        simp only [↓reduceIte, ZIv.mem, ZPhiS.toReal_neg]
        exact ⟨by linarith [habs.1, hxi.2], by linarith [habs.2, hxi.2]⟩
    let b0 : ZIv := if ZPhiS.leB ZPhiS.zero x0.lo then ⟨ZPhiS.neg x0.hi, x0.hi⟩ else ⟨x0.lo, ZPhiS.neg x0.lo⟩
    let b1 : ZIv := if ZPhiS.leB ZPhiS.zero x1.lo then ⟨ZPhiS.neg x1.hi, x1.hi⟩ else ⟨x1.lo, ZPhiS.neg x1.lo⟩
    let y01 := ZIv.inter (ZIv.inter d01 b0) ((ZIv.add x0 x1).addPt c01)
    let y02 := ZIv.inter (ZIv.inter d02 b0) ((ZIv.add x0 x2).addPt c02)
    let y12 := ZIv.inter (ZIv.inter d12 b1) ((ZIv.add x1 x2).addPt c12)
    have hy01 : y01.mem (v0 + v1 + c01.toReal) :=
      ZIv.mem_inter (ZIv.mem_inter hd01 (hbound x0 v0 _ h0 hs0 ho01)) (ZIv.mem_addPt (ZIv.mem_add h0 h1))
    have hy02 : y02.mem (v0 + v2 + c02.toReal) :=
      ZIv.mem_inter (ZIv.mem_inter hd02 (hbound x0 v0 _ h0 hs0 ho02)) (ZIv.mem_addPt (ZIv.mem_add h0 h2))
    have hy12 : y12.mem (v1 + v2 + c12.toReal) :=
      ZIv.mem_inter (ZIv.mem_inter hd12 (hbound x1 v1 _ h1 hs1 ho12)) (ZIv.mem_addPt (ZIv.mem_add h1 h2))
    rw [ZIv.isEmpty_eq_false_of_mem hy01, ZIv.isEmpty_eq_false_of_mem hy02, ZIv.isEmpty_eq_false_of_mem hy12]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rcases oppStep_sound h0 h1 hs0 ho01 with ⟨h0a, h1a, hs0a⟩
    rcases oppStep_sound h0a h2 hs0a ho02 with ⟨h0b, h2a, hs0b⟩
    have hs1a : 0 ≤ (oppStep x0 x1 c01).2.lo.toReal ∨ (oppStep x0 x1 c01).2.hi.toReal ≤ 0 := by
      unfold oppStep
      split_ifs <;> simp only [ZIv.inter, ZPhiS.maxB_toReal, ZPhiS.minB_toReal]
      · rcases hs1 with h | h
        · exact Or.inl (le_trans h (le_max_left _ _))
        · exact Or.inr (le_trans (min_le_left _ _) h)
      · rcases hs1 with h | h
        · exact Or.inl (le_trans h (le_max_left _ _))
        · exact Or.inr (le_trans (min_le_left _ _) h)
    rcases oppStep_sound h1a h2a hs1a ho12 with ⟨h1b, h2b, hs1b⟩
    let x0b := (oppStep (oppStep x0 x1 c01).1 x2 c02).1
    let x1b := (oppStep (oppStep x0 x1 c01).2 (oppStep (oppStep x0 x1 c01).1 x2 c02).2 c12).1
    let x2b := (oppStep (oppStep x0 x1 c01).2 (oppStep (oppStep x0 x1 c01).1 x2 c02).2 c12).2
    rw [ZIv.isEmpty_eq_false_of_mem h0b, ZIv.isEmpty_eq_false_of_mem h1b, ZIv.isEmpty_eq_false_of_mem h2b]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    let s01 := y01.subPt c01
    let s02 := y02.subPt c02
    let s12 := y12.subPt c12
    have hs01_m : s01.mem (v0 + v1) := by
      have h := ZIv.mem_subPt hy01 (pt := c01)
      rwa [show v0 + v1 + c01.toReal - c01.toReal = v0 + v1 by ring] at h
    have hs02_m : s02.mem (v0 + v2) := by
      have h := ZIv.mem_subPt hy02 (pt := c02)
      rwa [show v0 + v2 + c02.toReal - c02.toReal = v0 + v2 by ring] at h
    have hs12_m : s12.mem (v1 + v2) := by
      have h := ZIv.mem_subPt hy12 (pt := c12)
      rwa [show v1 + v2 + c12.toReal - c12.toReal = v1 + v2 by ring] at h
    let x0' := ZIv.inter x0b (ZIv.inter (ZIv.sub s01 x1b) (ZIv.sub s02 x2b))
    let x1' := ZIv.inter x1b (ZIv.inter (ZIv.sub s01 x0b) (ZIv.sub s12 x2b))
    let x2' := ZIv.inter x2b (ZIv.inter (ZIv.sub s02 x0b) (ZIv.sub s12 x1b))
    have h0' : x0'.mem v0 := ZIv.mem_inter h0b (ZIv.mem_inter
      (by have h := ZIv.mem_sub hs01_m h1b; rwa [show v0 + v1 - v1 = v0 by ring] at h)
      (by have h := ZIv.mem_sub hs02_m h2b; rwa [show v0 + v2 - v2 = v0 by ring] at h))
    have h1' : x1'.mem v1 := ZIv.mem_inter h1b (ZIv.mem_inter
      (by have h := ZIv.mem_sub hs01_m h0b; rwa [show v0 + v1 - v0 = v1 by ring] at h)
      (by have h := ZIv.mem_sub hs12_m h2b; rwa [show v1 + v2 - v2 = v1 by ring] at h))
    have h2' : x2'.mem v2 := ZIv.mem_inter h2b (ZIv.mem_inter
      (by have h := ZIv.mem_sub hs02_m h0b; rwa [show v0 + v2 - v0 = v2 by ring] at h)
      (by have h := ZIv.mem_sub hs12_m h1b; rwa [show v1 + v2 - v1 = v2 by ring] at h))
    let x0'' := ZIv.inter x0' (ZIv.half (ZIv.sub (ZIv.add s01 s02) s12))
    let x1'' := ZIv.inter x1' (ZIv.half (ZIv.sub (ZIv.add s01 s12) s02))
    let x2'' := ZIv.inter x2' (ZIv.half (ZIv.sub (ZIv.add s02 s12) s01))
    have h0'' : x0''.mem v0 := ZIv.mem_inter h0' (by
      have h := ZIv.mem_half (ZIv.mem_sub (ZIv.mem_add hs01_m hs02_m) hs12_m)
      rwa [show (v0 + v1 + (v0 + v2) - (v1 + v2)) / 2 = v0 by ring] at h)
    have h1'' : x1''.mem v1 := ZIv.mem_inter h1' (by
      have h := ZIv.mem_half (ZIv.mem_sub (ZIv.mem_add hs01_m hs12_m) hs02_m)
      rwa [show (v0 + v1 + (v1 + v2) - (v0 + v2)) / 2 = v1 by ring] at h)
    have h2'' : x2''.mem v2 := ZIv.mem_inter h2' (by
      have h := ZIv.mem_half (ZIv.mem_sub (ZIv.mem_add hs02_m hs12_m) hs01_m)
      rwa [show (v0 + v2 + (v1 + v2) - (v0 + v1)) / 2 = v2 by ring] at h)
    have hs0'' : 0 ≤ x0''.lo.toReal ∨ x0''.hi.toReal ≤ 0 := by
      rcases hs0b with h | h
      · left; simp only [x0'', x0', ZIv.inter, ZPhiS.maxB_toReal]; exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
      · right; simp only [x0'', x0', ZIv.inter, ZPhiS.minB_toReal]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h)
    have hs1'' : 0 ≤ x1''.lo.toReal ∨ x1''.hi.toReal ≤ 0 := by
      rcases hs1b with h | h
      · left; simp only [x1'', x1', ZIv.inter, ZPhiS.maxB_toReal]; exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
      · right; simp only [x1'', x1', ZIv.inter, ZPhiS.minB_toReal]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h)
    exact ih x0'' x1'' x2'' h0'' h1'' h2'' hs0'' hs1''

theorem prop3Feasible_sound {dom0 dom1 dom2 : ZIv} {c01 : ZPhiS} {d01 : ZIv}
    {c02 : ZPhiS} {d02 : ZIv} {c12 : ZPhiS} {d12 : ZIv} {lb0 lb1 lb2 : ZPhiS}
    {v0 v1 v2 : ℝ}
    (h0 : dom0.mem v0) (h1 : dom1.mem v1) (h2 : dom2.mem v2)
    (hsp0 : |v0| < ZPhiS.jSpan.toReal) (hsp1 : |v1| < ZPhiS.jSpan.toReal) (hsp2 : |v2| < ZPhiS.jSpan.toReal)
    (hnn0 : 0 ≤ lb0.toReal) (hnn1 : 0 ≤ lb1.toReal) (hnn2 : 0 ≤ lb2.toReal)
    (hlb0 : lb0.toReal < |v0|) (hlb1 : lb1.toReal < |v1|) (hlb2 : lb2.toReal < |v2|)
    (hd01 : d01.mem (v0 + v1 + c01.toReal))
    (hd02 : d02.mem (v0 + v2 + c02.toReal))
    (hd12 : d12.mem (v1 + v2 + c12.toReal))
    (ho01 : |v0 + v1 + c01.toReal| < |v0|)
    (ho02 : |v0 + v2 + c02.toReal| < |v0|)
    (ho12 : |v1 + v2 + c12.toReal| < |v1|) :
    prop3Feasible dom0 dom1 dom2 c01 d01 c02 d02 c12 d12 lb0 lb1 lb2 = true := by
  have pick : ∀ (dom : ZIv) (lb : ZPhiS) (v : ℝ),
      dom.mem v → |v| < ZPhiS.jSpan.toReal → 0 ≤ lb.toReal → lb.toReal < |v| →
      ∃ iv ∈ [ZIv.inter dom ⟨lb, ZPhiS.jSpan⟩, ZIv.inter dom ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩],
        iv.mem v ∧ (0 ≤ iv.lo.toReal ∨ iv.hi.toReal ≤ 0) := by
    intro dom lb v hv hsp hnn hlb
    have hne : v ≠ 0 := by intro h; rw [h, abs_zero] at hlb; linarith
    have hs := abs_lt.mp hsp
    rcases lt_or_gt_of_ne hne with hn | hp
    · rw [abs_of_neg hn] at hlb
      refine ⟨ZIv.inter dom ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩, by simp, ?_, ?_⟩
      · exact ZIv.mem_inter hv ⟨by simp [ZPhiS.negSpan, ZPhiS.toReal_neg]; linarith [hs.1],
                                by simp [ZPhiS.toReal_neg]; linarith⟩
      · right; simp only [ZIv.inter, ZPhiS.minB_toReal, ZPhiS.toReal_neg]
        exact le_trans (min_le_right _ _) (by linarith)
    · rw [abs_of_pos hp] at hlb
      refine ⟨ZIv.inter dom ⟨lb, ZPhiS.jSpan⟩, by simp, ZIv.mem_inter hv ⟨hlb, hs.2⟩, ?_⟩
      left; simp only [ZIv.inter, ZPhiS.maxB_toReal]
      exact le_trans hnn (le_max_right _ _)
  rcases pick dom0 lb0 v0 h0 hsp0 hnn0 hlb0 with ⟨iv0, hi0, hm0, hs0⟩
  rcases pick dom1 lb1 v1 h1 hsp1 hnn1 hlb1 with ⟨iv1, hi1, hm1, hs1⟩
  rcases pick dom2 lb2 v2 h2 hsp2 hnn2 hlb2 with ⟨iv2, hi2, hm2, _⟩
  unfold prop3Feasible
  rw [List.any_eq_true]
  refine ⟨iv0, hi0, ?_⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', ZIv.isEmpty_eq_false_of_mem hm0, List.any_eq_true]
  refine ⟨rfl, iv1, hi1, ?_⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', ZIv.isEmpty_eq_false_of_mem hm1, List.any_eq_true]
  refine ⟨rfl, iv2, hi2, ?_⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', ZIv.isEmpty_eq_false_of_mem hm2]
  exact ⟨rfl, prop3Iter_sound c01 c02 c12 d01 d02 d12 v0 v1 v2 hd01 hd02 hd12 ho01 ho02 ho12 3 iv0 iv1 iv2 hm0 hm1 hm2 hs0 hs1⟩

/-! ### Section 6: Exact `fB5` Block-Boundary Synchronization -/

/-- A letter `c : Fin 5` is a first letter of some `fB5 a` iff `c ∈ {0, 2, 4}`. -/
def isB5BoundaryLetter (c : Fin 5) : Bool :=
  c == 0 || c == 2 || c == 4

theorem fB5_getElem_zero_boundary (a : Fin 5) :
    isB5BoundaryLetter ((fB5 a)[0]'(by have := (fB5_length_bounds a).1; omega)) = true := by
  fin_cases a <;> decide

theorem fB5_getElem_one_not_boundary (a : Fin 5) (h1 : 1 < (fB5 a).length) :
    isB5BoundaryLetter ((fB5 a)[1]'h1) = false := by
  rcases a with ⟨v, hv⟩
  interval_cases v <;> simp [fB5, isB5BoundaryLetter] at h1 ⊢

/-- Exact characterization of block boundaries in `b5`: position `q` is a `blockStart p`
if and only if `b5 q ∈ {0, 2, 4}`! -/
theorem b5_block_boundary_iff (q : ℕ) :
    isB5BoundaryLetter (b5 q) = true ↔ ∃ p : ℕ, q = blockStart p := by
  constructor
  · intro hbd
    rcases exists_block_decomp q with ⟨p, o, ho, hq, hb, _, _⟩
    have hlen := (fB5_length_bounds (b5 p)).2
    have ho_cases : o = 0 ∨ o = 1 := by omega
    rcases ho_cases with rfl | rfl
    · exact ⟨p, by omega⟩
    · rw [hb] at hbd
      have hf := fB5_getElem_one_not_boundary (b5 p) ho
      rw [hf] at hbd; cases hbd
  · rintro ⟨p, rfl⟩
    have hbig : prefixOf b5 (blockStart (p + 1)) =
        applyMorph fB5 (prefixOf b5 p) ++ fB5 (b5 p) := by
      rw [b5_prefix_blockStart (p + 1), prefixOf_succ, applyMorph_append, applyMorph_singleton]
    have hpos := (fB5_length_bounds (b5 p)).1
    have hlt : blockStart p < blockStart (p + 1) := by rw [blockStart_succ]; omega
    have hget : b5 (blockStart p) = (fB5 (b5 p))[0]'(by omega) := by
      have h1 : (prefixOf b5 (blockStart (p + 1)))[blockStart p]'(by simp [hlt]) = b5 (blockStart p) :=
        prefixOf_getElem b5 _ _ (by simp [hlt])
      rw [← h1]; simp only [hbig]
      rw [List.getElem_append_right (by change blockStart p ≤ blockStart p; omega)]
      simp [blockStart]
    rw [hget]
    exact fB5_getElem_zero_boundary (b5 p)

/-- Deterministic left boundary trim `sOf u ∈ {[], [1], [3]}` of a non-empty `b5`-word. -/
def sOf : List (Fin 5) → List (Fin 5)
  | 1 :: _ => [1]
  | 3 :: _ => [3]
  | _ => []

/-- Deterministic right boundary trim `pOf u ∈ {[], [0], [2]}` of a non-empty `b5`-word. -/
def pOf (u : List (Fin 5)) : List (Fin 5) :=
  match u.getLast? with
  | some 0 => [0]
  | some 2 => [2]
  | _ => []

theorem sOf_length_le_one (u : List (Fin 5)) : (sOf u).length ≤ 1 := by
  cases u with
  | nil => simp [sOf]
  | cons a t => fin_cases a <;> simp [sOf]

theorem pOf_length_le_one (u : List (Fin 5)) : (pOf u).length ≤ 1 := by
  unfold pOf
  cases u.getLast? with
  | none => simp
  | some a => fin_cases a <;> simp

theorem b5_slice_eq_applyMorph {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂) :
    List.ofFn (fun i : Fin (blockStart p₂ - blockStart p₁) => b5 (blockStart p₁ + i.val)) =
      applyMorph fB5 (List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val))) := by
  have h1 : prefixOf b5 (blockStart p₂) =
      prefixOf b5 (blockStart p₁) ++
        List.ofFn (fun i : Fin (blockStart p₂ - blockStart p₁) => b5 (blockStart p₁ + i.val)) := by
    have hle' : blockStart p₁ ≤ blockStart p₂ := blockStart_strictMono.monotone hle
    have hadd := prefixOf_add b5 (blockStart p₁) (blockStart p₂ - blockStart p₁)
    rwa [Nat.add_sub_cancel' hle'] at hadd
  have h2 : prefixOf b5 p₂ = prefixOf b5 p₁ ++ List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val)) := by
    have hadd := prefixOf_add b5 p₁ (p₂ - p₁)
    rwa [Nat.add_sub_cancel' hle] at hadd
  rw [b5_prefix_blockStart p₂, b5_prefix_blockStart p₁, h2, applyMorph_append] at h1
  exact List.append_cancel_left h1.symm

private theorem fB5_eq_two_of_elem_four {a : Fin 5} {o : ℕ} (ho : o < (fB5 a).length)
    (heq : (fB5 a)[o]'ho = 4) : a = 2 := by
  rcases a with ⟨v, hv⟩
  have ho2 : o < 2 := lt_of_lt_of_le ho (fB5_length_bounds _).2
  interval_cases v <;> interval_cases o <;> (try simp [fB5] at ho heq); rfl

private theorem getElem_pOf_zero (a : Fin 5)
    (h : 0 < (match some a with | some 0 => [0] | some 2 => [2] | _ => ([] : List (Fin 5))).length) :
    a = (match some a with | some 0 => [0] | some 2 => [2] | _ => ([] : List (Fin 5)))[0]'h := by
  rcases a with ⟨v, hv⟩
  interval_cases v <;> simp at h ⊢

/-- Synchronize the two trimmed boundaries at a given occurrence for the descent step.
To identify the cores at different occurrences, cancel the common trims and use
`applyMorph_fB5_injective`. -/
theorem fB5_sync_factor {u : List (Fin 5)} (hu3 : 3 ≤ u.length)
    {q : ℕ} (hocc : ∀ j (hj : j < u.length), b5 (q + j) = u[j]) :
    ∃ p₁ p₂ : ℕ, ∃ u' : List (Fin 5),
      p₁ < p₂ ∧
      q + (sOf u).length = blockStart p₁ ∧
      q + u.length - (pOf u).length = blockStart p₂ ∧
      u'.length = p₂ - p₁ ∧
      (∀ j (hj : j < u'.length), b5 (p₁ + j) = u'[j]) ∧
      u = sOf u ++ applyMorph fB5 u' ++ pOf u ∧
      (6 ≤ u.length → u'.length < u.length) := by
  have hs_le : (sOf u).length ≤ 1 := sOf_length_le_one u
  have hp_le : (pOf u).length ≤ 1 := pOf_length_le_one u
  -- 1. q + (sOf u).length is a block boundary!
  have hb1 : ∃ p₁, q + (sOf u).length = blockStart p₁ := by
    rw [← b5_block_boundary_iff]
    cases u with
    | nil => simp at hu3
    | cons a t =>
      have ha : b5 q = a := by have h0 := hocc 0 (by simp); simpa using h0
      fin_cases a
      · simp [sOf, ha, isB5BoundaryLetter]
      · -- a = 1: b5 q = 1 is at offset 1 of a length-2 block, so q + 1 is the next blockStart!
        rw [b5_block_boundary_iff]
        rcases exists_block_decomp q with ⟨p, o, ho, hq, hb, _, _⟩
        have hlen := (fB5_length_bounds (b5 p)).2
        have ho_eq : o = 1 := by
          by_contra hne
          have ho0 : o = 0 := by omega
          subst ho0
          have hbd := fB5_getElem_zero_boundary (b5 p)
          rw [← hb, ha] at hbd; exact absurd hbd (by decide)
        refine ⟨p + 1, ?_⟩
        rw [blockStart_succ]; simp [sOf]; omega
      · simp [sOf, ha, isB5BoundaryLetter]
      · -- a = 3: same as a = 1!
        rw [b5_block_boundary_iff]
        rcases exists_block_decomp q with ⟨p, o, ho, hq, hb, _, _⟩
        have hlen := (fB5_length_bounds (b5 p)).2
        have ho_eq : o = 1 := by
          by_contra hne
          have ho0 : o = 0 := by omega
          subst ho0
          have hbd := fB5_getElem_zero_boundary (b5 p)
          rw [← hb, ha] at hbd; exact absurd hbd (by decide)
        refine ⟨p + 1, ?_⟩
        rw [blockStart_succ]; simp [sOf]; omega
      · simp [sOf, ha, isB5BoundaryLetter]
  -- 2. q + u.length - (pOf u).length is a block boundary!
  have hb2 : ∃ p₂, q + u.length - (pOf u).length = blockStart p₂ := by
    rw [← b5_block_boundary_iff]
    have hne : u ≠ [] := by intro h; subst h; simp at hu3
    have hlen_pos : u.length - 1 < u.length := by omega
    have hlast_eq : u.getLast? = some (u[u.length - 1]'hlen_pos) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_eq_getElem hlen_pos]
    have hbl : b5 (q + (u.length - 1)) = u[u.length - 1]'hlen_pos := hocc (u.length - 1) hlen_pos
    generalize hlast_def : u[u.length - 1]'hlen_pos = last at hlast_eq hbl
    unfold pOf; rw [hlast_eq]
    rcases last with ⟨vl, hvl⟩
    interval_cases vl
    · -- last = 0
      have h0 : (⟨0, hvl⟩ : Fin 5) = 0 := rfl
      rw [h0] at hbl ⊢
      change isB5BoundaryLetter (b5 (q + u.length - ([0] : List (Fin 5)).length)) = true
      have hidx : q + u.length - ([0] : List (Fin 5)).length = q + (u.length - 1) := by simp; omega
      rw [hidx, hbl]; decide
    · -- last = 1
      have h1 : (⟨1, hvl⟩ : Fin 5) = 1 := rfl
      rw [h1] at hbl ⊢
      rw [b5_block_boundary_iff]
      rcases exists_block_decomp (q + (u.length - 1)) with ⟨p, o, ho, hq, hb, _, _⟩
      have hlen := (fB5_length_bounds (b5 p)).2
      have ho_eq : o = 1 := by
        by_contra hne'
        have ho0 : o = 0 := by omega
        subst ho0
        have hbd := fB5_getElem_zero_boundary (b5 p)
        rw [← hb, hbl] at hbd; exact absurd hbd (by decide)
      refine ⟨p + 1, ?_⟩
      rw [blockStart_succ]; simp; omega
    · -- last = 2
      have h2 : (⟨2, hvl⟩ : Fin 5) = 2 := rfl
      rw [h2] at hbl ⊢
      change isB5BoundaryLetter (b5 (q + u.length - ([2] : List (Fin 5)).length)) = true
      have hidx : q + u.length - ([2] : List (Fin 5)).length = q + (u.length - 1) := by simp; omega
      rw [hidx, hbl]; decide
    · -- last = 3
      have h3 : (⟨3, hvl⟩ : Fin 5) = 3 := rfl
      rw [h3] at hbl ⊢
      rw [b5_block_boundary_iff]
      rcases exists_block_decomp (q + (u.length - 1)) with ⟨p, o, ho, hq, hb, _, _⟩
      have hlen := (fB5_length_bounds (b5 p)).2
      have ho_eq : o = 1 := by
        by_contra hne'
        have ho0 : o = 0 := by omega
        subst ho0
        have hbd := fB5_getElem_zero_boundary (b5 p)
        rw [← hb, hbl] at hbd; exact absurd hbd (by decide)
      refine ⟨p + 1, ?_⟩
      rw [blockStart_succ]; simp; omega
    · -- last = 4
      rw [b5_block_boundary_iff]
      rcases exists_block_decomp (q + (u.length - 1)) with ⟨p, o, ho, hq, hb, _, _⟩
      have hbp : b5 p = 2 := fB5_eq_two_of_elem_four ho (hb.symm.trans hbl)
      have ho0 : o = 0 := by rw [hbp] at ho; simp [fB5] at ho; omega
      refine ⟨p + 1, ?_⟩
      rw [blockStart_succ, hbp]; simp [fB5]; omega
  rcases hb1 with ⟨p₁, hp₁⟩
  rcases hb2 with ⟨p₂, hp₂⟩
  have hbl_lt : blockStart p₁ < blockStart p₂ := by omega
  have hp_lt : p₁ < p₂ := by
    by_contra hge
    have hle := blockStart_strictMono.monotone (Nat.le_of_not_lt hge)
    omega
  let u' := List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val))
  have hmid_eq : List.ofFn (fun i : Fin (blockStart p₂ - blockStart p₁) => b5 (blockStart p₁ + i.val)) =
      applyMorph fB5 u' := b5_slice_eq_applyMorph (le_of_lt hp_lt)
  have hu_eq : u = sOf u ++ applyMorph fB5 u' ++ pOf u := by
    rw [← hmid_eq]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn]; omega
    · intro i hi1 hi2
      by_cases h1 : i < (sOf u).length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
        have hi0 : i = 0 := by omega
        subst hi0
        cases u with
        | nil => simp at hu3
        | cons a t => fin_cases a <;> simp [sOf] at h1 ⊢
      · by_cases h2 : i < (sOf u).length + (blockStart p₂ - blockStart p₁)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_ofFn]
          have hidx : blockStart p₁ + (i - (sOf u).length) = q + i := by omega
          rw [hidx]; exact (hocc i hi1).symm
        · rw [List.getElem_append_right (by simp; omega)]
          have hi_last : i = u.length - 1 := by omega
          have hlen_pos : u.length - 1 < u.length := by omega
          have hlast_eq : u.getLast? = some (u[u.length - 1]'hlen_pos) := by
            rw [List.getLast?_eq_getElem?]
            simp [List.getElem?_eq_getElem hlen_pos]
          have hsub : i - (sOf u ++ List.ofFn (fun i : Fin (blockStart p₂ - blockStart p₁) =>
              b5 (blockStart p₁ + i.val))).length = 0 := by simp; omega
          simp only [hsub, pOf, hlast_eq]
          subst hi_last
          exact getElem_pOf_zero (u[u.length - 1]'hlen_pos) _
  have hshrink : 6 ≤ u.length → u'.length < u.length := by
    intro h6
    by_cases h3 : 3 ≤ u'.length
    · have hfac : IsFactorInf u' b5 := ⟨p₁, fun j hj => by simp [u']⟩
      have hval : ValidB5 u' := validB5_of_isFactorInf_b5 hfac
      have hexp := fB5_strictly_expanding_on_validB5 hval h3
      have hlen_u := congrArg List.length hu_eq
      simp only [List.length_append] at hlen_u
      omega
    · omega
  exact ⟨p₁, p₂, u', hp_lt, hp₁, hp₂, by simp [u'], fun j hj => by simp [u'], hu_eq, hshrink⟩

end XYXAvoid

