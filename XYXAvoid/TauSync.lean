/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.B5Sync
public import XYXAvoid.CertTauSync

public import Mathlib.Tactic.Choose

@[expose] public section

namespace XYXAvoid

/-!
# `τ`-Block Synchronization, Short 4-Colouring (Case 0), and Short `TT 3`/`TT 4` Completeness

This module proves unconditionally in Lean 4's pure kernel (`0 sorry`, `0 native_decide`):
1. Exact `tauStart` block decomposition of `U = applyMorphInf tau tau_nonempty b5` and
   universal factor cover `tau_factor_in_block` over `genFacsB5 L`.
2. **Exact `τ`-Synchronization (`tau_sync_factor`)**: every factor `u` of `U` with `16 ≤ |u|`
   has a unique deterministic triple `(s, X, p)` (`(s, p) ∈ typesTau`, `3 ≤ |X|`,
   `u = s ++ applyMorph tau X ++ p`) aligned at exact `tauStart` block boundaries in every
   occurrence of `u` in `U`.
3. Modular `τ`-block context desubstitution steps (`tau_dec_step`, `tau_lcov_step`, `tau_rcov_step`).
4. **Cert B3 → Case 0 (`no_tt5_5short`)**: 4-colouring of the short (`< 16`) `xyx` graph of `U`
   rules out any 5-short occurrence of `TT 5` in `U`, and proves completeness of `tt3List` (496)
   and `tt4List` (158).
-/

/-! ### Section 1: `tauStart` Block Boundaries and `tau_factor_in_block` -/

/-- Block-boundary position `tauStart p = |tau(b5[0..p))|` in `U = tau(b5)`. -/
def tauStart (p : ℕ) : ℕ :=
  (applyMorph tau (prefixOf b5 p)).length

@[simp] theorem tauStart_zero : tauStart 0 = 0 := rfl

theorem tauStart_succ (p : ℕ) :
    tauStart (p + 1) = tauStart p + (tau (b5 p)).length := by
  simp [tauStart, prefixOf_succ, applyMorph_append]

theorem tauStart_strictMono : StrictMono tauStart := by
  refine strictMono_nat_of_lt_succ fun p => ?_
  rw [tauStart_succ]
  have h1 := (tau_image_length_bounds (b5 p)).1
  omega

theorem U_prefix_tauStart (p : ℕ) :
    prefixOf U (tauStart p) = applyMorph tau (prefixOf b5 p) := by
  unfold U tauStart
  exact applyMorphInf_prefix_eq tau tau_nonempty b5 p

theorem U_slice_eq_applyMorph {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂) :
    List.ofFn (fun i : Fin (tauStart p₂ - tauStart p₁) => U (tauStart p₁ + i.val)) =
      applyMorph tau (List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val))) := by
  have h1 : prefixOf U (tauStart p₂) =
      prefixOf U (tauStart p₁) ++
        List.ofFn (fun i : Fin (tauStart p₂ - tauStart p₁) => U (tauStart p₁ + i.val)) := by
    have hle' : tauStart p₁ ≤ tauStart p₂ := tauStart_strictMono.monotone hle
    have hadd := prefixOf_add U (tauStart p₁) (tauStart p₂ - tauStart p₁)
    rwa [Nat.add_sub_cancel' hle'] at hadd
  have h2 : prefixOf b5 p₂ = prefixOf b5 p₁ ++ List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val)) := by
    have hadd := prefixOf_add b5 p₁ (p₂ - p₁)
    rwa [Nat.add_sub_cancel' hle] at hadd
  rw [U_prefix_tauStart p₂, U_prefix_tauStart p₁, h2, applyMorph_append] at h1
  exact List.append_cancel_left h1.symm

theorem exists_tau_block_decomp (q : ℕ) :
    ∃ p o : ℕ, o < (tau (b5 p)).length ∧ q = tauStart p + o := by
  have hex : ∃ p : ℕ, tauStart p ≤ q ∧ q < tauStart (p + 1) := by
    induction q with
    | zero => refine ⟨0, by simp, ?_⟩; rw [tauStart_succ]; have := (tau_image_length_bounds (b5 0)).1; omega
    | succ q ih =>
      rcases ih with ⟨p, hle, hlt⟩
      by_cases hnext : q + 1 < tauStart (p + 1)
      · exact ⟨p, by omega, hnext⟩
      · have heq : q + 1 = tauStart (p + 1) := by omega
        refine ⟨p + 1, by omega, ?_⟩
        rw [heq, tauStart_succ (p + 1)]
        have := (tau_image_length_bounds (b5 (p + 1))).1; omega
  rcases hex with ⟨p, hle, hlt⟩
  have hsucc := tauStart_succ p
  exact ⟨p, q - tauStart p, by omega, by omega⟩

theorem applyMorph_tau_length_le (w : List (Fin 5)) :
    (applyMorph tau w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have h4 := (tau_image_length_bounds a).2
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    omega

/-- Every factor `u` of `U` of length `≤ L` (`1 ≤ L`) occurring at `q = tauStart p + o`
(`o < |tau (b5 p)|`) occurs at offset `o` inside `applyMorph tau v` where `v = b5[p..p+L) ∈ genFacsB5 L`. -/
theorem tau_factor_in_block {u : List Bool} {q L : ℕ} (hL : 1 ≤ L) (hu : u.length ≤ L)
    (hocc : ∀ j (hj : j < u.length), U (q + j) = u[j]) :
    ∃ p o : ℕ, ∃ v : List (Fin 5),
      v ∈ genFacsB5 L ∧
      v = List.ofFn (fun i : Fin L => b5 (p + i.val)) ∧
      o < (tau (b5 p)).length ∧
      q = tauStart p + o ∧
      o + u.length ≤ (applyMorph tau v).length ∧
      ((applyMorph tau v).drop o).take u.length = u := by
  rcases exists_tau_block_decomp q with ⟨p, o, ho, hq⟩
  let v := List.ofFn (fun i : Fin L => b5 (p + i.val))
  have hv_fac : IsFactorInf v b5 := ⟨p, fun j hj => by simp [v]⟩
  have hv_mem : v ∈ genFacsB5 L := by
    have h := genFacsB5_complete hv_fac
    simpa [v] using h
  have hslice := U_slice_eq_applyMorph (p₁ := p) (p₂ := p + L) (by omega)
  have hv_eq : List.ofFn (fun i : Fin (p + L - p) => b5 (p + i.val)) = v := by
    apply List.ext_getElem <;> simp [v]
  rw [hv_eq] at hslice
  have hlen_v : o + L ≤ (applyMorph tau v).length := by
    have hv_cons : v = b5 p :: List.ofFn (fun i : Fin (L - 1) => b5 (p + 1 + i.val)) := by
      apply List.ext_getElem
      · simp [v]; omega
      · intro i hi1 hi2
        cases i with
        | zero => simp [v]
        | succ i' =>
          simp only [v, List.getElem_ofFn, List.getElem_cons_succ]
          congr 1; omega
    rw [hv_cons, applyMorph_cons, List.length_append]
    have htail := applyMorph_length_ge tau tau_nonempty (List.ofFn (fun i : Fin (L - 1) => b5 (p + 1 + i.val)))
    simp only [List.length_ofFn] at htail
    omega
  refine ⟨p, o, v, hv_mem, rfl, ho, hq, by omega, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_drop, ← hslice, List.getElem_ofFn]
    have hidx : tauStart p + (o + j) = q + j := by omega
    rw [hidx]; exact hocc j hj2

/-! ### Section 2: `tauCuts` Soundness and Exact `τ`-Synchronization (`tau_sync_factor`) -/

private theorem tauCutsAux_mem (v : List (Fin 5)) :
    ∀ (acc k : ℕ), k ∈ tauCutsAux acc v ↔ ∃ r ≤ v.length, k = acc + (applyMorph tau (v.take r)).length := by
  induction v with
  | nil =>
    intro acc k
    simp [tauCutsAux]
  | cons a rest ih =>
    intro acc k
    unfold tauCutsAux
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r, hr, hkeq⟩)
      · exact ⟨0, by simp, by simp⟩
      · refine ⟨r + 1, by simp; omega, ?_⟩
        rw [hkeq, List.take_succ_cons, applyMorph_cons, List.length_append, tauC_eq_tau]
        omega
    · rintro ⟨r, hr, hkeq⟩
      cases r with
      | zero => left; simpa using hkeq
      | succ r' =>
        right
        refine ⟨r', by simp at hr; omega, ?_⟩
        rw [hkeq, List.take_succ_cons, applyMorph_cons, List.length_append, tauC_eq_tau]
        omega

theorem tauCuts_mem_iff (v : List (Fin 5)) (k : ℕ) :
    k ∈ tauCuts v ↔ ∃ r ≤ v.length, k = (applyMorph tau (v.take r)).length := by
  simpa [tauCuts] using tauCutsAux_mem v 0 k

theorem tauStart_of_tauCuts {p L k : ℕ}
    (hk : k ∈ tauCuts (List.ofFn (fun i : Fin L => b5 (p + i.val)))) :
    ∃ r ≤ L, tauStart p + k = tauStart (p + r) := by
  rcases (tauCuts_mem_iff _ k).mp hk with ⟨r, hr, rfl⟩
  simp only [List.length_ofFn] at hr
  refine ⟨r, hr, ?_⟩
  have htake : (List.ofFn (fun i : Fin L => b5 (p + i.val))).take r =
      List.ofFn (fun i : Fin r => b5 (p + i.val)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2; simp
  rw [htake]
  have hpref : prefixOf b5 (p + r) = prefixOf b5 p ++ List.ofFn (fun i : Fin r => b5 (p + i.val)) :=
    prefixOf_add b5 p r
  unfold tauStart
  rw [hpref, applyMorph_append, List.length_append]

/-- Deterministic left `τ`-trim `sTau u` of a long word (`|u| ≥ 16`), read from `syncTree`. -/
def sTau (u : List Bool) : List Bool :=
  match syncTree.lookup (packBin (u.take 12)) with
  | some (al, _) => u.take al
  | none => []

/-- Deterministic right `τ`-trim `pTau u` of a long word (`|u| ≥ 16`), read from `syncTree`. -/
def pTau (u : List Bool) : List Bool :=
  match syncTree.lookup (packBin (u.drop (u.length - 12))) with
  | some (_, be) => u.drop (u.length - be)
  | none => []

private theorem sync_window_spec {win : List Bool} {q : ℕ} (hlen : win.length = 12)
    (hocc : ∀ j (hj : j < win.length), U (q + j) = win[j]) :
    ∃ al be : ℕ,
      syncTree.lookup (packBin win) = some (al, be) ∧
      al ≤ 3 ∧ be ≤ 3 ∧
      win.take al ∈ sListTau ∧
      win.drop (12 - be) ∈ pListTau ∧
      (∃ p₁ : ℕ, q + al = tauStart p₁) ∧
      (∃ p₂ : ℕ, q + (12 - be) = tauStart p₂) := by
  rcases tau_factor_in_block (L := 13) (by omega) (by omega) hocc with
    ⟨p, o, v, hv_mem, hv_eq, ho, hq, _, hwin_eq⟩
  have hchk := (List.all_eq_true.mp tauSync_ok) v hv_mem
  have hv_ne : v ≠ [] := by rw [hv_eq]; simp
  cases hv_cons : v with
  | nil => exact absurd hv_cons hv_ne
  | cons a0 vrest =>
    have ha0 : a0 = b5 p := by
      have h0 := congrArg (fun l => l[0]?) (hv_cons.symm.trans hv_eq)
      simpa using h0
    rw [hv_cons] at hchk
    simp only [List.all_eq_true] at hchk
    have ho_mem : o ∈ List.range (tauC a0).length := by
      rw [List.mem_range, tauC_eq_tau, ha0]; exact ho
    have hstep := hchk o ho_mem
    have hwin_eq' : ((applyC tauC (a0 :: vrest)).drop o).take 12 = win := by
      rw [applyC_eq_applyMorph, tauC_eq_tau, ← hv_cons, ← hlen]; exact hwin_eq
    simp only [hwin_eq', hlen, beq_self_eq_true, Bool.true_and] at hstep
    cases hlu : syncTree.lookup (packBin win) with
    | none => rw [hlu] at hstep; cases hstep
    | some pair =>
      rcases pair with ⟨al, be⟩
      rw [hlu] at hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hstep
      rcases hstep with ⟨⟨⟨⟨⟨hal, hbe⟩, hc1⟩, hc2⟩, hs⟩, hp⟩
      rw [← hv_cons, hv_eq] at hc1 hc2
      rcases tauStart_of_tauCuts hc1 with ⟨r1, _, hr1⟩
      rcases tauStart_of_tauCuts hc2 with ⟨r2, _, hr2⟩
      exact ⟨al, be, rfl, hal, hbe, hs, hp, ⟨p + r1, by omega⟩, ⟨p + r2, by omega⟩⟩

/-- **Exact `τ`-Synchronization Theorem (`tau_sync_factor`)**:
Every factor `u` of `U` with `16 ≤ u.length` occurring at `q` has deterministic trims
`(sTau u, pTau u) ∈ typesTau` and unique core `X` (`3 ≤ X.length`, independent of `q`)
aligned at exact `tauStart` block boundaries `q + (sTau u).length = tauStart p₁` and
`q + u.length - (pTau u).length = tauStart p₂`. -/
theorem tau_sync_factor {u : List Bool} (hu16 : 16 ≤ u.length)
    {q : ℕ} (hocc : ∀ j (hj : j < u.length), U (q + j) = u[j]) :
    ∃ p₁ p₂ : ℕ, ∃ X : List (Fin 5),
      (sTau u, pTau u) ∈ typesTau ∧
      (sTau u).length ≤ 3 ∧ (pTau u).length ≤ 3 ∧
      p₁ + 3 ≤ p₂ ∧
      q + (sTau u).length = tauStart p₁ ∧
      q + u.length - (pTau u).length = tauStart p₂ ∧
      X.length = p₂ - p₁ ∧
      (∀ j (hj : j < X.length), b5 (p₁ + j) = X[j]) ∧
      u = sTau u ++ applyMorph tau X ++ pTau u := by
  let winL := u.take 12
  let winR := u.drop (u.length - 12)
  have hwinL_len : winL.length = 12 := by simp [winL]; omega
  have hwinR_len : winR.length = 12 := by simp [winR]; omega
  have hoccL : ∀ j (hj : j < winL.length), U (q + j) = winL[j] := fun j hj => by
    simp only [winL, List.getElem_take]; exact hocc j (by omega)
  have hoccR : ∀ j (hj : j < winR.length), U (q + (u.length - 12) + j) = winR[j] := fun j hj => by
    simp only [winR, List.getElem_drop]
    have hidx : q + (u.length - 12) + j = q + (u.length - 12 + j) := by omega
    rw [hidx]; exact hocc _ (by omega)
  rcases sync_window_spec hwinL_len hoccL with ⟨al, beL, hluL, hal3, _, hs_mem, _, ⟨p₁, hp₁⟩, _⟩
  rcases sync_window_spec hwinR_len hoccR with ⟨alR, be, hluR, _, hbe3, _, hp_mem, _, ⟨p₂, hp₂⟩⟩
  have hsTau_eq : sTau u = u.take al := by unfold sTau; change match syncTree.lookup (packBin winL) with | _ => _ = _; rw [hluL]
  have hpTau_eq : pTau u = u.drop (u.length - be) := by
    unfold pTau; change match syncTree.lookup (packBin winR) with | _ => _ = _; rw [hluR]
  have hs_eq : winL.take al = sTau u := by
    rw [hsTau_eq]; simp only [winL, List.take_take, Nat.min_eq_left (by omega : al ≤ 12)]
  have hp_eq : winR.drop (12 - be) = pTau u := by
    rw [hpTau_eq]; simp only [winR, List.drop_drop]
    congr 1; omega
  have htp_mem : (sTau u, pTau u) ∈ typesTau := by
    unfold typesTau
    rw [List.mem_flatMap]
    exact ⟨sTau u, by rwa [← hs_eq], List.mem_map.mpr ⟨pTau u, by rwa [← hp_eq], rfl⟩⟩
  have hslen : (sTau u).length = al := by rw [hsTau_eq, List.length_take]; omega
  have hplen : (pTau u).length = be := by rw [hpTau_eq, List.length_drop]; omega
  have hp₂' : q + u.length - be = tauStart p₂ := by omega
  have hbl_diff : 10 ≤ tauStart p₂ - tauStart p₁ := by omega
  have hp12_le : p₁ ≤ p₂ := by
    by_contra hgt
    have := tauStart_strictMono (Nat.lt_of_not_ge hgt); omega
  let X := List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val))
  have hslice := U_slice_eq_applyMorph hp12_le
  have hX_len_tau : (applyMorph tau X).length = tauStart p₂ - tauStart p₁ := by
    rw [← hslice]; simp
  have hX_ge3 : 3 ≤ X.length := by
    have h4 := applyMorph_tau_length_le X
    rw [hX_len_tau] at h4; omega
  have hu_eq : u = sTau u ++ applyMorph tau X ++ pTau u := by
    rw [← hslice]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, hslen, hplen]; omega
    · intro i hi1 hi2
      by_cases h1 : i < (sTau u).length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
        simp only [hsTau_eq, List.getElem_take]
      · by_cases h2 : i < (sTau u).length + (tauStart p₂ - tauStart p₁)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_ofFn]
          have hidx : tauStart p₁ + (i - (sTau u).length) = q + i := by omega
          rw [hidx]; exact (hocc i hi1).symm
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [hpTau_eq, List.getElem_drop]
          congr 1; simp only [List.length_append, List.length_ofFn, hslen]; omega
  refine ⟨p₁, p₂, X, htp_mem, by omega, by omega, by simp [X] at hX_ge3; omega,
    by omega, by omega, by simp [X], fun j hj => by simp [X], hu_eq⟩

/-- Uniqueness of the `τ`-synchronized core `X`: any two occurrences of the same long word `u`
(`16 ≤ |u|`) yield the exact same `b5`-core `X`! -/
theorem tau_sync_core_unique {s p : List Bool} {X₁ X₂ : List (Fin 5)}
    (h1 : IsFactorInf X₁ b5) (h2 : IsFactorInf X₂ b5)
    (heq : s ++ applyMorph tau X₁ ++ p = s ++ applyMorph tau X₂ ++ p) : X₁ = X₂ := by
  have hmid := List.append_cancel_left (List.append_cancel_right heq)
  exact applyMorph_tau_injective_on_b5_factors h1 h2 hmid

/-! ### Section 3: Modular `τ`-Block Desubstitution Steps -/

/-- Exact `tauDec` step for a binary bridge `mid` occupying `[tauStart p₁, tauStart p₂)`. -/
theorem tau_dec_step {mid : List Bool} {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂)
    (hlen : tauStart p₁ + mid.length = tauStart p₂)
    (hocc : ∀ j (hj : j < mid.length), U (tauStart p₁ + j) = mid[j]) :
    let c := List.ofFn (fun i : Fin (p₂ - p₁) => b5 (p₁ + i.val))
    c ∈ tauDec mid ∧ c.length = p₂ - p₁ ∧
      (∀ j (hj : j < c.length), b5 (p₁ + j) = c[j]) := by
  intro c
  have hslice := U_slice_eq_applyMorph hle
  have hmid_eq : mid = applyMorph tau c := by
    rw [← hslice]
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_ofFn]; exact (hocc j hj1).symm
  have hc_fac : IsFactorInf c b5 := ⟨p₁, fun j hj => by simp [c]⟩
  refine ⟨?_, by simp [c], fun j hj => by simp [c]⟩
  rw [hmid_eq]; exact tauDec_complete hc_fac

/-- Left-context `tau` cover step ending at `tauStart p₁`. -/
theorem tau_lcov_step {e : List Bool} {p₁ q₀ : ℕ}
    (hend : q₀ + e.length = tauStart p₁)
    (hocc : ∀ j (hj : j < e.length), U (q₀ + j) = e[j]) :
    ∃ l ∈ tauLcov e, l.length ≤ p₁ ∧
      ∀ j (hj : j < l.length), b5 (p₁ - l.length + j) = l[j] := by
  have hsuf : e <:+ applyMorph tau (prefixOf b5 p₁) := by
    rw [← U_prefix_tauStart p₁]
    refine ⟨prefixOf U q₀, ?_⟩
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
  have hcov := lcovAux_complete tau tau_nonempty e.length e (prefixOf b5 p₁) []
    (le_refl _) hsuf (by simpa using hpref_fac)
  rcases hcov with ⟨l, hl_suf, hl_mem⟩
  rcases hl_suf with ⟨pre, hpre⟩
  have hlen_eq := congrArg List.length hpre
  simp only [List.length_append, prefixOf_length] at hlen_eq
  refine ⟨l, ?_, by omega, fun j hj => ?_⟩
  · unfold tauLcov; rw [tauC_eq_tau]; simpa using hl_mem
  · have hget : (prefixOf b5 p₁)[pre.length + j]'(by simp; omega) = b5 (pre.length + j) :=
      prefixOf_getElem b5 p₁ _ (by simp; omega)
    rw [getElem_eq_of_eq hpre.symm, List.getElem_append_right (by omega)] at hget
    have hsub : p₁ - l.length = pre.length := by omega
    rw [hsub]; simpa [Nat.add_sub_cancel_left] using hget.symm

/-- Right-context `tau` cover step starting at `tauStart p₂`. -/
theorem tau_rcov_step {e : List Bool} {p₂ : ℕ}
    (hocc : ∀ j (hj : j < e.length), U (tauStart p₂ + j) = e[j]) :
    ∃ r ∈ tauRcov e, ∀ j (hj : j < r.length), b5 (p₂ + j) = r[j] := by
  let u := List.ofFn (fun i : Fin e.length => b5 (p₂ + i.val))
  have hle_u : e.length ≤ (applyMorph tau u).length := by
    have := applyMorph_length_ge tau tau_nonempty u; simpa [u] using this
  have hslice := U_slice_eq_applyMorph (p₁ := p₂) (p₂ := p₂ + e.length) (by omega)
  have hu_eq : List.ofFn (fun i : Fin (p₂ + e.length - p₂) => b5 (p₂ + i.val)) = u := by
    apply List.ext_getElem <;> simp [u]
  rw [hu_eq] at hslice
  have hpref : e <+: applyMorph tau u := by
    refine ⟨(applyMorph tau u).drop e.length, ?_⟩
    have htake : (applyMorph tau u).take e.length = e := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, ← hslice, List.getElem_ofFn]
        exact hocc j hj2
    conv_lhs => lhs; rw [← htake]
    exact List.take_append_drop _ _
  have hu_fac : IsFactorInf u b5 := ⟨p₂, fun j hj => by simp [u]⟩
  have hcov := rcovAux_complete tau tau_nonempty e.length e u [] (le_refl _) hpref (by simpa using hu_fac)
  rcases hcov with ⟨r, hr_pref, hr_mem⟩
  rcases hr_pref with ⟨suf, hsuf⟩
  refine ⟨r, ?_, fun j hj => ?_⟩
  · unfold tauRcov; rw [tauC_eq_tau]; simpa using hr_mem
  · have hj_u : j < u.length := by
      have := congrArg List.length hsuf; simp at this; omega
    have hget : u[j]'hj_u = b5 (p₂ + j) := by simp [u]
    rw [getElem_eq_of_eq hsuf.symm, List.getElem_append_left hj] at hget
    exact hget.symm

/-! ### Section 4: Bit-Packed `sweepShortAtO` Soundness, Case 0 (4-Colouring), and `tt3List`/`tt4List` -/

private theorem listBoolToBitsAux_testBit (w : List Bool) :
    ∀ (acc j : ℕ),
      (listBoolToBitsAux acc w).testBit j =
        if h : j < w.length then w[w.length - 1 - j]'(by omega)
        else acc.testBit (j - w.length) := by
  induction w with
  | nil => intro acc j; simp [listBoolToBitsAux]
  | cons b rest ih =>
    intro acc j
    unfold listBoolToBitsAux
    rw [ih]
    by_cases hj : j < rest.length
    · have hj2 : j ≤ rest.length := by omega
      simp only [hj, ↓reduceDIte, List.length_cons, Nat.lt_succ_iff, hj2]
      have hidx : rest.length + 1 - 1 - j = (rest.length - 1 - j) + 1 := by omega
      rw [getElem_idx_eq hidx]; rfl
    · by_cases hjeq : j = rest.length
      · subst hjeq
        simp only [lt_irrefl, ↓reduceDIte, List.length_cons, Nat.lt_add_one, Nat.sub_self,
          Nat.add_sub_cancel, List.getElem_cons_zero]
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
        cases b <;> simp
      · have hj1 : ¬ (j ≤ rest.length) := by omega
        simp only [hj, ↓reduceDIte, List.length_cons, Nat.lt_succ_iff, hj1, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
        have hpos : 1 ≤ j - rest.length := by omega
        have hsub : j - rest.length - 1 = j - (rest.length + 1) := by omega
        have hbit : (if b then 1 else 0).testBit (j - rest.length) = false := by
          cases b
          · simp
          · exact testBit_lt_pow_false (k := 1) (by decide) hpos
        simp [hpos, hsub, hbit]

theorem listBoolToBits_testBit (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (listBoolToBits w).testBit j = w[w.length - 1 - j]'(by omega) := by
  unfold listBoolToBits
  rw [listBoolToBitsAux_testBit]
  simp [hj]

theorem packBin_eq_packBinBits (w : List Bool) {p len : ℕ} (hle : p + len ≤ w.length) :
    packBin ((w.drop p).take len) =
      packBinBits (sliceBits (listBoolToBits w) (w.length - p - len) len) len := by
  have h1 : ∀ (u : List Bool), packBin u = packBinBits (listBoolToBits u) u.length := by
    have haux : ∀ (v : List Bool) (b : Bool) (acc : ℕ),
        listBoolToBitsAux acc (v ++ [b]) = ((listBoolToBitsAux acc v) <<< 1) ||| (if b then 1 else 0) := by
      intro v b
      induction v with
      | nil => intro acc; rfl
      | cons c t iht => intro acc; simp [listBoolToBitsAux, iht]
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u' b ih =>
      have hl : listBoolToBits (u' ++ [b]) = (listBoolToBits u' <<< 1) ||| (if b then 1 else 0) :=
        haux u' b 0
      rw [packBin_append_singleton, ih, hl]
      unfold packBinBits
      simp only [List.length_append, List.length_singleton]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have h1le : 1 ≤ i := by omega
        have hlt_iff : (u'.length ≤ i - 1) ↔ (u'.length < i) := by omega
        have hsub : i - 1 - u'.length = i - (u'.length + 1) := by omega
        have hb0 : (if b then 1 else 0).testBit i = false := by
          cases b
          · simp
          · exact testBit_lt_pow_false (k := 1) (by decide) h1le
        simp [h1le, hb0, hlt_iff, hsub]
  rw [h1]
  have hlen_sub : ((w.drop p).take len).length = len := by simp; omega
  rw [hlen_sub]
  congr 1
  apply Nat.eq_of_testBit_eq; intro j
  unfold sliceBits
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < len
  · rw [listBoolToBits_testBit _ (by simp; omega)]
    rw [listBoolToBits_testBit w (by omega)]
    simp only [hj, decide_true, Bool.true_and, List.getElem_take, List.getElem_drop]
    congr 1; simp only [List.length_take, List.length_drop]; omega
  · have hlt : listBoolToBits ((w.drop p).take len) < 2 ^ len := by
      have : ∀ (u : List Bool) (acc k : ℕ), acc < 2 ^ k → listBoolToBitsAux acc u < 2 ^ (k + u.length) := by
        intro u; induction u with
        | nil => intro acc k h; simpa [listBoolToBitsAux] using h
        | cons b t iht =>
          intro acc k h
          have hd : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
          have hrec := iht _ (k + 1) (shift_or_lt h hd)
          have hring : k + 1 + t.length = k + (b :: t).length := by simp; omega
          rw [hring] at hrec; exact hrec
      have := this ((w.drop p).take len) 0 0 (by decide)
      simpa [listBoolToBits, hlen_sub] using this
    rw [testBit_lt_pow_false hlt (by omega)]
    simp [hj]

private theorem sweepShortAtO_sound (bits wlen o : Nat) (colTree : NatBST Nat)
    (shortAdjTree : NatBST (List Nat)) {la lb : Nat}
    (ha1 : 1 ≤ la) (ha15 : la ≤ 15) (hb1 : 1 ≤ lb) (hb15 : lb ≤ 15)
    (hfit : o + 2 * la + lb ≤ wlen)
    (hsw : sweepShortAtO bits wlen o colTree shortAdjTree = true)
    (hu : sliceBits bits (wlen - o - 2 * la - lb + la + lb) la =
          sliceBits bits (wlen - o - 2 * la - lb) la) :
    ∃ ca cb,
      colTree.lookup (packBinBits (sliceBits bits (wlen - o - 2 * la - lb + la + lb) la) la) = some ca ∧
      colTree.lookup (packBinBits (sliceBits bits (wlen - o - 2 * la - lb + la) lb) lb) = some cb ∧
      ca < 4 ∧ cb < 4 ∧ ca ≠ cb ∧
      hasAdjEdge shortAdjTree
        (packBinBits (sliceBits bits (wlen - o - 2 * la - lb + la + lb) la) la)
        (packBinBits (sliceBits bits (wlen - o - 2 * la - lb + la) lb) lb) = true := by
  unfold sweepShortAtO at hsw
  have h1 := (List.all_eq_true.mp hsw) (la - 1) (List.mem_range.mpr (by omega))
  have h2 := (List.all_eq_true.mp h1) (lb - 1) (List.mem_range.mpr (by omega))
  have hla : la - 1 + 1 = la := by omega
  have hlb : lb - 1 + 1 = lb := by omega
  simp only [hla, hlb, hfit, ↓reduceIte, hu, beq_self_eq_true] at h2
  rw [hu]
  cases hc1 : colTree.lookup (packBinBits (sliceBits bits (wlen - o - 2 * la - lb) la) la) with
  | none => rw [hc1] at h2; cases h2
  | some ca =>
    cases hc2 : colTree.lookup (packBinBits (sliceBits bits (wlen - o - 2 * la - lb + la) lb) lb) with
    | none => rw [hc1, hc2] at h2; cases h2
    | some cb =>
      rw [hc1, hc2] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2
      exact ⟨ca, cb, rfl, rfl, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

private theorem short4Col_all_ok :
    checkShort4ColSlice colTree shortAdjTree (genFacsB5 45) = true := by
  have h45 : facs45B5 = genFacsB5 45 := beq_iff_eq.mp facs45B5_eq
  rw [← h45]
  have hsplit : facs45B5 =
      facs45B5.take 60 ++ ((facs45B5.drop 60).take 60 ++ facs45B5.drop 120) := by
    have h1 := (List.take_append_drop 60 (facs45B5.drop 60)).symm
    rw [List.drop_drop] at h1
    have h120 : 60 + 60 = 120 := rfl
    rw [h120] at h1
    rw [← h1, List.take_append_drop]
  unfold checkShort4ColSlice
  rw [hsplit, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨short4Col_p0_ok, short4Col_p1_ok, short4Col_p2_ok⟩

/-- **Short `xyx` Edge Soundness (Cert B3)**:
For any non-empty short binary words `a, b` (`1 ≤ |a|, |b| ≤ 15`) with `a ++ b ++ a` occurring in `U`,
`colTree` assigns distinct colours `< 4` to `a` and `b` AND `shortAdjTree` contains the edge `a → b`. -/
theorem short_xyx_col_and_edge {a b : List Bool}
    (ha1 : 1 ≤ a.length) (ha15 : a.length ≤ 15)
    (hb1 : 1 ≤ b.length) (hb15 : b.length ≤ 15)
    (hocc : IsFactorInf (a ++ b ++ a) U) :
    ∃ ca cb : Nat,
      colTree.lookup (packBin a) = some ca ∧
      colTree.lookup (packBin b) = some cb ∧
      ca < 4 ∧ cb < 4 ∧ ca ≠ cb ∧
      hasAdjEdge shortAdjTree (packBin a) (packBin b) = true := by
  rcases hocc with ⟨q, hq⟩
  have hlen45 : (a ++ b ++ a).length ≤ 45 := by simp; omega
  rcases tau_factor_in_block (L := 45) (by omega) hlen45 hq with
    ⟨p, o, v, hv_mem, hv_eq, ho_lt, _, hfit, hsub⟩
  have hsw_v := (List.all_eq_true.mp short4Col_all_ok) v hv_mem
  cases hv_cons : v with
  | nil =>
    have hlen0 := congrArg List.length hv_eq
    simp [hv_cons] at hlen0
  | cons a0 rest =>
    have ha0 : a0 = b5 p := by
      have h0 := congrArg (fun l => l[0]?) hv_eq
      simp [hv_cons] at h0
      exact h0
    rw [hv_cons] at hsw_v
    have ho_mem : o ∈ List.range (tauC a0).length := by
      rw [List.mem_range, tauC_eq_tau, ha0]; exact ho_lt
    have hsw := (List.all_eq_true.mp hsw_v) o ho_mem
    rw [← hv_cons, applyC_eq_applyMorph, tauC_eq_tau] at hsw
    set w := applyMorph tau v
    have ha1_eq : (w.drop o).take a.length = a := by
      have h1 := congrArg (List.take a.length) hsub
      simp only [List.take_take, List.append_assoc, List.take_left] at h1
      rwa [Nat.min_eq_left (by simp)] at h1
    have hb_eq : (w.drop (o + a.length)).take b.length = b := by
      have h1 := congrArg (fun l => (l.drop a.length).take b.length) hsub
      have hdrop : (((w.drop o).take (a ++ b ++ a).length).drop a.length).take b.length =
          (w.drop (o + a.length)).take b.length := by
        rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by simp)]
      rw [hdrop] at h1
      simp only [List.append_assoc, List.drop_left, List.take_left] at h1
      exact h1
    have ha2_eq : (w.drop (o + a.length + b.length)).take a.length = a := by
      have h1 := congrArg (fun l => (l.drop (a.length + b.length)).take a.length) hsub
      have hdrop : (((w.drop o).take (a ++ b ++ a).length).drop (a.length + b.length)).take a.length =
          (w.drop (o + a.length + b.length)).take a.length := by
        rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by simp; omega), Nat.add_assoc]
      rw [hdrop] at h1
      have hrew : (a ++ b ++ a).drop (a.length + b.length) = a := by
        have hlen_ab : (a ++ b).length = a.length + b.length := List.length_append
        rw [← hlen_ab, List.drop_left]
      rw [hrew, List.take_of_length_le (le_refl _)] at h1
      exact h1
    have hofit : o + 2 * a.length + b.length ≤ w.length := by simp at hfit; omega
    let ro2 := w.length - o - 2 * a.length - b.length
    have hp_a2 := packBin_eq_packBinBits w (p := o + a.length + b.length) (len := a.length) (by simp at hfit; omega)
    rw [ha2_eq] at hp_a2
    have hp_a1 := packBin_eq_packBinBits w (p := o) (len := a.length) (by simp at hfit; omega)
    rw [ha1_eq] at hp_a1
    have hp_b := packBin_eq_packBinBits w (p := o + a.length) (len := b.length) (by simp at hfit; omega)
    rw [hb_eq] at hp_b
    have hro_a2 : w.length - (o + a.length + b.length) - a.length = ro2 := by omega
    have hro_b : w.length - (o + a.length) - b.length = ro2 + a.length := by omega
    have hro_a1 : w.length - o - a.length = ro2 + a.length + b.length := by omega
    rw [hro_a2] at hp_a2
    rw [hro_b] at hp_b
    rw [hro_a1] at hp_a1
    have hu_eq : sliceBits (listBoolToBits w) (ro2 + a.length + b.length) a.length =
        sliceBits (listBoolToBits w) ro2 a.length := by
      have hpeq : packBinBits (sliceBits (listBoolToBits w) (ro2 + a.length + b.length) a.length) a.length =
          packBinBits (sliceBits (listBoolToBits w) ro2 a.length) a.length := hp_a1.symm.trans hp_a2
      unfold packBinBits at hpeq
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < a.length
      · have htb := congrArg (fun x => x.testBit i) hpeq
        have h1_lt : (1 <<< a.length).testBit i = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show a.length ≠ i by omega]
        simp only [Nat.testBit_or, h1_lt, Bool.false_or] at htb; exact htb
      · have hslice_lt : ∀ pos, sliceBits (listBoolToBits w) pos a.length < 2 ^ a.length := fun pos => by
          unfold sliceBits; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        rw [testBit_lt_pow_false (hslice_lt _) (by omega),
            testBit_lt_pow_false (hslice_lt _) (by omega)]
    have hres := sweepShortAtO_sound (listBoolToBits w) w.length o colTree shortAdjTree
      ha1 ha15 hb1 hb15 hofit hsw hu_eq
    rw [← hp_a1, ← hp_b] at hres
    exact hres

/-- **Case 0 (`no_tt5_5short`)**: No `TT 5` occurrence in `U` can have all 5 variables short (`≤ 15`). -/
theorem no_tt5_5short {h : Fin 5 → List Bool} (hne : ∀ v, h v ≠ [])
    (hadj : ∀ u v : Fin 5, u.val < v.val → IsFactorInf (h u ++ h v ++ h u) U)
    (hshort : ∀ v, (h v).length ≤ 15) : False := by
  have hcol : ∀ v : Fin 5, ∃ c : Fin 4, colTree.lookup (packBin (h v)) = some c.val := by
    intro v
    rcases (show v.val < 4 ∨ v = 4 by omega) with hlt | rfl
    · rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil (hne v)) (hshort v)
        (List.length_pos_of_ne_nil (hne 4)) (hshort 4) (hadj v 4 hlt) with ⟨ca, _, hca, _, hca4, _, _, _⟩
      exact ⟨⟨ca, hca4⟩, hca⟩
    · rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil (hne 0)) (hshort 0)
        (List.length_pos_of_ne_nil (hne 4)) (hshort 4) (hadj 0 4 (by decide)) with ⟨_, cb, _, hcb, _, hcb4, _, _⟩
      exact ⟨⟨cb, hcb4⟩, hcb⟩
  choose col hf using hcol
  have hinj : Function.Injective col := by
    intro u v huv
    by_contra hne_uv
    rcases lt_or_gt_of_ne (fun he => hne_uv (Fin.ext he)) with hlt | hgt
    · rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil (hne u)) (hshort u)
        (List.length_pos_of_ne_nil (hne v)) (hshort v) (hadj u v hlt) with ⟨ca, cb, hca, hcb, _, _, hne_c, _⟩
      rw [hf u] at hca; rw [hf v] at hcb
      exact hne_c (by have := Option.some.inj hca; have := Option.some.inj hcb; omega)
    · rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil (hne v)) (hshort v)
        (List.length_pos_of_ne_nil (hne u)) (hshort u) (hadj v u hgt) with ⟨ca, cb, hca, hcb, _, _, hne_c, _⟩
      rw [hf v] at hca; rw [hf u] at hcb
      exact hne_c (by have := Option.some.inj hca; have := Option.some.inj hcb; omega)
  have hcard := Fintype.card_le_of_injective col hinj
  simp at hcard

private theorem packTup3_inj {a1 b1 c1 a2 b2 c2 : Nat}
    (_ha1 : a1 < 2 ^ 16) (hb1 : b1 < 2 ^ 16) (hc1 : c1 < 2 ^ 16)
    (_ha2 : a2 < 2 ^ 16) (hb2 : b2 < 2 ^ 16) (hc2 : c2 < 2 ^ 16)
    (h : packTup3 a1 b1 c1 = packTup3 a2 b2 c2) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  unfold packTup3 at h
  have hrw : ∀ x y z : Nat, ((x <<< 32) ||| (y <<< 16) ||| z) = (((x <<< 16) ||| y) <<< 16) ||| z := by
    intro x y z; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    by_cases h16 : 16 ≤ i
    · by_cases h32 : 32 ≤ i
      · have h16' : 16 ≤ i - 16 := by omega
        have hsub : i - 16 - 16 = i - 32 := by omega
        simp [h16, h32, h16', hsub]
      · have h16' : ¬ (16 ≤ i - 16) := by omega
        simp [h16, h32, h16']
    · have h32 : ¬ (32 ≤ i) := by omega
      simp [h16, h32]
  rw [hrw, hrw] at h
  have h1 := shift_or_inj (s := 16) hc1 hc2 h
  have h2 := shift_or_inj (s := 16) hb1 hb2 h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

private theorem packTup4_inj {a1 b1 c1 d1 a2 b2 c2 d2 : Nat}
    (_ha1 : a1 < 2 ^ 16) (hb1 : b1 < 2 ^ 16) (hc1 : c1 < 2 ^ 16) (hd1 : d1 < 2 ^ 16)
    (_ha2 : a2 < 2 ^ 16) (hb2 : b2 < 2 ^ 16) (hc2 : c2 < 2 ^ 16) (hd2 : d2 < 2 ^ 16)
    (h : packTup4 a1 b1 c1 d1 = packTup4 a2 b2 c2 d2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  unfold packTup4 at h
  have hrw : ∀ w x y z : Nat,
      ((w <<< 48) ||| (x <<< 32) ||| (y <<< 16) ||| z) =
        (((((w <<< 16) ||| x) <<< 16) ||| y) <<< 16) ||| z := by
    intro w x y z; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    by_cases h16 : 16 ≤ i
    · by_cases h32 : 32 ≤ i
      · by_cases h48 : 48 ≤ i
        · have a1 : 16 ≤ i - 16 := by omega
          have a4 : i - 16 - 16 = i - 32 := by omega
          have a2 : 16 ≤ i - 32 := by omega
          have a3 : i - 32 - 16 = i - 48 := by omega
          simp [h16, h32, h48, a1, a4, a2, a3]
        · have a1 : 16 ≤ i - 16 := by omega
          have a4 : i - 16 - 16 = i - 32 := by omega
          have a2 : ¬ (16 ≤ i - 32) := by omega
          simp [h16, h32, h48, a1, a4, a2]
      · have a1 : ¬ (16 ≤ i - 16) := by omega
        have h48 : ¬ (48 ≤ i) := by omega
        simp [h16, h32, h48, a1]
    · have h32 : ¬ (32 ≤ i) := by omega
      have h48 : ¬ (48 ≤ i) := by omega
      simp [h16, h32, h48]
  rw [hrw, hrw] at h
  have h1 := shift_or_inj (s := 16) hd1 hd2 h
  have h2 := shift_or_inj (s := 16) hc1 hc2 h1.1
  have h3 := shift_or_inj (s := 16) hb1 hb2 h2.1
  exact ⟨h3.1, h3.2, h2.2, h1.2⟩

/-- Every short `TT 3` `(a0, a1, a2)` occurring in `U` appears in `tt3List`. -/
theorem short_tt3_mem_tt3List {a0 a1 a2 : List Bool}
    (h0ne : a0 ≠ []) (h1ne : a1 ≠ []) (h2ne : a2 ≠ [])
    (h0s : a0.length ≤ 15) (h1s : a1.length ≤ 15) (h2s : a2.length ≤ 15)
    (e01 : IsFactorInf (a0 ++ a1 ++ a0) U)
    (e02 : IsFactorInf (a0 ++ a2 ++ a0) U)
    (e12 : IsFactorInf (a1 ++ a2 ++ a1) U) :
    [a0, a1, a2] ∈ tt3List := by
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h0ne) h0s (List.length_pos_of_ne_nil h1ne) h1s e01 with ⟨_, _, _, _, _, _, _, he01⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h0ne) h0s (List.length_pos_of_ne_nil h2ne) h2s e02 with ⟨_, _, _, _, _, _, _, he02⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h1ne) h1s (List.length_pos_of_ne_nil h2ne) h2s e12 with ⟨_, _, _, _, _, _, _, he12⟩
  unfold hasAdjEdge at he01 he02 he12
  cases hl0 : shortAdjTree.lookup (packBin a0) with
  | none => rw [hl0] at he01; cases he01
  | some o0 =>
    cases hl1 : shortAdjTree.lookup (packBin a1) with
    | none => rw [hl1] at he12; cases he12
    | some o1 =>
      rw [hl0] at he01 he02; rw [hl1] at he12
      have h10 : packBin a1 ∈ o0 := List.contains_iff_mem.mp he01
      have h20 : packBin a2 ∈ o0 := List.contains_iff_mem.mp he02
      have h21 : packBin a2 ∈ o1 := List.contains_iff_mem.mp he12
      have hk0 := NatBST.lookup_mem_keys shortAdjTree hl0
      have hchk := (List.all_eq_true.mp shortTT34_complete_ok) (packBin a0) hk0
      rw [hl0] at hchk
      have hchk1 := (List.all_eq_true.mp hchk) (packBin a1) h10
      rw [hl1] at hchk1
      have hchk2 := (List.all_eq_true.mp hchk1) (packBin a2) h21
      simp only [he02, ↓reduceIte, Bool.and_eq_true, Option.isSome_iff_exists] at hchk2
      rcases hchk2.1 with ⟨u, hlu⟩
      rcases exists_of_bstMatchesList tt3_tree_match hlu with ⟨t, ht_mem, ht_key, _⟩
      have ht_len := (List.all_eq_true.mp tt3_lens_ok) t ht_mem
      match t with
      | [b0, b1, b2] =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_len
        have hlt := fun (w : List Bool) (hw : w.length ≤ 15) =>
          lt_of_lt_of_le (packBin_lt w) (Nat.pow_le_pow_right (by omega) (by omega : w.length + 1 ≤ 16))
        rcases packTup3_inj (hlt b0 ht_len.1.1) (hlt b1 ht_len.1.2) (hlt b2 ht_len.2)
            (hlt a0 h0s) (hlt a1 h1s) (hlt a2 h2s) ht_key with ⟨r0, r1, r2⟩
        rw [← packBin_injective r0, ← packBin_injective r1, ← packBin_injective r2]
        exact ht_mem
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at ht_len

/-- Every short `TT 4` `(a0, a1, a2, a3)` occurring in `U` appears in `tt4List`. -/
theorem short_tt4_mem_tt4List {a0 a1 a2 a3 : List Bool}
    (h0ne : a0 ≠ []) (h1ne : a1 ≠ []) (h2ne : a2 ≠ []) (h3ne : a3 ≠ [])
    (h0s : a0.length ≤ 15) (h1s : a1.length ≤ 15) (h2s : a2.length ≤ 15) (h3s : a3.length ≤ 15)
    (e01 : IsFactorInf (a0 ++ a1 ++ a0) U)
    (e02 : IsFactorInf (a0 ++ a2 ++ a0) U)
    (e03 : IsFactorInf (a0 ++ a3 ++ a0) U)
    (e12 : IsFactorInf (a1 ++ a2 ++ a1) U)
    (e13 : IsFactorInf (a1 ++ a3 ++ a1) U)
    (e23 : IsFactorInf (a2 ++ a3 ++ a2) U) :
    [a0, a1, a2, a3] ∈ tt4List := by
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h0ne) h0s (List.length_pos_of_ne_nil h1ne) h1s e01 with ⟨_, _, _, _, _, _, _, he01⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h0ne) h0s (List.length_pos_of_ne_nil h2ne) h2s e02 with ⟨_, _, _, _, _, _, _, he02⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h0ne) h0s (List.length_pos_of_ne_nil h3ne) h3s e03 with ⟨_, _, _, _, _, _, _, he03⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h1ne) h1s (List.length_pos_of_ne_nil h2ne) h2s e12 with ⟨_, _, _, _, _, _, _, he12⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h1ne) h1s (List.length_pos_of_ne_nil h3ne) h3s e13 with ⟨_, _, _, _, _, _, _, he13⟩
  rcases short_xyx_col_and_edge (List.length_pos_of_ne_nil h2ne) h2s (List.length_pos_of_ne_nil h3ne) h3s e23 with ⟨_, _, _, _, _, _, _, he23⟩
  unfold hasAdjEdge at he01 he02 he03 he12 he13 he23
  cases hl0 : shortAdjTree.lookup (packBin a0) with
  | none => rw [hl0] at he01; cases he01
  | some o0 =>
    cases hl1 : shortAdjTree.lookup (packBin a1) with
    | none => rw [hl1] at he12; cases he12
    | some o1 =>
      cases hl2 : shortAdjTree.lookup (packBin a2) with
      | none => rw [hl2] at he23; cases he23
      | some o2 =>
        rw [hl0] at he01 he02 he03; rw [hl1] at he12 he13; rw [hl2] at he23
        have hk0 := NatBST.lookup_mem_keys shortAdjTree hl0
        have hchk := (List.all_eq_true.mp shortTT34_complete_ok) (packBin a0) hk0
        rw [hl0] at hchk
        have hchk1 := (List.all_eq_true.mp hchk) (packBin a1) (List.contains_iff_mem.mp he01)
        rw [hl1] at hchk1
        have hchk2 := (List.all_eq_true.mp hchk1) (packBin a2) (List.contains_iff_mem.mp he12)
        simp only [he02, ↓reduceIte, Bool.and_eq_true, hl2] at hchk2
        have hchk3 := (List.all_eq_true.mp hchk2.2) (packBin a3) (List.contains_iff_mem.mp he23)
        simp only [he03, he13] at hchk3
        cases hlu : tt4Tree.lookup (packTup4 (packBin a0) (packBin a1) (packBin a2) (packBin a3)) with
        | none => rw [hlu] at hchk3; cases hchk3
        | some u =>
          rcases exists_of_bstMatchesList tt4_tree_match hlu with ⟨t, ht_mem, ht_key, _⟩
          have ht_len := (List.all_eq_true.mp tt4_lens_ok) t ht_mem
          match t with
          | [b0, b1, b2, b3] =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_len
            have hlt := fun (w : List Bool) (hw : w.length ≤ 15) =>
              lt_of_lt_of_le (packBin_lt w) (Nat.pow_le_pow_right (by omega) (by omega : w.length + 1 ≤ 16))
            rcases packTup4_inj (hlt b0 ht_len.1.1.1) (hlt b1 ht_len.1.1.2) (hlt b2 ht_len.1.2) (hlt b3 ht_len.2)
                (hlt a0 h0s) (hlt a1 h1s) (hlt a2 h2s) (hlt a3 h3s) ht_key with ⟨r0, r1, r2, r3⟩
            rw [← packBin_injective r0, ← packBin_injective r1, ← packBin_injective r2, ← packBin_injective r3]
            exact ht_mem
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at ht_len

end XYXAvoid
