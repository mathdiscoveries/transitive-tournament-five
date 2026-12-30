/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TreeCore
public import XYXAvoid.SharpCheck


@[expose] public section

namespace XYXAvoid

/-!
# Pure-Kernel Soundness of Bitmask Sharpness Verifiers (`SharpCheck.lean`)

Proves `avoidsDigraph_TT4_of_checkSharpBit` and `avoidsDigraph_TT5Minus_of_checkSharpBit`,
converting `rfl`-checked `SharpCert.lean` bitmask certificates into `AvoidsDigraph (TT 4)`
and `AvoidsDigraph (tt5Minus a b)` with zero `sorry` and zero `native_decide`.
-/

private theorem testBit_one_shift_sub_one {n i : Nat} (hi : i < n) :
    ((1 <<< n) - 1).testBit i = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmod : (2 ^ n - 1) / 2 ^ i = 2 ^ (n - i) - 1 := by
    have h1 : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hpos2 : 0 < 2 ^ (n - i) := Nat.pow_pos (by decide)
    have heq : 2 ^ n - 1 = 2 ^ i * (2 ^ (n - i) - 1) + (2 ^ i - 1) := by
      rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
      have : 2 ^ i ≤ 2 ^ i * 2 ^ (n - i) := Nat.le_mul_of_pos_right _ hpos2
      omega
    rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), Nat.add_zero]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmod]
  have h2 : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
    conv_lhs => rw [show n - i = (n - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2pos : 0 < 2 ^ (n - i - 1) := Nat.pow_pos (by decide)
  have hodd : (2 ^ (n - i) - 1) % 2 = 1 := by omega
  rw [Nat.and_comm, Nat.and_one_is_mod, hodd]
  decide

private theorem mem_of_testBit_foldl (xs : List Nat) :
    ∀ (acc iv : Nat), (xs.foldl (fun a v => a ||| (1 <<< v)) acc).testBit iv = true →
      acc.testBit iv = true ∨ iv ∈ xs := by
  induction xs with
  | nil => intro acc iv h; exact Or.inl h
  | cons x rest ih =>
    intro acc iv h
    simp only [List.foldl_cons] at h
    rcases ih _ iv h with h1 | hmem
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hx
      · exact Or.inl ha
      · right
        rw [Nat.testBit_shiftLeft] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        have hsub : iv - x = 0 := by
          by_contra hne
          have h1' : (1 : Nat).testBit (iv - x) = false :=
            testBit_lt_two_pow_false (k := 1) (by decide) (by omega)
          rw [h1'] at hx; cases hx.2
        have hEq : iv = x := by omega
        subst hEq; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem mem_of_testBit_listToMask {xs : List Nat} {iv : Nat}
    (h : (listToMask xs).testBit iv = true) : iv ∈ xs := by
  rcases mem_of_testBit_foldl xs 0 iv h with hz | hm
  · simp at hz
  · exact hm

theorem sweepLbBit_sound {bits ro2 la : Nat} {idTree : NatBST Nat}
    {masks : NatBST (List Nat × Nat)} {u2 : Nat} :
    ∀ maxLb, sweepLbBit bits ro2 la idTree masks u2 maxLb = true →
      ∀ lb, 1 ≤ lb → lb ≤ maxLb →
        sliceBits bits (ro2 + la + lb) la = u2 →
        hasAdjBit idTree masks (packFactor (sliceBits bits (ro2 + la + lb) la) la)
          (packFactor (sliceBits bits (ro2 + la) lb) lb) = true := by
  intro maxLb
  induction maxLb with
  | zero => intro _ lb h1 h2; omega
  | succ m ih =>
    intro h lb h1 h2 heq
    unfold sweepLbBit at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : lb = m + 1
    · subst htop
      have hok := h.1
      rw [heq] at hok ⊢
      simpa using hok
    · exact ih h.2 lb h1 (by omega) heq

theorem sweepLaBit_sound {bits wlen ro2 : Nat} {idTree : NatBST Nat}
    {masks : NatBST (List Nat × Nat)} :
    ∀ maxLa, sweepLaBit bits wlen ro2 idTree masks maxLa = true →
      ∀ la lb, 1 ≤ la → la ≤ maxLa → 1 ≤ lb → ro2 + 2 * la + lb ≤ wlen →
        sliceBits bits (ro2 + la + lb) la = sliceBits bits ro2 la →
        hasAdjBit idTree masks (packFactor (sliceBits bits (ro2 + la + lb) la) la)
          (packFactor (sliceBits bits (ro2 + la) lb) lb) = true := by
  intro maxLa
  induction maxLa with
  | zero => intro _ la _ h1 h2; omega
  | succ m ih =>
    intro h la lb h1 h2 h3 h4 heq
    unfold sweepLaBit at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : la = m + 1
    · subst htop
      exact sweepLbBit_sound _ h.1 lb h3 (by omega) heq
    · exact ih h.2 la lb h1 (by omega) h3 h4 heq

theorem sweepRoBit_sound {bits wlen : Nat} {idTree : NatBST Nat}
    {masks : NatBST (List Nat × Nat)} :
    ∀ rem, sweepRoBit bits wlen idTree masks rem = true →
      ∀ ro2 la lb, ro2 < rem → 1 ≤ la → 1 ≤ lb → ro2 + 2 * la + lb ≤ wlen →
        sliceBits bits (ro2 + la + lb) la = sliceBits bits ro2 la →
        hasAdjBit idTree masks (packFactor (sliceBits bits (ro2 + la + lb) la) la)
          (packFactor (sliceBits bits (ro2 + la) lb) lb) = true := by
  intro rem
  induction rem with
  | zero => intro _ ro2 _ _ hlt; omega
  | succ n ih =>
    intro h ro2 la lb hlt h1 h2 hle heq
    unfold sweepRoBit at h
    simp only [Bool.and_eq_true] at h
    by_cases htop : ro2 = n
    · subst htop
      exact sweepLaBit_sound _ h.1 la lb h1 (by omega) h2 (by omega) heq
    · exact ih h.2 ro2 la lb (by omega) h1 h2 hle heq

theorem hasAdjBit_of_isFactor {bits wlen : Nat} {idTree : NatBST Nat}
    {masks : NatBST (List Nat × Nat)}
    (hcomp : checkAdjCompleteBit bits wlen idTree masks = true)
    {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hfac : IsFactor (u ++ v ++ u) (bitsWord bits wlen)) :
    hasAdjBit idTree masks (encWord u) (encWord v) = true := by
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
  have hsw := sweepRoBit_sound wlen hcomp ro2 u.length v.length (by omega) hlu hlv (by omega)
    (hu1.symm.trans hu2)
  unfold encWord
  rw [hu1, hv1]
  exact hsw

private theorem decode_hasAdjBit {idTree : NatBST Nat} {masks : NatBST (List Nat × Nat)}
    {ku kv : Nat} (h : hasAdjBit idTree masks ku kv = true) :
    ∃ iu iv ns mu, idTree.lookup ku = some iu ∧ idTree.lookup kv = some iv ∧
      masks.lookup iu = some (ns, mu) ∧ mu.testBit iv = true := by
  unfold hasAdjBit at h
  cases hu : idTree.lookup ku with
  | none => rw [hu] at h; cases h
  | some iu =>
    rw [hu] at h
    cases hv : idTree.lookup kv with
    | none => rw [hv] at h; cases h
    | some iv =>
      rw [hv] at h
      dsimp only [] at h
      cases hm : masks.lookup iu with
      | none => rw [hm] at h; cases h
      | some p =>
        rcases p with ⟨ns, mu⟩
        rw [hm] at h
        exact ⟨iu, iv, ns, mu, rfl, rfl, hm, h⟩

private theorem mem_nsOuts_of_masksValid {nNS : Nat} {masks : NatBST (List Nat × Nat)}
    (hval : checkMasksValid nNS masks = true)
    {iu iv : Nat} {nsu nsv : List Nat} {mu mv : Nat}
    (hmu : masks.lookup iu = some (nsu, mu))
    (hmv : masks.lookup iv = some (nsv, mv))
    (hbit : mu.testBit iv = true) :
    iv ∈ nsu := by
  have hku := mem_keys_of_lookup_eq_some masks iu (nsu, mu) hmu
  have hkv := mem_keys_of_lookup_eq_some masks iv (nsv, mv) hmv
  have h1 := List.all_eq_true.mp hval iu hku
  have h2 := List.all_eq_true.mp hval iv hkv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have hiv_lt : iv < nNS := h2.1
  have hm_eq := h1.2
  rw [hmu] at hm_eq
  have heq : listToMask nsu = (mu &&& ((1 <<< nNS) - 1)) := beq_iff_eq.mp hm_eq
  apply mem_of_testBit_listToMask
  rw [heq, Nat.testBit_and, hbit, testBit_one_shift_sub_one hiv_lt]
  rfl

/-- Pure-kernel soundness of `checkSharpTT4Bit`. -/
theorem avoidsDigraph_TT4_of_checkSharpBit {bits wlen nNS : Nat} {idTree : NatBST Nat}
    {masks : NatBST (List Nat × Nat)}
    (hchk : checkSharpTT4Bit bits wlen nNS idTree masks = true) :
    AvoidsDigraph (TT 4) (bitsWord bits wlen) := by
  unfold checkSharpTT4Bit at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨_, hval⟩, hcomp⟩, hno⟩
  rintro ⟨h, hne, hadj⟩
  have he := fun (i j : Fin 4) (hij : i.val < j.val) =>
    hasAdjBit_of_isFactor hcomp (hne i) (hne j) (hadj i j hij)
  rcases decode_hasAdjBit (he 0 1 (by decide)) with ⟨i0, i1, ns0, m0, hi0, hi1, hm0, hb01⟩
  rcases decode_hasAdjBit (he 0 2 (by decide)) with ⟨i0', i2, ns0', m0', hi0', hi2, hm0', hb02⟩
  rw [hi0] at hi0'; injection hi0' with e; subst e
  rw [hm0] at hm0'; injection hm0' with e; cases e
  rcases decode_hasAdjBit (he 0 3 (by decide)) with ⟨i0', i3, ns0', m0', hi0', hi3, hm0', hb03⟩
  rw [hi0] at hi0'; injection hi0' with e; subst e
  rw [hm0] at hm0'; injection hm0' with e; cases e
  rcases decode_hasAdjBit (he 1 2 (by decide)) with ⟨i1', i2', ns1, m1, hi1', hi2', hm1, hb12⟩
  rw [hi1] at hi1'; injection hi1' with e; subst e
  rw [hi2] at hi2'; injection hi2' with e; subst e
  rcases decode_hasAdjBit (he 1 3 (by decide)) with ⟨i1', i3', ns1', m1', hi1', hi3', hm1', hb13⟩
  rw [hi1] at hi1'; injection hi1' with e; subst e
  rw [hi3] at hi3'; injection hi3' with e; subst e
  rw [hm1] at hm1'; injection hm1' with e; cases e
  rcases decode_hasAdjBit (he 2 3 (by decide)) with ⟨i2', i3', ns2, m2, hi2', hi3', hm2, hb23⟩
  rw [hi2] at hi2'; injection hi2' with e; subst e
  rw [hi3] at hi3'; injection hi3' with e; subst e
  have h1_mem : i1 ∈ ns0 := mem_nsOuts_of_masksValid hval hm0 hm1 hb01
  have h2_mem : i2 ∈ ns1 := mem_nsOuts_of_masksValid hval hm1 hm2 hb12
  have hk0 : i0 ∈ masks.keys := mem_keys_of_lookup_eq_some masks i0 (ns0, m0) hm0
  have hstep0 := List.all_eq_true.mp hno i0 hk0
  rw [hm0] at hstep0
  have hstep1 := List.all_eq_true.mp hstep0 i1 h1_mem
  rw [hm1] at hstep1
  have hstep2 := List.all_eq_true.mp hstep1 i2 h2_mem
  have hb012 : (m0 &&& m1).testBit i2 = true := by rw [Nat.testBit_and, hb02, hb12]; rfl
  simp only [hb012, ↓reduceIte, hm2, beq_iff_eq] at hstep2
  have hbit3 : ((m0 &&& m1) &&& m2).testBit i3 = true := by
    rw [Nat.testBit_and, Nat.testBit_and, hb03, hb13, hb23]; rfl
  rw [hstep2] at hbit3
  simp at hbit3

/-- Pure-kernel soundness of `checkSharpTT5MinusBit` for all 6 non-adjacent deletions. -/
theorem avoidsDigraph_TT5Minus_of_checkSharpBit (omitIdx : Nat)
    (hidx : omitIdx = 1 ∨ omitIdx = 2 ∨ omitIdx = 3 ∨ omitIdx = 5 ∨ omitIdx = 6 ∨ omitIdx = 8)
    {bits wlen nNS : Nat} {idTree : NatBST Nat} {masks : NatBST (List Nat × Nat)}
    (hchk : checkSharpTT5MinusBit omitIdx bits wlen nNS idTree masks = true) :
    AvoidsDigraph (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2) (bitsWord bits wlen) := by
  unfold checkSharpTT5MinusBit at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨_, hval⟩, hcomp⟩, hno⟩
  rintro ⟨h, hne, hadj⟩
  have he := fun (i j : Fin 5) (hij : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj i j) =>
    hasAdjBit_of_isFactor hcomp (hne i) (hne j) (hadj i j hij)
  have h01 : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 0 1 := by
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tt5Minus, omitArcOfIdx]
  have h12 : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 1 2 := by
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tt5Minus, omitArcOfIdx]
  have h23 : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 2 3 := by
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tt5Minus, omitArcOfIdx]
  have h34 : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 3 4 := by
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tt5Minus, omitArcOfIdx]
  rcases decode_hasAdjBit (he 0 1 h01) with ⟨i0, i1, ns0, m0, hi0, hi1, hm0, hb01⟩
  rcases decode_hasAdjBit (he 1 2 h12) with ⟨i1', i2, ns1, m1, hi1', hi2, hm1, hb12⟩
  rw [hi1] at hi1'; injection hi1' with e; subst e
  rcases decode_hasAdjBit (he 2 3 h23) with ⟨i2', i3, ns2, m2, hi2', hi3, hm2, hb23⟩
  rw [hi2] at hi2'; injection hi2' with e; subst e
  rcases decode_hasAdjBit (he 3 4 h34) with ⟨i3', i4, ns3, m3, hi3', hi4, hm3, hb34⟩
  rw [hi3] at hi3'; injection hi3' with e; subst e
  have hbit_of : ∀ (u v : Fin 5) (iu iv : Nat) (nsu : List Nat) (mu : Nat),
      idTree.lookup (encWord (h u)) = some iu →
      idTree.lookup (encWord (h v)) = some iv →
      masks.lookup iu = some (nsu, mu) →
      (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj u v →
      mu.testBit iv = true := by
    intro u v iu iv nsu mu hlu hlv hmu huv
    rcases decode_hasAdjBit (he u v huv) with ⟨iu', iv', nsu', mu', hlu', hlv', hmu', hb⟩
    rw [hlu] at hlu'; injection hlu' with e; subst e
    rw [hlv] at hlv'; injection hlv' with e; subst e
    rw [hmu] at hmu'; injection hmu' with e; cases e
    exact hb
  have h1_mem : i1 ∈ ns0 := mem_nsOuts_of_masksValid hval hm0 hm1 hb01
  have h2_mem : i2 ∈ ns1 := mem_nsOuts_of_masksValid hval hm1 hm2 hb12
  have h3_mem : i3 ∈ ns2 := mem_nsOuts_of_masksValid hval hm2 hm3 hb23
  have hk0 : i0 ∈ masks.keys := mem_keys_of_lookup_eq_some masks i0 (ns0, m0) hm0
  have hstep0 := List.all_eq_true.mp hno i0 hk0
  rw [hm0] at hstep0
  have hstep1 := List.all_eq_true.mp hstep0 i1 h1_mem
  rw [hm1] at hstep1
  have hstep2 := List.all_eq_true.mp hstep1 i2 h2_mem
  have hc02 : (!(omitIdx != 1) || m0.testBit i2) = true := by
    by_cases h1 : omitIdx = 1
    · subst h1; rfl
    · have had : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 0 2 := by
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h1
        all_goals simp [tt5Minus, omitArcOfIdx]
      simp [hbit_of 0 2 i0 i2 ns0 m0 hi0 hi2 hm0 had]
  simp only [hc02, ↓reduceIte, hm2] at hstep2
  have hstep3 := List.all_eq_true.mp hstep2 i3 h3_mem
  have hc03 : (!(omitIdx != 2) || m0.testBit i3) = true := by
    by_cases h2 : omitIdx = 2
    · subst h2; rfl
    · have had : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 0 3 := by
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [tt5Minus, omitArcOfIdx]
        · exact absurd rfl h2
        all_goals simp [tt5Minus, omitArcOfIdx]
      simp [hbit_of 0 3 i0 i3 ns0 m0 hi0 hi3 hm0 had]
  have hc13 : (!(omitIdx != 5) || m1.testBit i3) = true := by
    by_cases h5 : omitIdx = 5
    · subst h5; rfl
    · have had : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 1 3 := by
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · exact absurd rfl h5
        all_goals simp [tt5Minus, omitArcOfIdx]
      simp [hbit_of 1 3 i1 i3 ns1 m1 hi1 hi3 hm1 had]
  simp only [hc03, hc13, Bool.and_self, ↓reduceIte, hm3, beq_iff_eq] at hstep3
  have hbit4_a : (if (omitIdx != 3) = true then m3 &&& m0 else m3).testBit i4 = true := by
    by_cases h3 : omitIdx = 3
    · subst h3; simpa using hb34
    · have had : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 0 4 := by
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · exact absurd rfl h3
        all_goals simp [tt5Minus, omitArcOfIdx]
      have hne3 : (omitIdx != 3) = true := by simp [h3]
      simp only [hne3, ↓reduceIte, Nat.testBit_and, hb34, hbit_of 0 4 i0 i4 ns0 m0 hi0 hi4 hm0 had]; rfl
  have hbit4_b : (if (omitIdx != 6) = true then
      (if (omitIdx != 3) = true then m3 &&& m0 else m3) &&& m1
      else (if (omitIdx != 3) = true then m3 &&& m0 else m3)).testBit i4 = true := by
    by_cases h6 : omitIdx = 6
    · subst h6; simpa using hbit4_a
    · have had : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 1 4 := by
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · exact absurd rfl h6
        · simp [tt5Minus, omitArcOfIdx]
      have hne6 : (omitIdx != 6) = true := by simp [h6]
      simp only [hne6, ↓reduceIte, Nat.testBit_and, hbit4_a, hbit_of 1 4 i1 i4 ns1 m1 hi1 hi4 hm1 had]; rfl
  have hbit4_c : (if (omitIdx != 8) = true then
      (if (omitIdx != 6) = true then
        (if (omitIdx != 3) = true then m3 &&& m0 else m3) &&& m1
        else (if (omitIdx != 3) = true then m3 &&& m0 else m3)) &&& m2
      else (if (omitIdx != 6) = true then
        (if (omitIdx != 3) = true then m3 &&& m0 else m3) &&& m1
        else (if (omitIdx != 3) = true then m3 &&& m0 else m3))).testBit i4 = true := by
    by_cases h8 : omitIdx = 8
    · subst h8; simpa using hbit4_b
    · have had : (tt5Minus (omitArcOfIdx omitIdx).1 (omitArcOfIdx omitIdx).2).adj 2 4 := by
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · simp [tt5Minus, omitArcOfIdx]
        · exact absurd rfl h8
      have hne8 : (omitIdx != 8) = true := by simp [h8]
      simp only [hne8, ↓reduceIte, Nat.testBit_and, hbit4_b, hbit_of 2 4 i2 i4 ns2 m2 hi2 hi4 hm2 had]; rfl
  rw [hstep3] at hbit4_c
  simp at hbit4_c

end XYXAvoid
