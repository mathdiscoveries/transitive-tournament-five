/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.IETCheck
public import XYXAvoid.TreeCheck

@[expose] public section

namespace XYXAvoid

/-!
# Zero-Mathlib Pure-Kernel Certificate Checkers for `AvoidsDigraphInf (TT 5) U`

Zero Mathlib dependencies so all Part B certificate data modules compile and reduce by
pure-kernel `rfl` in seconds without loading Mathlib. Soundness proofs live in
`XYXAvoid/B5Sync.lean`, `XYXAvoid/TauSync.lean`, and `XYXAvoid/TT5Avoid.lean`.
-/

/-- Pre-constructed `Fin 5` constants (zero `OfNat` typeclass synthesis in certificate literals). -/
def d0 : Fin 5 := ⟨0, by decide⟩
def d1 : Fin 5 := ⟨1, by decide⟩
def d2 : Fin 5 := ⟨2, by decide⟩
def d3 : Fin 5 := ⟨3, by decide⟩
def d4 : Fin 5 := ⟨4, by decide⟩

/-- All 5 letters of `Fin 5`. -/
def allFin5 : List (Fin 5) := [d0, d1, d2, d3, d4]

/-- Local zero-Mathlib copy of `fB5` (definitionally identical to `XYXAvoid.fB5`). -/
def fB5C : Fin 5 → List (Fin 5)
  | 0 => [0, 1]
  | 1 => [2, 3]
  | 2 => [4]
  | 3 => [2, 1]
  | 4 => [0]

/-- Local zero-Mathlib copy of `tau` (definitionally identical to `XYXAvoid.tau`). -/
def tauC : Fin 5 → List Bool
  | 0 => [false, true]
  | 1 => [true, false, false, true]
  | 2 => [false, true, true, false]
  | 3 => [true]
  | 4 => [false]

def applyC {α β : Type} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

/-- Injective base-8 encoding of `List (Fin 5)` (digits `1..5` per letter, 3 bits/letter; for `packB5`, e.g., `6` is outside the image). -/
def packB5Aux (acc : Nat) : List (Fin 5) → Nat
  | [] => acc
  | a :: rest => packB5Aux ((acc <<< 3) ||| (a.val + 1)) rest

@[inline] def packB5 (w : List (Fin 5)) : Nat := packB5Aux 0 w

/-- Leading-1 encoding of `List Bool` of any length; starting at `1` (`packBin`) gives a bijection onto the positive naturals. -/
def packBinAux (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: rest => packBinAux ((acc <<< 1) ||| (if b then 1 else 0)) rest

@[inline] def packBin (w : List Bool) : Nat := packBinAux 1 w

/-- Last `k` elements of a list. -/
@[inline] def takeLast {α : Type} (k : Nat) (xs : List α) : List α :=
  xs.drop (xs.length - k)

/-- Check if `pref` is a prefix of `xs`, returning the remainder if so. -/
def stripPrefix? {α : Type} [BEq α] : List α → List α → Option (List α)
  | [], xs => some xs
  | a :: ps, b :: xs => if a == b then stripPrefix? ps xs else none
  | _ :: _, [] => none

/-- Check if `suf` is a suffix of `xs`, returning the leading part if so. -/
def stripSuffix? {α : Type} [BEq α] (suf xs : List α) : Option (List α) :=
  if xs.length < suf.length then none
  else
    let k := xs.length - suf.length
    if xs.drop k == suf then some (xs.take k) else none

/-- Check if `a` is a suffix of `b`. -/
@[inline] def isSuffixOfB {α : Type} [BEq α] (a b : List α) : Bool :=
  (stripSuffix? a b).isSome

/-- Check if `a` is a prefix of `b`. -/
@[inline] def isPrefixOfB {α : Type} [BEq α] (a b : List α) : Bool :=
  (stripPrefix? a b).isSome

/-! ### Exact `fB5` and `tau` Decoders & Covers (Filtered by `cyl ≠ ∅`) -/

def exactDecAux {α : Type} [BEq α] (g : Fin 5 → List α) :
    Nat → List α → List (Fin 5) → List (List (Fin 5))
  | _, [], acc => [acc]
  | 0, _ :: _, _ => []
  | fuel + 1, rem, acc =>
    allFin5.flatMap fun a =>
      match stripPrefix? (g a) rem with
      | none => []
      | some rem' =>
        let acc' := acc ++ [a]
        if !cylNonEmpty acc' then []
        else exactDecAux g fuel rem' acc'

def fdec (t : List (Fin 5)) : List (List (Fin 5)) :=
  exactDecAux fB5C t.length t []

def tauDec (t : List Bool) : List (List (Fin 5)) :=
  exactDecAux tauC t.length t []

def lcovAux {α : Type} [BEq α] (g : Fin 5 → List α) :
    Nat → List α → List (Fin 5) → List (List (Fin 5))
  | _, [], acc => [acc]
  | 0, _ :: _, _ => []
  | fuel + 1, rem, acc =>
    allFin5.flatMap fun a =>
      let acc' := a :: acc
      if !cylNonEmpty acc' then []
      else
        let ga := g a
        if rem.length ≤ ga.length then
          if isSuffixOfB rem ga then [acc'] else []
        else
          match stripSuffix? ga rem with
          | none => []
          | some rem' => lcovAux g fuel rem' acc'

def rcovAux {α : Type} [BEq α] (g : Fin 5 → List α) :
    Nat → List α → List (Fin 5) → List (List (Fin 5))
  | _, [], acc => [acc]
  | 0, _ :: _, _ => []
  | fuel + 1, rem, acc =>
    allFin5.flatMap fun a =>
      let acc' := acc ++ [a]
      if !cylNonEmpty acc' then []
      else
        let ga := g a
        if rem.length ≤ ga.length then
          if isPrefixOfB rem ga then [acc'] else []
        else
          match stripPrefix? ga rem with
          | none => []
          | some rem' => rcovAux g fuel rem' acc'

def flcov (e : List (Fin 5)) : List (List (Fin 5)) := lcovAux fB5C e.length e []
def frcov (e : List (Fin 5)) : List (List (Fin 5)) := rcovAux fB5C e.length e []
def tauLcov (e : List Bool) : List (List (Fin 5)) := lcovAux tauC e.length e []
def tauRcov (e : List Bool) : List (List (Fin 5)) := rcovAux tauC e.length e []

/-- Extend each candidate by one letter, retaining extensions whose updated cylinder is
nonempty and carrying the interval and shift forward. -/
def genFacsB5Step (cur : List (List (Fin 5) × ZIv × ZPhiS)) : List (List (Fin 5) × ZIv × ZPhiS) :=
  cur.flatMap fun (w, iv, sh) =>
    allFin5.filterMap fun c =>
      let lo' := ZPhiS.maxB iv.lo (ZPhiS.sub (ZPhiS.pLo c) sh)
      let hi' := ZPhiS.minB iv.hi (ZPhiS.sub (ZPhiS.pHi c) sh)
      if ZPhiS.ltB lo' hi' then some (w ++ [c], ⟨lo', hi'⟩, ZPhiS.add sh (ZPhiS.lS c))
      else none

def genFacsB5Aux : Nat → List (List (Fin 5) × ZIv × ZPhiS)
  | 0 => [([], ZIv.fullJ, ZPhiS.zero)]
  | n + 1 => genFacsB5Step (genFacsB5Aux n)

/-- Iterated `k` steps of `genFacsB5Step` (lets `facs45B5_eq` split into tiny `rfl` checkpoints). -/
def genFacsB5Steps : Nat → List (List (Fin 5) × ZIv × ZPhiS) → List (List (Fin 5) × ZIv × ZPhiS)
  | 0, cur => cur
  | k + 1, cur => genFacsB5Step (genFacsB5Steps k cur)

theorem genFacsB5Aux_add (n k : Nat) :
    genFacsB5Aux (n + k) = genFacsB5Steps k (genFacsB5Aux n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg genFacsB5Step ih

/-- Generate all `b_5` candidate factors of length `n` with non-empty exact cylinder `cyl w`. -/
def genFacsB5 (n : Nat) : List (List (Fin 5)) :=
  (genFacsB5Aux n).map Prod.fst

/-- Generate `genFacsB5 (n+1) ++ ... ++ genFacsB5 (n+k)` in one incremental sweep. -/
def genFacsB5RangeAux : Nat → List (List (Fin 5) × ZIv × ZPhiS) → List (List (Fin 5))
  | 0, _ => []
  | k + 1, cur =>
    let nxt := genFacsB5Step cur
    nxt.map Prod.fst ++ genFacsB5RangeAux k nxt

/-- All 65 short `b_5` factors of length `1..5` (in one incremental sweep). -/
def shortsB5 : List (List (Fin 5)) :=
  genFacsB5RangeAux 5 (genFacsB5Aux 0)

/-- The 9 `(s, p)` boundary pairs for `fB5` (`S1 = [[], [1], [3]]`, `P1 = [[], [0], [2]]`). -/
def typesB5 : List (List (Fin 5) × List (Fin 5)) :=
  [[], [1], [3]].flatMap fun s => [[], [0], [2]].map fun p => (s, p)

/-- The 8 left trims `S_list` and 7 right trims `P_list` for `tau` (56 pairs). -/
def sListTau : List (List Bool) :=
  [ [], [false], [false, false, true], [false, true],
    [true], [true, false], [true, false, true], [true, true, false] ]

def pListTau : List (List Bool) :=
  [ [], [false], [false, true], [false, true, true],
    [true], [true, false], [true, false, false] ]

def typesTau : List (List Bool × List Bool) :=
  sListTau.flatMap fun s => pListTau.map fun p => (s, p)

/-! ### Generic `NatBST` Completeness Check (`bstMatchesList`) -/

def bstToListAcc {α : Type} : NatBST α → List (Nat × α) → List (Nat × α)
  | .leaf, acc => acc
  | .node k v l r, acc => bstToListAcc l ((k, v) :: bstToListAcc r acc)

def bstMatchesList {α β : Type} [BEq α] (t : NatBST α) (keyOf : β → Nat) (valOf : β → α)
    (xs : List β) : Bool :=
  bstToListAcc t [] == xs.map (fun x => (keyOf x, valOf x))

/-! ### Cert B1: `b5_squarefree` (75-state `K = 1` closure) -/

@[inline] def packSqState (l m r : List (Fin 5)) : Nat :=
  (packB5 l <<< 15) ||| (packB5 m <<< 6) ||| packB5 r

def checkB5SqFreeClosed (states : List (List (Fin 5) × List (Fin 5) × List (Fin 5)))
    (stTree : NatBST Unit) : Bool :=
  (stTree.lookup (packSqState [] [] [])).isSome &&
  states.all fun (l, m, r) =>
    l.length ≤ 1 && m.length ≤ 3 && r.length ≤ 1 &&
    shortsB5.all (fun x => !cylNonEmpty (l ++ x ++ m ++ x ++ r)) &&
    typesB5.all fun (s, p) =>
      let ms := fdec (p ++ m ++ s)
      if ms.isEmpty then true
      else
        let ls := flcov (l ++ s)
        let rs := frcov (p ++ r)
        ms.all fun nm =>
          ls.all fun nl =>
            rs.all fun nr =>
              nm.length ≤ 3 &&
              (stTree.lookup (packSqState (takeLast 1 nl) nm (nr.take 1))).isSome

/-! ### Cert B2: Zero-CritExp Exact `S`-Solver (`sSolsTree`, 998 states) -/

/-- Exact 1-variable `S`-constraint IET feasibility for `L X m X R` in `b_5`. -/
def sIetFeasible (l m r : List (Fin 5)) : Bool :=
  if m.isEmpty then false
  else
    let iL := lcyl l
    let iR := (cyl r).1
    let (Cm, lm) := cyl m
    if iL.isEmpty || iR.isEmpty || Cm.isEmpty then false
    else
      let Lm := Cm.addPt lm
      let I0 := ZIv.inter (ZIv.sub Cm iL) (ZIv.sub iR Lm)
      let I1 := ZIv.inter I0 ((ZIv.sub Lm iL).subPt lm)
      let I2 := ZIv.inter I1 ((ZIv.sub iR Cm).subPt lm)
      let lb := ZPhiS.maxB (ZIv.minDist iL Lm) (ZIv.minDist iR Cm)
      let I3 :=
        if lm.isPos then
          ZIv.inter (ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.halfHi (ZPhiS.neg lm)⟩)
            ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩
        else
          ZIv.inter (ZIv.inter I2 ⟨ZPhiS.halfLo (ZPhiS.neg lm), ZPhiS.jSpan⟩)
            ⟨lb, ZPhiS.jSpan⟩
      !I3.isEmpty

/-- Pack an `S`-state `(l, m, r)` (`|l| ≤ 3`, `|m| ≤ 11`, `|r| ≤ 3`). -/
@[inline] def packSState (l m r : List (Fin 5)) : Nat :=
  (packB5 l <<< 42) ||| (packB5 m <<< 9) ||| packB5 r

def allM11 : List (List (Fin 5)) :=
  genFacsB5RangeAux 11 (genFacsB5Aux 0)

def checkSSolsInit (sTree : NatBST (List (List (Fin 5)))) : Bool :=
  allM11.all fun m =>
    if sIetFeasible [] m [] then (sTree.lookup (packSState [] m [])).isSome else true

def checkSSolsSlice (entries : List ((List (Fin 5) × List (Fin 5) × List (Fin 5)) × List (List (Fin 5))))
    (sTree : NatBST (List (List (Fin 5)))) : Bool :=
  entries.all fun ((l, m, r), sols) =>
    l.length ≤ 3 && m.length ≤ 11 && r.length ≤ 3 &&
    (sTree.lookup (packSState l m r) == some sols) &&
    shortsB5.all (fun x =>
      !cylNonEmpty (l ++ x ++ m ++ x ++ r) || sols.contains x) &&
    (if !sIetFeasible l m r then true
     else
      typesB5.all fun (s, p) =>
        let ms := fdec (p ++ m ++ s)
        if ms.isEmpty then true
        else
          let ls := flcov (l ++ s)
          let rs := frcov (p ++ r)
          ms.all fun nm =>
            ls.all fun nl =>
              let nl' := takeLast 3 nl
              rs.all fun nr =>
                let nr' := nr.take 3
                if !sIetFeasible nl' nm nr' then true
                else
                  nm.length ≤ 11 &&
                  match sTree.lookup (packSState nl' nm nr') with
                  | none => false
                  | some subSols =>
                    subSols.all fun xp =>
                      let x := s ++ applyC fB5C xp ++ p
                      if x.length < 6 then true
                      else !cylNonEmpty (l ++ x ++ m ++ x ++ r) || sols.contains x)

def getSSols (sTree : NatBST (List (List (Fin 5)))) (m : List (Fin 5)) : List (List (Fin 5)) :=
  if m.isEmpty || !cylNonEmpty m then []
  else
    match sTree.lookup (packSState [] m []) with
    | some sols => sols
    | none => shortsB5.filter fun x => cylNonEmpty (x ++ m ++ x)

/-! ### Cert B3: `tau` Synchronization & Short 4-Colouring (Case 0) -/

/-- Compute list of cumulative `tau`-block cut offsets for `v : List (Fin 5)`. -/
def tauCutsAux (acc : Nat) : List (Fin 5) → List Nat
  | [] => [acc]
  | a :: rest => acc :: tauCutsAux (acc + (tauC a).length) rest

def tauCuts (v : List (Fin 5)) : List Nat := tauCutsAux 0 v

/-- Verify `syncTree : NatBST (Nat × Nat)` maps every length-12 factor `w` of `U`
(across all `v ∈ genFacsB5 13`) to valid `tau`-block cut offsets `(alpha, betap)`
with `alpha ≤ 3`, `betap ≤ 3`, `w.take alpha ∈ sListTau`, `w.drop (12 - betap) ∈ pListTau`. -/
def checkTauSync (syncTree : NatBST (Nat × Nat)) : Bool :=
  (genFacsB5 13).all fun v =>
    match v with
    | [] => false
    | a0 :: _ =>
      let g := applyC tauC v
      let cuts := tauCuts v
      let m := (tauC a0).length
      (List.range m).all fun o =>
        let win := (g.drop o).take 12
        win.length == 12 &&
        match syncTree.lookup (packBin win) with
        | none => false
        | some (al, be) =>
          al ≤ 3 && be ≤ 3 &&
          cuts.contains (o + al) &&
          cuts.contains (o + (12 - be)) &&
          sListTau.contains (win.take al) &&
          pListTau.contains (win.drop (12 - be))

/-- Append the bits of a binary word to `acc` for use in the short `aba` checker `sweepShortAtO`. -/
def listBoolToBitsAux (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: rest => listBoolToBitsAux ((acc <<< 1) ||| (if b then 1 else 0)) rest

@[inline] def listBoolToBits (w : List Bool) : Nat := listBoolToBitsAux 0 w

/-- For `vbits < 2^vlen`, this leading-1 encoding agrees with `packBin (bitsWord vbits vlen)`. -/
@[inline] def packBinBits (vbits vlen : Nat) : Nat :=
  (1 <<< vlen) ||| vbits

/-- Fast left-offset short `aba` checker: only checks occurrences starting at offset `o < |tau(v[0])|`
(`≤ 4` starting positions per word instead of ~95 — 25× faster pure-kernel reduction!). -/
def sweepShortAtO (bits wlen o : Nat) (colTree : NatBST Nat)
    (shortAdjTree : NatBST (List Nat)) : Bool :=
  (List.range 15).all fun la0 =>
    let la := la0 + 1
    (List.range 15).all fun lb0 =>
      let lb := lb0 + 1
      if o + 2 * la + lb ≤ wlen then
        let ro2 := wlen - o - 2 * la - lb
        let u1 := sliceBits bits (ro2 + la + lb) la
        let u2 := sliceBits bits ro2 la
        if u1 == u2 then
          let v := sliceBits bits (ro2 + la) lb
          let ka := packBinBits u1 la
          let kb := packBinBits v lb
          match colTree.lookup ka, colTree.lookup kb with
          | some ca, some cb =>
            ca < 4 && cb < 4 && ca != cb && hasAdjEdge shortAdjTree ka kb
          | _, _ => false
        else true
      else true

/-- Verify 4-colouring (Case 0) AND `shortAdjTree` completeness over a slice of `genFacsB5 45`. -/
def checkShort4ColSlice (colTree : NatBST Nat) (shortAdjTree : NatBST (List Nat))
    (vSlice : List (List (Fin 5))) : Bool :=
  vSlice.all fun v =>
    match v with
    | [] => false
    | a0 :: _ =>
      let w := applyC tauC v
      let bits := listBoolToBits w
      (List.range (tauC a0).length).all fun o =>
        sweepShortAtO bits w.length o colTree shortAdjTree

/-- Pack three short-word keys for the `TT 3` lookup in `checkShortTT34Keys`. -/
@[inline] def packTup3 (k0 k1 k2 : Nat) : Nat := (k0 <<< 32) ||| (k1 <<< 16) ||| k2
@[inline] def packTup4 (k0 k1 k2 k3 : Nat) : Nat := (k0 <<< 48) ||| (k1 <<< 32) ||| (k2 <<< 16) ||| k3

def checkShortTT34Keys (shortAdjTree : NatBST (List Nat))
    (tt3Tree tt4Tree : NatBST Unit) (keys : List Nat) : Bool :=
  keys.all fun u0 =>
    match shortAdjTree.lookup u0 with
    | none => true
    | some o0 =>
      o0.all fun u1 =>
        match shortAdjTree.lookup u1 with
        | none => true
        | some o1 =>
          o1.all fun u2 =>
            if o0.contains u2 then
              (tt3Tree.lookup (packTup3 u0 u1 u2)).isSome &&
              match shortAdjTree.lookup u2 with
              | none => true
              | some o2 =>
                o2.all fun u3 =>
                  if o0.contains u3 && o1.contains u3 then
                    (tt4Tree.lookup (packTup4 u0 u1 u2 u3)).isSome
                  else true
            else true

def checkShortTT34Complete (shortAdjTree : NatBST (List Nat))
    (tt3Tree tt4Tree : NatBST Unit) : Bool :=
  checkShortTT34Keys shortAdjTree tt3Tree tt4Tree shortAdjTree.keys

/-! ### Cert B4 & B5: Case 1 (4 short + 1 long) and Case 2 (3 short + 2 long) -/

/-- Exact `dom_M` for short `a`, type `(s, p)`, and boundary prefix/suffix `(af, al)`. -/
def domMEnds (a s p : List Bool) (af al : List (Fin 5)) : ZIv :=
  let caf := (cyl af).1
  let lal := lcyl al
  let La := ZIv.hull ((tauLcov (a ++ s)).map fun l => ZIv.inter (lcyl l) caf)
  let Ra := ZIv.hull ((tauRcov (p ++ a)).map fun r => ZIv.inter (cyl r).1 lal)
  ZIv.sub Ra La

/-- Exact `dom_S` for short `a`, type `(s, p)`, and boundary prefix/suffix `(af, al)`. -/
def domSEnds (a s p : List Bool) (af al : List (Fin 5)) : ZIv :=
  let caf := (cyl af).1
  let lal := lcyl al
  let Ls := ZIv.hull ((tauLcov s).map fun l => ZIv.inter (lcyl l) caf)
  let Rp := ZIv.hull ((tauRcov p).map fun r => ZIv.inter (cyl r).1 lal)
  if Ls.isEmpty || Rp.isEmpty then ZIv.empty
  else
    ZIv.hull <| (tauDec (p ++ a ++ s)).map fun c =>
      if c.isEmpty then ZIv.empty
      else
        let (Cc, lc) := cyl c
        if Cc.isEmpty then ZIv.empty
        else
          let Lc := Cc.addPt lc
          let CcAl := ZIv.inter Cc lal
          let LcAf := ZIv.inter Lc caf
          let I0 := ZIv.inter (ZIv.sub CcAl Ls) (ZIv.sub Rp LcAf)
          let I1 := ZIv.inter I0 ((ZIv.sub LcAf Ls).subPt lc)
          let I2 := ZIv.inter I1 ((ZIv.sub Rp CcAl).subPt lc)
          if lc.isPos then ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.halfHi (ZPhiS.neg lc)⟩
          else ZIv.inter I2 ⟨ZPhiS.halfLo (ZPhiS.neg lc), ZPhiS.jSpan⟩

def domForSlotGo (k : Nat) (s p : List Bool) (af al : List (Fin 5))
    (idx : Nat) (acc : ZIv) : List (List Bool) → ZIv
  | [] => acc
  | a :: rest =>
    if acc.isEmpty then ZIv.empty
    else
      let d := if idx < k then domMEnds a s p af al else domSEnds a s p af al
      domForSlotGo k s p af al (idx + 1) (ZIv.inter acc d) rest

def domForSlot (tup : List (List Bool)) (k : Nat) (s p : List Bool)
    (af al : List (Fin 5)) : ZIv :=
  domForSlotGo k s p af al 0 ZIv.fullDiff tup

/-- Look up a cached decomposition, falling back to `fdec` on a miss. The domain cache
below uses `packASP` and requires `s.length ≤ 3` and `p.length ≤ 3` for its correctness proof. -/
@[inline] def fdecFast (tbl : NatBST (List (List (Fin 5)))) (u : List (Fin 5)) : List (List (Fin 5)) :=
  match tbl.lookup (packB5 u) with
  | some r => r
  | none => fdec u

@[inline] def cylFast (tbl : NatBST (ZIv × ZPhiS)) (w : List (Fin 5)) : ZIv × ZPhiS :=
  match tbl.lookup (packB5 w) with
  | some r => r
  | none => cyl w

@[inline] def tauDecFast (tbl : NatBST (List (List (Fin 5)))) (u : List Bool) : List (List (Fin 5)) :=
  match tbl.lookup (packBin u) with
  | some r => r
  | none => tauDec u

@[inline] def packASP (a s p : List Bool) : Nat :=
  (packBin a <<< 10) ||| (packBin s <<< 5) ||| packBin p

@[inline] def domMS0Fast (tbl : NatBST (ZIv × ZIv)) (a s p : List Bool) : ZIv × ZIv :=
  match tbl.lookup (packASP a s p) with
  | some r => r
  | none => (domMEnds a s p [] [], domSEnds a s p [] [])

def domForSlot0FastGo (tbl : NatBST (ZIv × ZIv)) (k : Nat) (s p : List Bool)
    (idx : Nat) (acc : ZIv) : List (List Bool) → ZIv
  | [] => acc
  | a :: rest =>
    if acc.isEmpty then ZIv.empty
    else
      let pair := domMS0Fast tbl a s p
      let d := if idx < k then pair.1 else pair.2
      domForSlot0FastGo tbl k s p (idx + 1) (ZIv.inter acc d) rest

def domForSlot0Fast (tbl : NatBST (ZIv × ZIv)) (tup : List (List Bool)) (k : Nat) (s p : List Bool) : ZIv :=
  domForSlot0FastGo tbl k s p 0 ZIv.fullDiff tup

/-- Check a slice of `tt4List` by ruling out each `(tup, k, s, p)` at end length 0 or 2. -/
def checkCase1Slice (domTbl : NatBST (ZIv × ZIv)) (ends2 : List (List (Fin 5)))
    (tt4Slice : List (List (List Bool))) : Bool :=
  tt4Slice.all fun tup =>
    (List.range 5).all fun k =>
      typesTau.all fun (s, p) =>
        if (domForSlot0Fast domTbl tup k s p).isEmpty then true
        else
          ends2.all fun af =>
            ends2.all fun al =>
              (domForSlot tup k s p af al).isEmpty

/-- Explicit length-3 long word triples `(s, w, p)` in `U` (`|X| = 3`, `|s ++ tau(w) ++ p| ≥ 16`). -/
def len3LongTriples : List (List Bool × List (Fin 5) × List Bool) :=
  [ ([false, false, true], [d0, d1, d2], [true, false, false]),
    ([true, false, true],  [d0, d1, d2], [true, false, false]),
    ([true, true, false],  [d1, d0, d1], [false, true, true]) ]

/-- For `w ∈ genFacsB5 3` and `(s, p) ∈ typesTau` with `|s ++ tau(w) ++ p| ≥ 16`,
check membership of `(s, w, p)` in `len3LongTriples` whenever some `l ∈ tauLcov s` and
`r ∈ tauRcov p` give `cylNonEmpty (l ++ w ++ r)`. -/
def checkLen3Classification : Bool :=
  (genFacsB5 3).all fun w =>
    typesTau.all fun (s, p) =>
      let u := s ++ applyC tauC w ++ p
      if u.length < 16 then true
      else
        let valid := (tauLcov s).any fun l => (tauRcov p).any fun r => cylNonEmpty (l ++ w ++ r)
        !valid || len3LongTriples.contains (s, w, p)

def checkLen3NoCase2Go (s : List Bool) (w : List (Fin 5)) (p : List Bool) (k : Nat)
    (idx : Nat) : List (List Bool) → Bool
  | [] => false
  | a :: rest =>
    let ok :=
      if idx < k then
        (tauLcov (a ++ s)).any fun l => (tauRcov (p ++ a)).any fun r => cylNonEmpty (l ++ w ++ r)
      else
        (tauLcov s).any fun l => (tauRcov p).any fun r =>
          (tauDec (p ++ a ++ s)).any fun c => cylNonEmpty (l ++ w ++ c ++ w ++ r)
    if !ok then true else checkLen3NoCase2Go s w p k (idx + 1) rest

/-- Direct `cyl` exclusion: none of the 3 `|X| = 3` long words completes any `tup ∈ tt3List` to `TT 4`! -/
def checkLen3NoCase2 (tt3List : List (List (List Bool))) : Bool :=
  len3LongTriples.all fun (s, w, p) =>
    tt3List.all fun tup =>
      (List.range 4).all fun k =>
        checkLen3NoCase2Go s w p k 0 tup

/-- Check if Case 2 state `(tup, pX, pY, s1, p1, s2, p2, c12, c21)` with boundary ends
`(af1, al1, af2, al2)` is feasible under `prop2Feasible`. -/
def case2Feasible (tup : List (List Bool)) (pX pY : Nat)
    (s1 p1 s2 p2 : List Bool) (c12 c21 af1 al1 af2 al2 : List (Fin 5)) : Bool :=
  let caf1 := (cyl af1).1; let lal1 := lcyl al1
  let caf2 := (cyl af2).1; let lal2 := lcyl al2
  let Ls1 := ZIv.hull ((tauLcov s1).map fun l => ZIv.inter (lcyl l) caf1)
  let Rp1 := ZIv.hull ((tauRcov p1).map fun r => ZIv.inter (cyl r).1 lal1)
  let (C12raw, l12) := cyl c12
  let (C21raw, l21) := cyl c21
  let C12 := ZIv.inter C12raw lal1
  let L12 := ZIv.inter (C12raw.addPt l12) caf2
  let C21 := ZIv.inter C21raw lal2
  let L21 := ZIv.inter (C21raw.addPt l21) caf1
  if Ls1.isEmpty || Rp1.isEmpty || C12.isEmpty || L12.isEmpty || C21.isEmpty || L21.isEmpty then false
  else
    let B1 := ZIv.inter (ZIv.sub C12 Ls1) (ZIv.sub Rp1 L21)
    let B2 := ZIv.sub C21 L12
    let dIv := ZIv.inter (ZIv.sub L21 Ls1) (ZIv.sub Rp1 C12)
    if B1.isEmpty || B2.isEmpty || dIv.isEmpty then false
    else
      let IX := ZIv.inter B1 (domForSlot tup pX s1 p1 af1 al1)
      if IX.isEmpty then false
      else
        let IY := ZIv.inter B2 (domForSlot tup pY s2 p2 af2 al2)
        if IY.isEmpty then false
        else prop2Feasible IX IY (ZPhiS.add l12 l21) dIv

/-- Fast `end_len = 0` check using cached `domTbl` for `IX` and `IY`. -/
def case2Feasible0Fast (domTbl : NatBST (ZIv × ZIv)) (tup : List (List Bool)) (pX pY : Nat)
    (s1 p1 s2 p2 : List Bool) (c12 c21 : List (Fin 5)) : Bool :=
  let Ls1 := ZIv.hull ((tauLcov s1).map lcyl)
  let Rp1 := ZIv.hull ((tauRcov p1).map fun r => (cyl r).1)
  let (C12, l12) := cyl c12
  let (C21, l21) := cyl c21
  let L12 := C12.addPt l12
  let L21 := C21.addPt l21
  if Ls1.isEmpty || Rp1.isEmpty || C12.isEmpty || L12.isEmpty || C21.isEmpty || L21.isEmpty then false
  else
    let B1 := ZIv.inter (ZIv.sub C12 Ls1) (ZIv.sub Rp1 L21)
    let B2 := ZIv.sub C21 L12
    let dIv := ZIv.inter (ZIv.sub L21 Ls1) (ZIv.sub Rp1 C12)
    if B1.isEmpty || B2.isEmpty || dIv.isEmpty then false
    else
      let IX := ZIv.inter B1 (domForSlot0Fast domTbl tup pX s1 p1)
      if IX.isEmpty then false
      else
        let IY := ZIv.inter B2 (domForSlot0Fast domTbl tup pY s2 p2)
        if IY.isEmpty then false
        else prop2Feasible IX IY (ZPhiS.add l12 l21) dIv

/-- Incremental `end_len = 0 → 2 → 3 → 4` killer for a single Case 2 configuration! -/
def killCase2Config (domTbl : NatBST (ZIv × ZIv)) (ends2 : List (List (Fin 5)))
    (tup : List (List Bool)) (pX pY : Nat)
    (s1 p1 s2 p2 : List Bool) (c12 c21 : List (Fin 5)) : Bool :=
  if !case2Feasible0Fast domTbl tup pX pY s1 p1 s2 p2 c12 c21 then true
  else
    let stepGrow (prev : List (List (Fin 5) × List (Fin 5))) : List (List (Fin 5) × List (Fin 5)) :=
      prev.flatMap fun (af, al) =>
        allFin5.flatMap fun a =>
          let af' := af ++ [a]
          if !cylNonEmpty af' then []
          else
            allFin5.filterMap fun b =>
              let al' := b :: al
              if !cylNonEmpty al' then none else some (af', al')
    let filterX (pairs : List (List (Fin 5) × List (Fin 5))) :=
      pairs.filter fun (af1, al1) =>
        !(domForSlot tup pX s1 p1 af1 al1).isEmpty &&
        !(ZIv.inter (cyl c12).1 (lcyl al1)).isEmpty &&
        !(ZIv.inter (lcyl c21) (cyl af1).1).isEmpty
    let filterY (pairs : List (List (Fin 5) × List (Fin 5))) :=
      pairs.filter fun (af2, al2) =>
        !(domForSlot tup pY s2 p2 af2 al2).isEmpty &&
        !(ZIv.inter (lcyl c12) (cyl af2).1).isEmpty &&
        !(ZIv.inter (cyl c21).1 (lcyl al2)).isEmpty
    let vx2 := filterX (ends2.flatMap fun af => ends2.map fun al => (af, al))
    let vy2 := filterY (ends2.flatMap fun af => ends2.map fun al => (af, al))
    vx2.all fun (af1, al1) =>
      vy2.all fun (af2, al2) =>
        if !case2Feasible tup pX pY s1 p1 s2 p2 c12 c21 af1 al1 af2 al2 then true
        else
          let vx3 := filterX (stepGrow [(af1, al1)])
          let vy3 := filterY (stepGrow [(af2, al2)])
          vx3.all fun (af1', al1') =>
            vy3.all fun (af2', al2') =>
              if !case2Feasible tup pX pY s1 p1 s2 p2 c12 c21 af1' al1' af2' al2' then true
              else
                let vx4 := filterX (stepGrow [(af1', al1')])
                let vy4 := filterY (stepGrow [(af2', al2')])
                vx4.all fun (af1'', al1'') =>
                  vy4.all fun (af2'', al2'') =>
                    !case2Feasible tup pX pY s1 p1 s2 p2 c12 c21 af1'' al1'' af2'' al2''

def checkCase2Slice (domTbl : NatBST (ZIv × ZIv)) (tauDecTbl : NatBST (List (List (Fin 5))))
    (ends2 : List (List (Fin 5))) (tt3Slice : List (List (List Bool))) : Bool :=
  tt3Slice.all fun tup =>
    let valids := (List.range 4).map fun p =>
      typesTau.filter fun (s, pt) => !(domForSlot0Fast domTbl tup p s pt).isEmpty
    (List.range 4).all fun pX =>
      let validX := valids.getD pX []
      (List.range 4).all fun pY =>
        if pY < pX then true
        else
          let validY := valids.getD pY []
          validX.all fun (s1, p1) =>
            validY.all fun (s2, p2) =>
              let c12s := tauDecFast tauDecTbl (p1 ++ s2)
              let c21s := tauDecFast tauDecTbl (p2 ++ s1)
              if c12s.isEmpty || c21s.isEmpty then true
              else
                c12s.all fun c12 =>
                  c21s.all fun c21 =>
                    killCase2Config domTbl ends2 tup pX pY s1 p1 s2 p2 c12 c21

/-! ### Cert B6: `TT3_long` (3-var `K0 = 2` closure + `br6` bases + `bc0` 2-var `K2 = 6` closure) -/

/-- Pack 6 bridges (each `≤ 3` letters, 9 bits each = 54 bits). -/
@[inline] def packBr6 (c01a c01b c02a c02b c12a c12b : List (Fin 5)) : Nat :=
  (packB5 c01a <<< 45) ||| (packB5 c01b <<< 36) ||| (packB5 c02a <<< 27) |||
  (packB5 c02b <<< 18) ||| (packB5 c12a <<< 9)  ||| packB5 c12b

/-- Pack 3-var state `(c01a..c12b, l0Id, r0Id)` (`l0Id, r0Id < 32` → 5 bits each; total 64 bits). -/
@[inline] def packS3 (c01a c01b c02a c02b c12a c12b : List (Fin 5)) (l0Id r0Id : Nat) : Nat :=
  (packBr6 c01a c01b c02a c02b c12a c12b <<< 10) ||| (l0Id <<< 5) ||| r0Id

/-- Verify `l0Init` maps every `s0 ∈ sListTau` to a valid `l0Sets` index covering `(tauLcov s0).map (takeLast 2)`. -/
def checkL0Init (l0Sets : List (List (List (Fin 5)))) (l0Init : List Bool → Nat) : Bool :=
  sListTau.all fun s0 =>
    let id := l0Init s0
    id < l0Sets.length &&
    (tauLcov s0).all fun w => (l0Sets.getD id []).contains (takeLast 2 w)

/-- Verify `r0Init` maps every `p0 ∈ pListTau` to a valid `r0Sets` index covering `(tauRcov p0).map (List.take 2)`. -/
def checkR0Init (r0Sets : List (List (List (Fin 5)))) (r0Init : List Bool → Nat) : Bool :=
  pListTau.all fun p0 =>
    let id := r0Init p0
    id < r0Sets.length &&
    (tauRcov p0).all fun w => (r0Sets.getD id []).contains (w.take 2)

/-- Verify `l0Step` maps every `(id, s0)` to a `l0Sets` set containing every `takeLast 2 w` (`w ∈ flcov (l ++ s0)`). -/
def checkL0Step (l0Sets : List (List (List (Fin 5)))) (l0Step : Nat → List (Fin 5) → Nat) : Bool :=
  (List.range l0Sets.length).all fun id =>
    ([[], [1], [3]] : List (List (Fin 5))).all fun s0 =>
      let nid := l0Step id s0
      (l0Sets.getD id []).all fun l =>
        (flcov (l ++ s0)).all fun w => (l0Sets.getD nid []).contains (takeLast 2 w)

/-- Verify `r0Step` maps every `(id, p0)` to a `r0Sets` set containing every `w.take 2` (`w ∈ frcov (p0 ++ r)`). -/
def checkR0Step (r0Sets : List (List (List (Fin 5)))) (r0Step : Nat → List (Fin 5) → Nat) : Bool :=
  (List.range r0Sets.length).all fun id =>
    ([[], [0], [2]] : List (List (Fin 5))).all fun p0 =>
      let nid := r0Step id p0
      (r0Sets.getD id []).all fun r =>
        (frcov (p0 ++ r)).all fun w => (r0Sets.getD nid []).contains (w.take 2)

/-- Pack `bc0_init` state `(L1, R1, L2, R2, c12a, c12b)` (`|L|, |R| ≤ 10` → 30 bits each; 138 bits). -/
@[inline] def packBC0 (l1 r1 l2 r2 c12a c12b : List (Fin 5)) : Nat :=
  (packB5 l1 <<< 108) ||| (packB5 r1 <<< 78) ||| (packB5 l2 <<< 48) |||
  (packB5 r2 <<< 18)  ||| (packB5 c12a <<< 9) ||| packB5 c12b

/-- Pack `s2` state `(L1, R1, L2, R2, c12a, c12b)` (`|L|, |R| ≤ 6` → 18 bits each; 90 bits). -/
@[inline] def packS2 (l1 r1 l2 r2 c12a c12b : List (Fin 5)) : Nat :=
  (packB5 l1 <<< 72) ||| (packB5 r1 <<< 54) ||| (packB5 l2 <<< 36) |||
  (packB5 r2 <<< 18) ||| (packB5 c12a <<< 9) ||| packB5 c12b

def feasible8Fast (cylTbl : NatBST (ZIv × ZPhiS))
    (c01a c01b c02a c02b c12a c12b : List (Fin 5)) (iL0 iR0 : ZIv) : Bool :=
  let (C01a, l01a) := cylFast cylTbl c01a; let (C01b, l01b) := cylFast cylTbl c01b
  let (C02a, l02a) := cylFast cylTbl c02a; let (C02b, l02b) := cylFast cylTbl c02b
  let (C12a, l12a) := cylFast cylTbl c12a; let (C12b, l12b) := cylFast cylTbl c12b
  if iL0.isEmpty || iR0.isEmpty || C01a.isEmpty || C01b.isEmpty ||
     C02a.isEmpty || C02b.isEmpty || C12a.isEmpty || C12b.isEmpty then false
  else
    let L01a := C01a.addPt l01a; let L01b := C01b.addPt l01b
    let L02a := C02a.addPt l02a; let L02b := C02b.addPt l02b
    let L12a := C12a.addPt l12a; let L12b := C12b.addPt l12b
    let cp01 := ZPhiS.add l01a l01b
    let cp02 := ZPhiS.add l02a l02b
    let cp12 := ZPhiS.add l12a l12b
    let dom0 := ZIv.inter (ZIv.inter (ZIv.sub C01a iL0) (ZIv.sub iR0 L01b))
                          (ZIv.inter (ZIv.sub C02a iL0) (ZIv.sub iR0 L02b))
    let dom1 := ZIv.inter (ZIv.sub C01b L01a)
                          (ZIv.inter (ZIv.sub C12a ZIv.fullJ) (ZIv.sub ZIv.fullJ L12b))
    let dom2 := ZIv.inter (ZIv.sub C02b L02a) (ZIv.sub C12b L12a)
    let d01  := ZIv.inter (ZIv.sub L01b iL0) (ZIv.sub iR0 C01a)
    let d02  := ZIv.inter (ZIv.sub L02b iL0) (ZIv.sub iR0 C02a)
    let d12  := ZIv.inter (ZIv.sub L12b ZIv.fullJ) (ZIv.sub ZIv.fullJ C12a)
    if dom0.isEmpty || dom1.isEmpty || dom2.isEmpty || d01.isEmpty || d02.isEmpty || d12.isEmpty then false
    else
      let lb0 := ZPhiS.maxB (ZPhiS.maxB (ZIv.minDist iL0 L01b) (ZIv.minDist iL0 L02b))
                  (ZPhiS.maxB (ZIv.minDist L01b L02b)
                    (ZPhiS.maxB (ZIv.minDist iR0 C01a)
                      (ZPhiS.maxB (ZIv.minDist iR0 C02a) (ZIv.minDist C01a C02a))))
      let lb1 := ZPhiS.maxB (ZIv.minDist L01a L12b) (ZIv.minDist C01b C12a)
      let lb2 := ZPhiS.maxB (ZIv.minDist L02a L12a) (ZIv.minDist C02b C12b)
      prop3Feasible dom0 dom1 dom2 cp01 d01 cp02 d02 cp12 d12 lb0 lb1 lb2

def feasible8 (c01a c01b c02a c02b c12a c12b : List (Fin 5))
    (l0s r0s : List (List (Fin 5))) : Bool :=
  let iL0 := ZIv.hull (l0s.map lcyl)
  let iR0 := ZIv.hull (r0s.map fun r => (cyl r).1)
  feasible8Fast .leaf c01a c01b c02a c02b c12a c12b iL0 iR0

def feasible2Var (l1 r1 l2 r2 c12a c12b : List (Fin 5)) : Bool :=
  let iL1 := lcyl l1; let iR1 := (cyl r1).1
  let iL2 := lcyl l2; let iR2 := (cyl r2).1
  let (C12a, l12a) := cyl c12a; let (C12b, l12b) := cyl c12b
  if iL1.isEmpty || iR1.isEmpty || iL2.isEmpty || iR2.isEmpty || C12a.isEmpty || C12b.isEmpty then false
  else
    let L12a := C12a.addPt l12a; let L12b := C12b.addPt l12b
    let cp12 := ZPhiS.add l12a l12b
    let I1 := ZIv.inter (ZIv.sub iR1 iL1) (ZIv.inter (ZIv.sub C12a ZIv.fullJ) (ZIv.sub ZIv.fullJ L12b))
    let I2 := ZIv.inter (ZIv.sub iR2 iL2) (ZIv.sub C12b L12a)
    let d12 := ZIv.inter (ZIv.sub L12b ZIv.fullJ) (ZIv.sub ZIv.fullJ C12a)
    if I1.isEmpty || I2.isEmpty || d12.isEmpty then false
    else
      let lb1 := ZPhiS.maxB (ZIv.minDist iL1 L12b) (ZIv.minDist iR1 C12a)
      let lb2 := ZPhiS.maxB (ZIv.minDist iL2 L12a) (ZIv.minDist iR2 C12b)
      prop2Feasible I1 I2 cp12 d12 lb1 lb2

/-- Verify every feasible `init8` state (from `tau` `typesTau` slice for `t0`) is in `s3Tree`. -/
def checkInit8Slice (cylTbl : NatBST (ZIv × ZPhiS)) (tauDecTbl : NatBST (List (List (Fin 5))))
    (l0Hulls r0Hulls : List ZIv) (l0Init r0Init : List Bool → Nat) (s3Tree : NatBST Bool)
    (t0Slice : List (List Bool × List Bool)) : Bool :=
  t0Slice.all fun (s0, p0) =>
    let lId := l0Init s0
    let rId := r0Init p0
    let iL0 := l0Hulls.getD lId ZIv.empty
    let iR0 := r0Hulls.getD rId ZIv.empty
    typesTau.all fun (s1, p1) =>
      let c01as := tauDecFast tauDecTbl (p0 ++ s1)
      let c01bs := tauDecFast tauDecTbl (p1 ++ s0)
      if c01as.isEmpty || c01bs.isEmpty then true
      else
        typesTau.all fun (s2, p2) =>
          let c02as := tauDecFast tauDecTbl (p0 ++ s2)
          let c02bs := tauDecFast tauDecTbl (p2 ++ s0)
          let c12as := tauDecFast tauDecTbl (p1 ++ s2)
          let c12bs := tauDecFast tauDecTbl (p2 ++ s1)
          if c02as.isEmpty || c02bs.isEmpty || c12as.isEmpty || c12bs.isEmpty then true
          else
            c01as.all fun c01a =>
              c01bs.all fun c01b =>
                c02as.all fun c02a =>
                  c02bs.all fun c02b =>
                    c12as.all fun c12a =>
                      c12bs.all fun c12b =>
                        (c01a.length ≤ 3 && c01b.length ≤ 3 && c02a.length ≤ 3 &&
                         c02b.length ≤ 3 && c12a.length ≤ 3 && c12b.length ≤ 3 &&
                         (s3Tree.lookup (packS3 c01a c01b c02a c02b c12a c12b lId rId)).isSome) ||
                          !feasible8Fast cylTbl c01a c01b c02a c02b c12a c12b iL0 iR0

/-- Type alias for a 3-var state `(c01a, c01b, c02a, c02b, c12a, c12b, l0Id, r0Id, inD1)`. -/
abbrev S3Entry :=
  List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5) ×
  List (Fin 5) × List (Fin 5) × Nat × Nat × Bool

/-- Intersect the two context bounds for a nonempty `X2` with `|s0 + v| < abs0` and
`|s1 + v| < abs1`. Discard the interval if neither sign permits `lb < |v| < jSpan`.
Otherwise keep the entire intersection. -/
def x2IvCheck (l0 r0 l1 r1 : List (Fin 5)) (abs0 s0 abs1 s1 : ZPhiS) : ZIv :=
  let iL0 := lcyl l0; let iR0 := (cyl r0).1
  let iL1 := lcyl l1; let iR1 := (cyl r1).1
  if iL0.isEmpty || iR0.isEmpty || iL1.isEmpty || iR1.isEmpty then ZIv.empty
  else
    let D0 := ZIv.inter (ZIv.sub iR0 iL0) (ZIv.sub iR1 iL1)
    let D1 := ZIv.inter D0 ⟨ZPhiS.sub (ZPhiS.neg abs0) s0, ZPhiS.sub abs0 s0⟩
    let D2 := ZIv.inter D1 ⟨ZPhiS.sub (ZPhiS.neg abs1) s1, ZPhiS.sub abs1 s1⟩
    if D2.isEmpty then ZIv.empty
    else
      let lb := ZPhiS.maxB (ZIv.minDist iL0 iL1) (ZIv.minDist iR0 iR1)
      let Dp := ZIv.inter D2 ⟨lb, ZPhiS.jSpan⟩
      let Dn := ZIv.inter D2 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩
      if Dp.isEmpty && Dn.isEmpty then ZIv.empty else D2

/-- 100% sound 1-variable `fB5`-desub killer for `L0 X2 R0`, `L1 X2 R1`, `λ'(X2) ∈ D`,
propagating `D` exactly via `λ'(X2') = -φ · (λ'(X2) - λ'(s) - λ'(p))`. -/
def killX2Desub : Nat → List (Fin 5) → List (Fin 5) → List (Fin 5) → List (Fin 5) → ZIv → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, l0, r0, l1, r1, D =>
    shortsB5.all (fun x2 =>
      let (_, lx) := cyl x2
      if !(ZPhiS.ltB D.lo lx && ZPhiS.ltB lx D.hi) then true
      else !cylNonEmpty (l0 ++ x2 ++ r0) || !cylNonEmpty (l1 ++ x2 ++ r1)) &&
    typesB5.all fun (s, p) =>
      let l0s := flcov (l0 ++ s)
      let r0s := frcov (p ++ r0)
      let l1s := flcov (l1 ++ s)
      let r1s := frcov (p ++ r1)
      if l0s.isEmpty || r0s.isEmpty || l1s.isEmpty || r1s.isEmpty then true
      else
        let shsp := ZPhiS.add (cyl s).2 (cyl p).2
        let Dsub : ZIv := ⟨ZPhiS.mulNegPhi (ZPhiS.sub D.hi shsp), ZPhiS.mulNegPhi (ZPhiS.sub D.lo shsp)⟩
        l0s.all fun nl0 =>
          r0s.all fun nr0 =>
            l1s.all fun nl1 =>
              r1s.all fun nr1 =>
                let iL0 := lcyl nl0; let iR0 := (cyl nr0).1
                let iL1 := lcyl nl1; let iR1 := (cyl nr1).1
                let D2 := ZIv.inter Dsub (ZIv.inter (ZIv.sub iR0 iL0) (ZIv.sub iR1 iL1))
                if D2.isEmpty then true
                else
                  let lb := ZPhiS.maxB (ZIv.minDist iL0 iL1) (ZIv.minDist iR0 iR1)
                  let Dp := ZIv.inter D2 ⟨lb, ZPhiS.jSpan⟩
                  let Dn := ZIv.inter D2 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩
                  if Dp.isEmpty && Dn.isEmpty then true
                  else killX2Desub fuel nl0 nr0 nl1 nr1 D2

/-- Verify closure + `br6` projection + `Base X1 < 6` + `bc0_init` projection for a slice of `s3Tree`. -/
def checkS3Slice (cylTbl : NatBST (ZIv × ZPhiS)) (fdecTbl : NatBST (List (List (Fin 5))))
    (l0Sets r0Sets : List (List (List (Fin 5)))) (l0Hulls r0Hulls : List ZIv)
    (l0Step r0Step : Nat → List (Fin 5) → Nat)
    (sSolsTree : NatBST (List (List (Fin 5))))
    (s3Tree : NatBST Bool) (br6Tree : NatBST Unit) (bc0Tree : NatBST Unit)
    (slice : List S3Entry) : Bool :=
  slice.all fun (c01a, c01b, c02a, c02b, c12a, c12b, l0Id, r0Id, inD1) =>
    let l0s := l0Sets.getD l0Id []
    let r0s := r0Sets.getD r0Id []
    -- 1. Length bounds, s3Tree match, and br6Tree projection
    c01a.length ≤ 3 && c01b.length ≤ 3 && c02a.length ≤ 3 &&
    c02b.length ≤ 3 && c12a.length ≤ 3 && c12b.length ≤ 3 &&
    l0Id < l0Sets.length && r0Id < r0Sets.length &&
    (s3Tree.lookup (packS3 c01a c01b c02a c02b c12a c12b l0Id r0Id) == some inD1) &&
    (br6Tree.lookup (packBr6 c01a c01b c02a c02b c12a c12b)).isSome &&
    -- 2. Base case X1 < 6 (100% sound IET + exact -φ fB5-desub across independent (l0a,r0a), (l0b,r0b))
    shortsB5.all (fun x1 =>
      let s0 := getSSols sSolsTree (c01a ++ x1 ++ c01b)
      if s0.isEmpty then true
      else
        let lx1 := (cyl x1).2
        let abs1 := ZPhiS.absB lx1
        let s1 := ZPhiS.add lx1 (ZPhiS.add (cylFast cylTbl c12a).2 (cylFast cylTbl c12b).2)
        s0.all fun x0 =>
          if l0s.all (fun l0a => r0s.all fun r0a =>
              !cylNonEmpty (l0a ++ x0 ++ c01a ++ x1 ++ c01b ++ x0 ++ r0a)) then true
          else
            let lx0 := (cyl x0).2
            let abs0 := ZPhiS.absB lx0
            let s0p := ZPhiS.add lx0 (ZPhiS.add (cylFast cylTbl c02a).2 (cylFast cylTbl c02b).2)
            let L1 := x1 ++ c12a
            let R1 := c12b ++ x1
            l0s.all fun l0b =>
              r0s.all fun r0b =>
                let L0 := l0b ++ x0 ++ c02a
                let R0 := c02b ++ x0 ++ r0b
                let D := x2IvCheck L0 R0 L1 R1 abs0 s0p abs1 s1
                if D.isEmpty then true
                else killX2Desub 5 L0 R0 L1 R1 D) &&
    -- 3. Base case X0 < 6 goes into bc0Tree (or infeasible) across independent (l0a,r0a) x (l0b,r0b)
    shortsB5.all (fun x0 =>
      if !inD1 && x0.length < 3 then true
      else
        let v1 := l0s.flatMap fun l0a =>
          let l1 := l0a ++ x0 ++ c01a
          if !cylNonEmpty l1 then []
          else r0s.filterMap fun r0a =>
            let r1 := c01b ++ x0 ++ r0a
            if !cylNonEmpty r1 then none else some (l1, r1)
        if v1.isEmpty then true
        else
          let v2 := l0s.flatMap fun l0b =>
            let l2 := l0b ++ x0 ++ c02a
            if !cylNonEmpty l2 then []
            else r0s.filterMap fun r0b =>
              let r2 := c02b ++ x0 ++ r0b
              if !cylNonEmpty r2 then none else some (l2, r2)
          v1.all fun (l1, r1) =>
            v2.all fun (l2, r2) =>
              (bc0Tree.lookup (packBC0 l1 r1 l2 r2 c12a c12b)).isSome ||
                !feasible2Var l1 r1 l2 r2 c12a c12b) &&
    -- 4. All deterministic fB5 children are in s3Tree (with inD1 = true) or infeasible!
    typesB5.all fun (s0, p0) =>
      let nlId := l0Step l0Id s0
      let nrId := r0Step r0Id p0
      let iL0 := l0Hulls.getD nlId ZIv.empty
      let iR0 := r0Hulls.getD nrId ZIv.empty
      if iL0.isEmpty || iR0.isEmpty then true
      else
        typesB5.all fun (s1, p1) =>
          let d01a := fdecFast fdecTbl (p0 ++ c01a ++ s1)
          let d01b := fdecFast fdecTbl (p1 ++ c01b ++ s0)
          if d01a.isEmpty || d01b.isEmpty then true
          else
            typesB5.all fun (s2, p2) =>
              let d02a := fdecFast fdecTbl (p0 ++ c02a ++ s2)
              let d02b := fdecFast fdecTbl (p2 ++ c02b ++ s0)
              let d12a := fdecFast fdecTbl (p1 ++ c12a ++ s2)
              let d12b := fdecFast fdecTbl (p2 ++ c12b ++ s1)
              if d02a.isEmpty || d02b.isEmpty || d12a.isEmpty || d12b.isEmpty then true
              else
                d01a.all fun x01a =>
                  d01b.all fun x01b =>
                    d02a.all fun x02a =>
                      d02b.all fun x02b =>
                        d12a.all fun x12a =>
                          d12b.all fun x12b =>
                            (x01a.length ≤ 3 && x01b.length ≤ 3 && x02a.length ≤ 3 &&
                             x02b.length ≤ 3 && x12a.length ≤ 3 && x12b.length ≤ 3 &&
                             s3Tree.lookup (packS3 x01a x01b x02a x02b x12a x12b nlId nrId) == some true) ||
                              !feasible8Fast cylTbl x01a x01b x02a x02b x12a x12b iL0 iR0

abbrev Br6Entry :=
  List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5)

/-- Verify Base Case `X2 < 6` has ZERO solutions across a `br6` slice! -/
def checkBr6X2Slice (sSolsTree : NatBST (List (List (Fin 5))))
    (slice : List Br6Entry) : Bool :=
  slice.all fun (c01a, c01b, c02a, c02b, c12a, c12b) =>
    c01a.length ≤ 3 && c01b.length ≤ 3 && c02a.length ≤ 3 &&
    c02b.length ≤ 3 && c12a.length ≤ 3 && c12b.length ≤ 3 &&
    shortsB5.all fun x2 =>
      let s0 := getSSols sSolsTree (c02a ++ x2 ++ c02b)
      if s0.isEmpty then true
      else
        let s1 := getSSols sSolsTree (c12a ++ x2 ++ c12b)
        if s1.isEmpty then true
        else
          s0.all fun x0 =>
            s1.all fun x1 =>
              !cylNonEmpty (x0 ++ c01a ++ x1 ++ c01b ++ x0)

/-- Verify 1-step `fB5`-desub of `bc0_init` slice lands in `s2Tree` (with `K2 = 6`). -/
def checkBC0ToS2Slice (fdecTbl : NatBST (List (List (Fin 5))))
    (s2Tree : NatBST Unit) (slice : List Br6Entry) : Bool :=
  slice.all fun (l1, r1, l2, r2, c12a, c12b) =>
    l1.length ≤ 10 && r1.length ≤ 10 && l2.length ≤ 10 && r2.length ≤ 10 &&
    c12a.length ≤ 3 && c12b.length ≤ 3 &&
    typesB5.all fun (s1, p1) =>
      let l1s := (flcov (l1 ++ s1)).map (takeLast 6)
      let r1s := (frcov (p1 ++ r1)).map (List.take 6)
      if l1s.isEmpty || r1s.isEmpty then true
      else
        typesB5.all fun (s2, p2) =>
          let d12a := fdecFast fdecTbl (p1 ++ c12a ++ s2)
          let d12b := fdecFast fdecTbl (p2 ++ c12b ++ s1)
          if d12a.isEmpty || d12b.isEmpty then true
          else
            let l2s := (flcov (l2 ++ s2)).map (takeLast 6)
            let r2s := (frcov (p2 ++ r2)).map (List.take 6)
            if l2s.isEmpty || r2s.isEmpty then true
            else
              l1s.all fun nl1 =>
                r1s.all fun nr1 =>
                  l2s.all fun nl2 =>
                    r2s.all fun nr2 =>
                      d12a.all fun n12a =>
                        d12b.all fun n12b =>
                          (n12a.length ≤ 3 && n12b.length ≤ 3 &&
                           (s2Tree.lookup (packS2 nl1 nr1 nl2 nr2 n12a n12b)).isSome) ||
                            !feasible2Var nl1 nr1 nl2 nr2 n12a n12b

/-- 100% sound `X2` feasibility test for `s2` Base `X1 < 6`: `L2 X2 R2` and `x1 c12a X2 c12b x1`. -/
def x2SoundFeasS2 (l2 r2 x1 c12a c12b : List (Fin 5)) : Bool :=
  let iL0 := lcyl l2; let iR0 := (cyl r2).1
  let iL1 := lcyl (x1 ++ c12a); let iR1 := (cyl (c12b ++ x1)).1
  if iL0.isEmpty || iR0.isEmpty || iL1.isEmpty || iR1.isEmpty then false
  else
    let D0 := ZIv.inter (ZIv.sub iR0 iL0) (ZIv.sub iR1 iL1)
    let lx1 := (cyl x1).2
    let abs1 := ZPhiS.absB lx1
    let s1 := ZPhiS.add lx1 (ZPhiS.add (cyl c12a).2 (cyl c12b).2)
    let D1 := ZIv.inter D0 ⟨ZPhiS.sub (ZPhiS.neg abs1) s1, ZPhiS.sub abs1 s1⟩
    if D1.isEmpty then false
    else
      let lb := ZPhiS.maxB (ZIv.minDist iL0 iL1) (ZIv.minDist iR0 iR1)
      !(ZIv.inter D1 ⟨lb, ZPhiS.jSpan⟩).isEmpty ||
      !(ZIv.inter D1 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩).isEmpty

/-- Verify `s2Tree` slice: 0 `X1 < 6` hits (100% sound), 0 `X2 < 6` hits, AND closed under `fB5`-desub! -/
def checkS2Slice (fdecTbl : NatBST (List (List (Fin 5))))
    (sSolsTree : NatBST (List (List (Fin 5)))) (s2Tree : NatBST Unit)
    (slice : List Br6Entry) : Bool :=
  slice.all fun (l1, r1, l2, r2, c12a, c12b) =>
    l1.length ≤ 6 && r1.length ≤ 6 && l2.length ≤ 6 && r2.length ≤ 6 &&
    c12a.length ≤ 3 && c12b.length ≤ 3 &&
    -- Base X1 < 6 (100% sound):
    shortsB5.all (fun x1 =>
      if !cylNonEmpty (l1 ++ x1 ++ r1) then true
      else !x2SoundFeasS2 l2 r2 x1 c12a c12b) &&
    -- Base X2 < 6:
    shortsB5.all (fun x2 =>
      if !cylNonEmpty (l2 ++ x2 ++ r2) then true
      else
        (getSSols sSolsTree (c12a ++ x2 ++ c12b)).all fun x1 =>
          !cylNonEmpty (l1 ++ x1 ++ r1)) &&
    -- fB5 desub closure (K2 = 6):
    checkBC0ToS2Slice fdecTbl s2Tree [(l1, r1, l2, r2, c12a, c12b)]

theorem checkShort4ColSlice_drop_step (colTree : NatBST Nat) (shortAdjTree : NatBST (List Nat))
    (xs : List (List (Fin 5))) (a b : Nat)
    (h1 : checkShort4ColSlice colTree shortAdjTree ((xs.drop a).take b) = true)
    (h2 : checkShort4ColSlice colTree shortAdjTree (xs.drop (a + b)) = true) :
    checkShort4ColSlice colTree shortAdjTree (xs.drop a) = true := by
  unfold checkShort4ColSlice at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkShortTT34Keys_drop_step (shortAdjTree : NatBST (List Nat)) (tt3Tree tt4Tree : NatBST Unit)
    (xs : List Nat) (a b : Nat)
    (h1 : checkShortTT34Keys shortAdjTree tt3Tree tt4Tree ((xs.drop a).take b) = true)
    (h2 : checkShortTT34Keys shortAdjTree tt3Tree tt4Tree (xs.drop (a + b)) = true) :
    checkShortTT34Keys shortAdjTree tt3Tree tt4Tree (xs.drop a) = true := by
  unfold checkShortTT34Keys at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkInit8Slice_drop_step (cylTbl : NatBST (ZIv × ZPhiS))
    (tauDecTbl : NatBST (List (List (Fin 5))))
    (l0Hulls r0Hulls : List ZIv) (l0Init r0Init : List Bool → Nat) (s3Tree : NatBST Bool)
    (xs : List (List Bool × List Bool)) (a b : Nat)
    (h1 : checkInit8Slice cylTbl tauDecTbl l0Hulls r0Hulls l0Init r0Init s3Tree ((xs.drop a).take b) = true)
    (h2 : checkInit8Slice cylTbl tauDecTbl l0Hulls r0Hulls l0Init r0Init s3Tree (xs.drop (a + b)) = true) :
    checkInit8Slice cylTbl tauDecTbl l0Hulls r0Hulls l0Init r0Init s3Tree (xs.drop a) = true := by
  unfold checkInit8Slice at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkBr6X2Slice_drop_step (sSolsTree : NatBST (List (List (Fin 5))))
    (xs : List Br6Entry) (a b : Nat)
    (h1 : checkBr6X2Slice sSolsTree ((xs.drop a).take b) = true)
    (h2 : checkBr6X2Slice sSolsTree (xs.drop (a + b)) = true) :
    checkBr6X2Slice sSolsTree (xs.drop a) = true := by
  unfold checkBr6X2Slice at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkS2Slice_drop_step (fdecTbl : NatBST (List (List (Fin 5))))
    (sSolsTree : NatBST (List (List (Fin 5)))) (s2Tree : NatBST Unit)
    (xs : List Br6Entry) (a b : Nat)
    (h1 : checkS2Slice fdecTbl sSolsTree s2Tree ((xs.drop a).take b) = true)
    (h2 : checkS2Slice fdecTbl sSolsTree s2Tree (xs.drop (a + b)) = true) :
    checkS2Slice fdecTbl sSolsTree s2Tree (xs.drop a) = true := by
  unfold checkS2Slice at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkBC0ToS2Slice_drop_step (fdecTbl : NatBST (List (List (Fin 5))))
    (s2Tree : NatBST Unit) (xs : List Br6Entry) (a b : Nat)
    (h1 : checkBC0ToS2Slice fdecTbl s2Tree ((xs.drop a).take b) = true)
    (h2 : checkBC0ToS2Slice fdecTbl s2Tree (xs.drop (a + b)) = true) :
    checkBC0ToS2Slice fdecTbl s2Tree (xs.drop a) = true := by
  unfold checkBC0ToS2Slice at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkSSolsSlice_drop_step (sTree : NatBST (List (List (Fin 5))))
    (xs : List ((List (Fin 5) × List (Fin 5) × List (Fin 5)) × List (List (Fin 5)))) (a b : Nat)
    (h1 : checkSSolsSlice ((xs.drop a).take b) sTree = true)
    (h2 : checkSSolsSlice (xs.drop (a + b)) sTree = true) :
    checkSSolsSlice (xs.drop a) sTree = true := by
  unfold checkSSolsSlice at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

end XYXAvoid
