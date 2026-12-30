/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TT5Check

@[expose] public section

namespace XYXAvoid

/-!
# Fast Call-By-Value Pure-Kernel Certificate Checkers (`FastChecks`)

Zero-Mathlib certificate checkers engineered for Lean 4's pure-kernel `rfl` reducer
(zero `native_decide`, zero call-by-name thunk duplication):
1. `getSSolsFast` / `killX2DesubFast` / `checkS3SliceFast`: uses precomputed literal
   `shortsB5` / `typesB5` shift tables and direct pattern-match `l0At`/`r0At`/`l0HullsAt`/`r0HullsAt`,
   with constructor-matched `match` guards so every lookup evaluates strictly once.
2. `PreSlotData` / `withPreSlotAux` / `checkCase1SliceFast`: uses verified literal `PreSlotData`
   cache (`preSlotTbl`, 200 entries) and literal `ends2IvsLit`/`typesTauIvsLit` tables.
3. `evalCase2X` / `evalCase2Y` / `killCase2ConfigFast` / `checkCase2SliceFast`: strict
   constructor-forced X/Y factored Case 2 verifier using `preSlotTbl` and `cylSmallTbl`.
-/

/-! ### Part 1: Fast `S`-Solver Lookup, `killX2DesubFast`, and `checkS3SliceFast` -/

@[inline] def getSSolsFast (sTree : NatBST (List (List (Fin 5)))) (m : List (Fin 5)) :
    List (List (Fin 5)) :=
  match sTree.lookup (packSState [] m []) with
  | some sols => sols
  | none => []

/-- Fast `killX2Desub` using precomputed literal `(x2, (cyl x2).2)` and `(s, p, shsp)` lists
(provably equal to `killX2Desub`). -/
def killX2DesubFast (shortsSh : List (List (Fin 5) × ZPhiS))
    (typesSh : List (List (Fin 5) × List (Fin 5) × ZPhiS)) :
    Nat → List (Fin 5) → List (Fin 5) → List (Fin 5) → List (Fin 5) → ZIv → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, l0, r0, l1, r1, D =>
    shortsSh.all (fun (x2, lx) =>
      if !(ZPhiS.ltB D.lo lx && ZPhiS.ltB lx D.hi) then true
      else !cylNonEmpty (l0 ++ x2 ++ r0) || !cylNonEmpty (l1 ++ x2 ++ r1)) &&
    typesSh.all fun (s, p, shsp) =>
      match flcov (l0 ++ s) with
      | [] => true
      | l0s =>
        match frcov (p ++ r0) with
        | [] => true
        | r0s =>
          match flcov (l1 ++ s) with
          | [] => true
          | l1s =>
            match frcov (p ++ r1) with
            | [] => true
            | r1s =>
              let Dsub : ZIv := ⟨ZPhiS.mulNegPhi (ZPhiS.sub D.hi shsp), ZPhiS.mulNegPhi (ZPhiS.sub D.lo shsp)⟩
              l0s.all fun nl0 =>
                r0s.all fun nr0 =>
                  l1s.all fun nl1 =>
                    r1s.all fun nr1 =>
                      let iL0 := lcyl nl0; let iR0 := (cyl nr0).1
                      let iL1 := lcyl nl1; let iR1 := (cyl nr1).1
                      match ZIv.inter Dsub (ZIv.inter (ZIv.sub iR0 iL0) (ZIv.sub iR1 iL1)) with
                      | D2 =>
                        if D2.isEmpty then true
                        else
                          let lb := ZPhiS.maxB (ZIv.minDist iL0 iL1) (ZIv.minDist iR0 iR1)
                          let Dp := ZIv.inter D2 ⟨lb, ZPhiS.jSpan⟩
                          let Dn := ZIv.inter D2 ⟨ZPhiS.negSpan, ZPhiS.neg lb⟩
                          if Dp.isEmpty && Dn.isEmpty then true
                          else killX2DesubFast shortsSh typesSh fuel nl0 nr0 nl1 nr1 D2

/-- Fast strict `checkS3Slice`: zero `shortsB5` recomputation, zero `filterMap` double-eval,
direct pattern-match `l0At`/`r0At`/`l0HullsAt`/`r0HullsAt`, and `getSSolsFast`. -/
def checkS3SliceFast
    (cylTbl : NatBST (ZIv × ZPhiS)) (fdecTbl : NatBST (List (List (Fin 5))))
    (shortsSh : List (List (Fin 5) × ZPhiS)) (shortsAll shorts3 : List (List (Fin 5)))
    (typesSh : List (List (Fin 5) × List (Fin 5) × ZPhiS))
    (l0Len r0Len : Nat)
    (l0At r0At : Nat → List (List (Fin 5)))
    (l0HullsAt r0HullsAt : Nat → ZIv)
    (l0Step r0Step : Nat → List (Fin 5) → Nat)
    (sSolsTree : NatBST (List (List (Fin 5))))
    (s3Tree : NatBST Bool) (br6Tree : NatBST Unit) (bc0Tree : NatBST Unit)
    (slice : List S3Entry) : Bool :=
  slice.all fun (c01a, c01b, c02a, c02b, c12a, c12b, l0Id, r0Id, inD1) =>
    let l0s := l0At l0Id
    let r0s := r0At r0Id
    c01a.length ≤ 3 && c01b.length ≤ 3 && c02a.length ≤ 3 &&
    c02b.length ≤ 3 && c12a.length ≤ 3 && c12b.length ≤ 3 &&
    l0Id < l0Len && r0Id < r0Len &&
    (s3Tree.lookup (packS3 c01a c01b c02a c02b c12a c12b l0Id r0Id) == some inD1) &&
    (br6Tree.lookup (packBr6 c01a c01b c02a c02b c12a c12b)).isSome &&
    -- Step 2: Base X1 < 6
    shortsSh.all (fun (x1, lx1) =>
      match getSSolsFast sSolsTree (c01a ++ x1 ++ c01b) with
      | [] => true
      | s0 =>
        let abs1 := ZPhiS.absB lx1
        let s1 := ZPhiS.add lx1 (ZPhiS.add (cylFast cylTbl c12a).2 (cylFast cylTbl c12b).2)
        s0.all fun x0 =>
          if l0s.all (fun l0a =>
              if !cylNonEmpty (l0a ++ x0 ++ c01a) then true
              else r0s.all fun r0a =>
                !cylNonEmpty (c01b ++ x0 ++ r0a) ||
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
                match x2IvCheck L0 R0 L1 R1 abs0 s0p abs1 s1 with
                | ⟨loD, hiD⟩ =>
                  let D : ZIv := ⟨loD, hiD⟩
                  if D.isEmpty then true
                  else killX2DesubFast shortsSh typesSh 5 L0 R0 L1 R1 D) &&
    -- Step 3: Base X0 < 6 (zero filterMap double-eval!)
    (if inD1 then shortsAll else shorts3).all (fun x0 =>
      if !cylNonEmpty (x0 ++ c01a) || !cylNonEmpty (c01b ++ x0) ||
         !cylNonEmpty (x0 ++ c02a) || !cylNonEmpty (c02b ++ x0) then true
      else
        l0s.all fun l0a =>
          let l1 := l0a ++ x0 ++ c01a
          if !cylNonEmpty l1 then true
          else
            r0s.all fun r0a =>
              let r1 := c01b ++ x0 ++ r0a
              if !cylNonEmpty r1 then true
              else
                l0s.all fun l0b =>
                  let l2 := l0b ++ x0 ++ c02a
                  if !cylNonEmpty l2 then true
                  else
                    r0s.all fun r0b =>
                      let r2 := c02b ++ x0 ++ r0b
                      if !cylNonEmpty r2 then true
                      else
                        (bc0Tree.lookup (packBC0 l1 r1 l2 r2 c12a c12b)).isSome ||
                          !feasible2Var l1 r1 l2 r2 c12a c12b) &&
    -- Step 4: fB5 desub closure (constructor-forced fdecFast lookups!)
    typesSh.all fun (s0, p0, _) =>
      let nlId := l0Step l0Id s0
      let nrId := r0Step r0Id p0
      let iL0 := l0HullsAt nlId
      let iR0 := r0HullsAt nrId
      if iL0.isEmpty || iR0.isEmpty then true
      else
        typesSh.all fun (s1, p1, _) =>
          match fdecFast fdecTbl (p0 ++ c01a ++ s1) with
          | [] => true
          | d01a =>
            match fdecFast fdecTbl (p1 ++ c01b ++ s0) with
            | [] => true
            | d01b =>
              typesSh.all fun (s2, p2, _) =>
                match fdecFast fdecTbl (p0 ++ c02a ++ s2) with
                | [] => true
                | d02a =>
                  match fdecFast fdecTbl (p2 ++ c02b ++ s0) with
                  | [] => true
                  | d02b =>
                    match fdecFast fdecTbl (p1 ++ c12a ++ s2) with
                    | [] => true
                    | d12a =>
                      match fdecFast fdecTbl (p2 ++ c12b ++ s1) with
                      | [] => true
                      | d12b =>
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

/-! ### Part 2: Verified Literal `PreSlotData` Cache & `checkCase1SliceFast` -/

inductive PreSlotItem where
  | m (ls rs : List ZIv)
  | s (cs : List (ZIv × ZPhiS × ZIv))
  deriving Repr, BEq

def preSOne (c : List (Fin 5)) : ZIv × ZPhiS × ZIv :=
  if c.isEmpty then (ZIv.empty, ZPhiS.zero, ZIv.empty)
  else
    let (Cc, lc) := cyl c
    if Cc.isEmpty then (ZIv.empty, ZPhiS.zero, ZIv.empty)
    else (Cc, lc, Cc.addPt lc)

abbrev PreSlotData := List ZIv × List ZIv × List (ZIv × ZPhiS × ZIv)

def preSlotRaw (a s p : List Bool) : PreSlotData :=
  ((tauLcov (a ++ s)).map lcyl,
   (tauRcov (p ++ a)).map fun r => (cyl r).1,
   (tauDec (p ++ a ++ s)).map preSOne)

@[inline] def preSlotFast (tbl : NatBST PreSlotData) (a s p : List Bool) : PreSlotData :=
  match tbl.lookup (packASP a s p) with
  | some r => r
  | none => preSlotRaw a s p

def preSlotGo (k : Nat) (s p : List Bool) (idx : Nat) : List (List Bool) → List PreSlotItem
  | [] => []
  | a :: rest =>
    let it :=
      if idx < k then
        PreSlotItem.m ((tauLcov (a ++ s)).map lcyl) ((tauRcov (p ++ a)).map fun r => (cyl r).1)
      else
        PreSlotItem.s ((tauDec (p ++ a ++ s)).map preSOne)
    it :: preSlotGo k s p (idx + 1) rest

/-- Strict call-by-value builder for `PreSlotItem` list using `preSlotTbl` (pattern-matches
every lookup before invoking `cont`, preventing call-by-name re-evaluation inside grid loops). -/
def withPreSlotAux (tbl : NatBST PreSlotData) (k : Nat) (s p : List Bool) (idx : Nat)
    (acc : List PreSlotItem) (cont : List PreSlotItem → Bool) : List (List Bool) → Bool
  | [] => cont acc.reverse
  | a :: rest =>
    match preSlotFast tbl a s p with
    | (ls, rs, cs) =>
      let it := if idx < k then PreSlotItem.m ls rs else PreSlotItem.s cs
      withPreSlotAux tbl k s p (idx + 1) (it :: acc) cont rest

@[inline] def domMPre (ls rs : List ZIv) (caf lal : ZIv) : ZIv :=
  let La := ZIv.hull (ls.map fun iv => ZIv.inter iv caf)
  let Ra := ZIv.hull (rs.map fun iv => ZIv.inter iv lal)
  ZIv.sub Ra La

def domSPre (Ls Rp : ZIv) (cs : List (ZIv × ZPhiS × ZIv)) (caf lal : ZIv) : ZIv :=
  if Ls.isEmpty || Rp.isEmpty then ZIv.empty
  else
    ZIv.hull <| cs.map fun (Cc, lc, Lc) =>
      if Cc.isEmpty then ZIv.empty
      else
        let CcAl := ZIv.inter Cc lal
        let LcAf := ZIv.inter Lc caf
        let I0 := ZIv.inter (ZIv.sub CcAl Ls) (ZIv.sub Rp LcAf)
        let I1 := ZIv.inter I0 ((ZIv.sub LcAf Ls).subPt lc)
        let I2 := ZIv.inter I1 ((ZIv.sub Rp CcAl).subPt lc)
        if lc.isPos then ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.halfHi (ZPhiS.neg lc)⟩
        else ZIv.inter I2 ⟨ZPhiS.halfLo (ZPhiS.neg lc), ZPhiS.jSpan⟩

def domForSlotPreGo (Ls Rp caf lal : ZIv) (acc : ZIv) : List PreSlotItem → ZIv
  | [] => acc
  | it :: rest =>
    if acc.isEmpty then ZIv.empty
    else
      let d := match it with
        | .m ls rs => domMPre ls rs caf lal
        | .s cs => domSPre Ls Rp cs caf lal
      domForSlotPreGo Ls Rp caf lal (ZIv.inter acc d) rest

@[inline] def domForSlotPre (lsIvs rpIvs : List ZIv) (items : List PreSlotItem)
    (caf lal : ZIv) : ZIv :=
  let Ls := ZIv.hull (lsIvs.map fun iv => ZIv.inter iv caf)
  let Rp := ZIv.hull (rpIvs.map fun iv => ZIv.inter iv lal)
  domForSlotPreGo Ls Rp caf lal ZIv.fullDiff items

/-- Literal-table hoisted Case 1 checker (provably equal to `checkCase1Slice`). -/
def checkCase1SliceFast
    (domTbl : NatBST (ZIv × ZIv)) (preTbl : NatBST PreSlotData)
    (ends2Ivs : List (List (Fin 5) × ZIv × ZIv))
    (tauIvs : List (List Bool × List Bool × List ZIv × List ZIv × ZIv × ZIv))
    (tt4Slice : List (List (List Bool))) : Bool :=
  tt4Slice.all fun tup =>
    [0, 1, 2, 3, 4].all fun k =>
      tauIvs.all fun (s, p, lsIvs, rpIvs, _, _) =>
        if (domForSlot0Fast domTbl tup k s p).isEmpty then true
        else
          withPreSlotAux preTbl k s p 0 [] (fun items =>
            ends2Ivs.all fun (_, caf, _) =>
              match ZIv.hull (lsIvs.map fun iv => ZIv.inter iv caf) with
              | ⟨lsLo, lsHi⟩ =>
                let Ls : ZIv := ⟨lsLo, lsHi⟩
                ends2Ivs.all fun (_, _, lal) =>
                  let Rp := ZIv.hull (rpIvs.map fun iv => ZIv.inter iv lal)
                  (domForSlotPreGo Ls Rp caf lal ZIv.fullDiff items).isEmpty) tup

/-! ### Part 3: Strict Factored `checkCase2SliceFast` -/

@[inline] def evalCase2X (ls1Ivs rp1Ivs : List ZIv) (itemsX : List PreSlotItem)
    (c12cyl L21raw caf1 lal1 : ZIv) : Option (ZIv × ZIv) :=
  let C12 := ZIv.inter c12cyl lal1
  let L21 := ZIv.inter L21raw caf1
  if C12.isEmpty || L21.isEmpty then none
  else
    let Ls1 := ZIv.hull (ls1Ivs.map fun iv => ZIv.inter iv caf1)
    let Rp1 := ZIv.hull (rp1Ivs.map fun iv => ZIv.inter iv lal1)
    if Ls1.isEmpty || Rp1.isEmpty then none
    else
      let B1 := ZIv.inter (ZIv.sub C12 Ls1) (ZIv.sub Rp1 L21)
      let dIv := ZIv.inter (ZIv.sub L21 Ls1) (ZIv.sub Rp1 C12)
      if B1.isEmpty || dIv.isEmpty then none
      else
        let domX := domForSlotPreGo Ls1 Rp1 caf1 lal1 ZIv.fullDiff itemsX
        let IX := ZIv.inter B1 domX
        if IX.isEmpty then none else some (IX, dIv)

@[inline] def evalCase2Y (ls2Ivs rp2Ivs : List ZIv) (itemsY : List PreSlotItem)
    (L12raw c21cyl caf2 lal2 : ZIv) : Option ZIv :=
  let L12 := ZIv.inter L12raw caf2
  let C21 := ZIv.inter c21cyl lal2
  if L12.isEmpty || C21.isEmpty then none
  else
    let B2 := ZIv.sub C21 L12
    if B2.isEmpty then none
    else
      let domY := domForSlotPre ls2Ivs rp2Ivs itemsY caf2 lal2
      let IY := ZIv.inter B2 domY
      if IY.isEmpty then none else some IY

def growAf (bound : ZIv) (af : List (Fin 5)) : List (List (Fin 5) × ZIv) :=
  allFin5.filterMap fun a =>
    let af' := af ++ [a]
    match (cyl af').1 with
    | ⟨lo, hi⟩ =>
      let caf' : ZIv := ⟨lo, hi⟩
      if caf'.isEmpty || (ZIv.inter bound caf').isEmpty then none
      else some (af', caf')

def growAl (bound : ZIv) (al : List (Fin 5)) : List (List (Fin 5) × ZIv) :=
  allFin5.filterMap fun b =>
    let al' := b :: al
    match lcyl al' with
    | ⟨lo, hi⟩ =>
      let lal' : ZIv := ⟨lo, hi⟩
      if lal'.isEmpty || (ZIv.inter bound lal').isEmpty then none
      else some (al', lal')

def buildX (ls1Ivs rp1Ivs : List ZIv) (itemsX : List PreSlotItem)
    (c12cyl L21raw : ZIv) (afs als : List (List (Fin 5) × ZIv)) :
    List (List (Fin 5) × List (Fin 5) × ZIv × ZIv) :=
  afs.flatMap fun (af, caf) =>
    als.filterMap fun (al, lal) =>
      match evalCase2X ls1Ivs rp1Ivs itemsX c12cyl L21raw caf lal with
      | none => none
      | some (IX, dIv) => some (af, al, IX, dIv)

def buildY (ls2Ivs rp2Ivs : List ZIv) (itemsY : List PreSlotItem)
    (L12raw c21cyl : ZIv) (afs als : List (List (Fin 5) × ZIv)) :
    List (List (Fin 5) × List (Fin 5) × ZIv) :=
  afs.flatMap fun (af, caf) =>
    als.filterMap fun (al, lal) =>
      match evalCase2Y ls2Ivs rp2Ivs itemsY L12raw c21cyl caf lal with
      | none => none
      | some IY => some (af, al, IY)

def killCase2ConfigFast
    (cylTbl : NatBST (ZIv × ZPhiS)) (preTbl : NatBST PreSlotData)
    (ends2Ivs : List (List (Fin 5) × ZIv × ZIv))
    (tup : List (List Bool)) (pX pY : Nat)
    (s1 p1 : List Bool) (ls1Ivs rp1Ivs : List ZIv) (Ls1_0 Rp1_0 domX0 : ZIv)
    (s2 p2 : List Bool) (ls2Ivs rp2Ivs : List ZIv) (domY0 : ZIv)
    (c12 c21 : List (Fin 5)) : Bool :=
  match cylFast cylTbl c12, cylFast cylTbl c21 with
  | (c12cyl, l12), (c21cyl, l21) =>
    let L12raw := c12cyl.addPt l12
    let L21raw := c21cyl.addPt l21
    if Ls1_0.isEmpty || Rp1_0.isEmpty || c12cyl.isEmpty || L12raw.isEmpty || c21cyl.isEmpty || L21raw.isEmpty then true
    else
      let B1_0 := ZIv.inter (ZIv.sub c12cyl Ls1_0) (ZIv.sub Rp1_0 L21raw)
      let B2_0 := ZIv.sub c21cyl L12raw
      let dIv0 := ZIv.inter (ZIv.sub L21raw Ls1_0) (ZIv.sub Rp1_0 c12cyl)
      if B1_0.isEmpty || B2_0.isEmpty || dIv0.isEmpty then true
      else
        let IX0 := ZIv.inter B1_0 domX0
        let IY0 := ZIv.inter B2_0 domY0
        let cp := ZPhiS.add l12 l21
        if IX0.isEmpty || IY0.isEmpty || !prop2Feasible IX0 IY0 cp dIv0 then true
        else
          withPreSlotAux preTbl pX s1 p1 0 [] (fun itemsX =>
            let afsX2 := ends2Ivs.filterMap fun (af, caf, _) =>
              if (ZIv.inter L21raw caf).isEmpty then none else some (af, caf)
            let alsX2 := ends2Ivs.filterMap fun (al, _, lal) =>
              if (ZIv.inter c12cyl lal).isEmpty then none else some (al, lal)
            match buildX ls1Ivs rp1Ivs itemsX c12cyl L21raw afsX2 alsX2 with
            | [] => true
            | vx2 =>
              withPreSlotAux preTbl pY s2 p2 0 [] (fun itemsY =>
                let afsY2 := ends2Ivs.filterMap fun (af, caf, _) =>
                  if (ZIv.inter L12raw caf).isEmpty then none else some (af, caf)
                let alsY2 := ends2Ivs.filterMap fun (al, _, lal) =>
                  if (ZIv.inter c21cyl lal).isEmpty then none else some (al, lal)
                match buildY ls2Ivs rp2Ivs itemsY L12raw c21cyl afsY2 alsY2 with
                | [] => true
                | vy2 =>
                  vx2.all fun (af1, al1, IX2, dIv2) =>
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
                                          !prop2Feasible IX4 IY4 cp dIv4) tup) tup

/-- Strict call-by-value factored Case 2 checker using precomputed literal `ends2Ivs`,
`tauIvs`, and `preSlotTbl`. -/
def checkCase2SliceFast
    (cylTbl : NatBST (ZIv × ZPhiS))
    (domTbl : NatBST (ZIv × ZIv))
    (preTbl : NatBST PreSlotData)
    (tauDecTbl : NatBST (List (List (Fin 5))))
    (ends2Ivs : List (List (Fin 5) × ZIv × ZIv))
    (tauIvs : List (List Bool × List Bool × List ZIv × List ZIv × ZIv × ZIv))
    (tt3Slice : List (List (List Bool))) : Bool :=
  tt3Slice.all fun tup =>
    [0, 1, 2, 3].all fun pX =>
      tauIvs.all fun (s1, p1, ls1Ivs, rp1Ivs, Ls1_0, Rp1_0) =>
        match domForSlot0Fast domTbl tup pX s1 p1 with
        | ⟨xLo, xHi⟩ =>
          let domX0 : ZIv := ⟨xLo, xHi⟩
          if domX0.isEmpty then true
          else
            [0, 1, 2, 3].all fun pY =>
              if pY < pX then true
              else
                tauIvs.all fun (s2, p2, ls2Ivs, rp2Ivs, _, _) =>
                  match domForSlot0Fast domTbl tup pY s2 p2 with
                  | ⟨yLo, yHi⟩ =>
                    let domY0 : ZIv := ⟨yLo, yHi⟩
                    if domY0.isEmpty then true
                    else
                      match tauDecFast tauDecTbl (p1 ++ s2) with
                      | [] => true
                      | c12s =>
                        match tauDecFast tauDecTbl (p2 ++ s1) with
                        | [] => true
                        | c21s =>
                          c12s.all fun c12 =>
                            c21s.all fun c21 =>
                              killCase2ConfigFast cylTbl preTbl ends2Ivs
                                tup pX pY s1 p1 ls1Ivs rp1Ivs Ls1_0 Rp1_0 domX0
                                s2 p2 ls2Ivs rp2Ivs domY0 c12 c21

theorem checkCase1SliceFast_drop_step
    (domTbl : NatBST (ZIv × ZIv)) (preTbl : NatBST PreSlotData)
    (ends2Ivs : List (List (Fin 5) × ZIv × ZIv))
    (tauIvs : List (List Bool × List Bool × List ZIv × List ZIv × ZIv × ZIv))
    (xs : List (List (List Bool))) (a b : Nat)
    (h1 : checkCase1SliceFast domTbl preTbl ends2Ivs tauIvs ((xs.drop a).take b) = true)
    (h2 : checkCase1SliceFast domTbl preTbl ends2Ivs tauIvs (xs.drop (a + b)) = true) :
    checkCase1SliceFast domTbl preTbl ends2Ivs tauIvs (xs.drop a) = true := by
  unfold checkCase1SliceFast at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkCase2SliceFast_drop_step
    (cylTbl : NatBST (ZIv × ZPhiS)) (domTbl : NatBST (ZIv × ZIv))
    (preTbl : NatBST PreSlotData) (tauDecTbl : NatBST (List (List (Fin 5))))
    (ends2Ivs : List (List (Fin 5) × ZIv × ZIv))
    (tauIvs : List (List Bool × List Bool × List ZIv × List ZIv × ZIv × ZIv))
    (xs : List (List (List Bool))) (a b : Nat)
    (h1 : checkCase2SliceFast cylTbl domTbl preTbl tauDecTbl ends2Ivs tauIvs ((xs.drop a).take b) = true)
    (h2 : checkCase2SliceFast cylTbl domTbl preTbl tauDecTbl ends2Ivs tauIvs (xs.drop (a + b)) = true) :
    checkCase2SliceFast cylTbl domTbl preTbl tauDecTbl ends2Ivs tauIvs (xs.drop a) = true := by
  unfold checkCase2SliceFast at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

theorem checkS3SliceFast_drop_step
    (cylTbl : NatBST (ZIv × ZPhiS)) (fdecTbl : NatBST (List (List (Fin 5))))
    (shortsSh : List (List (Fin 5) × ZPhiS)) (shortsAll shorts3 : List (List (Fin 5)))
    (typesSh : List (List (Fin 5) × List (Fin 5) × ZPhiS))
    (l0Len r0Len : Nat) (l0At r0At : Nat → List (List (Fin 5)))
    (l0HullsAt r0HullsAt : Nat → ZIv) (l0Step r0Step : Nat → List (Fin 5) → Nat)
    (sSolsTree : NatBST (List (List (Fin 5))))
    (s3Tree : NatBST Bool) (br6Tree : NatBST Unit) (bc0Tree : NatBST Unit)
    (xs : List S3Entry) (a b : Nat)
    (h1 : checkS3SliceFast cylTbl fdecTbl shortsSh shortsAll shorts3 typesSh l0Len r0Len l0At r0At l0HullsAt r0HullsAt l0Step r0Step sSolsTree s3Tree br6Tree bc0Tree ((xs.drop a).take b) = true)
    (h2 : checkS3SliceFast cylTbl fdecTbl shortsSh shortsAll shorts3 typesSh l0Len r0Len l0At r0At l0HullsAt r0HullsAt l0Step r0Step sSolsTree s3Tree br6Tree bc0Tree (xs.drop (a + b)) = true) :
    checkS3SliceFast cylTbl fdecTbl shortsSh shortsAll shorts3 typesSh l0Len r0Len l0At r0At l0HullsAt r0HullsAt l0Step r0Step sSolsTree s3Tree br6Tree bc0Tree (xs.drop a) = true := by
  unfold checkS3SliceFast at h1 h2 ⊢; exact list_all_drop_step a b h1 h2

end XYXAvoid
