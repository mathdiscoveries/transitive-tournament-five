/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

@[expose] public section

namespace XYXAvoid

/-!
# Zero-Mathlib Pure-Kernel Exact `ℤ[φ]/1024` 5-IET Interval Arithmetic

Representations and exact decidable arithmetic over `(a + b · φ) / 1024` (`a, b : Int`),
with zero floating-point arithmetic, zero `ℚ` GCD overhead, and zero Mathlib imports.
Soundness proofs connecting these operations to `ℝ`, `b5`, and `U = τ(b5)` live in
`XYXAvoid/B5IET.lean` and `XYXAvoid/TauSync.lean`.
-/

/-- Exact element `(a + b · φ) / 1024` of `(1/1024) ℤ[φ]`. -/
structure ZPhiS where
  a : Int
  b : Int
  deriving DecidableEq, BEq, Repr

namespace ZPhiS

/-- Scale factor `S = 1024 = 2^10`. -/
def scale : Int := 1024

def zero : ZPhiS := ⟨0, 0⟩

@[inline] def add (x y : ZPhiS) : ZPhiS := ⟨Int.add x.a y.a, Int.add x.b y.b⟩
@[inline] def sub (x y : ZPhiS) : ZPhiS := ⟨Int.sub x.a y.a, Int.sub x.b y.b⟩
@[inline] def neg (x : ZPhiS) : ZPhiS := ⟨Int.neg x.a, Int.neg x.b⟩

/-- Exact decidable positivity test: `a + b · φ > 0 ↔ (2a + b) + b · √5 > 0`.
Uses direct `Int.ofNat`/`Int.negSucc` pattern matching and native GMP `Nat` arithmetic
(zero typeclass dispatch) for 4.5× faster pure-kernel reduction. -/
@[inline] def isPos (z : ZPhiS) : Bool :=
  match Int.add (Int.add z.a z.a) z.b, z.b with
  | Int.ofNat pm, Int.ofNat qm => !(Nat.beq pm 0 && Nat.beq qm 0)
  | Int.negSucc _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat 0 => false
  | Int.ofNat pm, Int.negSucc qm1 =>
    let qm := Nat.add qm1 1
    Nat.blt (Nat.mul 5 (Nat.mul qm qm)) (Nat.mul pm pm)
  | Int.negSucc pm1, Int.ofNat qm =>
    let pm := Nat.add pm1 1
    Nat.blt (Nat.mul pm pm) (Nat.mul 5 (Nat.mul qm qm))

@[inline] def ltB (x y : ZPhiS) : Bool := (sub y x).isPos
@[inline] def leB (x y : ZPhiS) : Bool := !(ltB y x)
@[inline] def maxB (x y : ZPhiS) : ZPhiS := if ltB x y then y else x
@[inline] def minB (x y : ZPhiS) : ZPhiS := if ltB x y then x else y
@[inline] def absB (x : ZPhiS) : ZPhiS := if x.isPos then x else neg x

/-- Exact multiplication by `-φ` in `(1/1024) ℤ[φ]`, using `φ² = 1 + φ`:
`(-φ) · (a + b · φ) = -b + -(a + b) · φ`. -/
@[inline] def mulNegPhi (x : ZPhiS) : ZPhiS := ⟨Int.neg x.b, Int.neg (Int.add x.a x.b)⟩

/-- Sound lower bound `≤ x / 2` (exact whenever both `x.a` and `x.b` are even;
since `1 > 0` and `φ > 0`, `2 * Int.ediv a 2 ≤ a` and `2 * Int.ediv b 2 ≤ b`). -/
@[inline] def halfLo (x : ZPhiS) : ZPhiS :=
  ⟨Int.ediv x.a 2, Int.ediv x.b 2⟩

/-- Sound upper bound `≥ x / 2` (exact whenever both `x.a` and `x.b` are even;
`a ≤ 2 * Int.ediv (a + 1) 2` for every integer `a`). -/
@[inline] def halfHi (x : ZPhiS) : ZPhiS :=
  ⟨Int.ediv (Int.add x.a 1) 2, Int.ediv (Int.add x.b 1) 2⟩

/-- Exact scaled conjugate length `1024 · l'(c)` for `c : Fin 5`. -/
def lS : Fin 5 → ZPhiS
  | 0 => ⟨1024, 0⟩
  | 1 => ⟨0, -1024⟩
  | 2 => ⟨1024, 1024⟩
  | 3 => ⟨0, -1024⟩
  | 4 => ⟨0, -1024⟩

/-- Exact endpoints of `J = (-φ²/2, φ³/2)` and the 5 coding intervals `P_0..P_4` scaled by 1024. -/
def jLo : ZPhiS := ⟨-512, -512⟩       -- -φ²/2 = -(1 + φ)/2
def jHi : ZPhiS := ⟨512, 1024⟩        -- φ³/2  = (1 + 2φ)/2
def jSpan : ZPhiS := sub jHi jLo      -- (1024, 1536)
def negSpan : ZPhiS := neg jSpan

def pLo : Fin 5 → ZPhiS
  | 2 => jLo            -- -φ²/2
  | 0 => ⟨-512, 0⟩      -- -1/2
  | 4 => ⟨-512, 512⟩    -- (φ - 1)/2
  | 1 => ⟨0, 512⟩       -- φ/2
  | 3 => ⟨0, 1024⟩      -- φ

def pHi : Fin 5 → ZPhiS
  | 2 => ⟨-512, 0⟩      -- -1/2
  | 0 => ⟨-512, 512⟩    -- (φ - 1)/2
  | 4 => ⟨0, 512⟩       -- φ/2
  | 1 => ⟨0, 1024⟩      -- φ
  | 3 => jHi            -- φ³/2

end ZPhiS

/-- Open real interval `(lo, hi)` with endpoints in `(1/1024) ℤ[φ]`. -/
structure ZIv where
  lo : ZPhiS
  hi : ZPhiS
  deriving DecidableEq, BEq, Repr

namespace ZIv

def empty : ZIv := ⟨ZPhiS.jHi, ZPhiS.jLo⟩
def fullJ : ZIv := ⟨ZPhiS.jLo, ZPhiS.jHi⟩
def fullDiff : ZIv := ⟨ZPhiS.negSpan, ZPhiS.jSpan⟩

@[inline] def isEmpty (I : ZIv) : Bool := !(ZPhiS.ltB I.lo I.hi)

@[inline] def inter (I1 I2 : ZIv) : ZIv :=
  ⟨ZPhiS.maxB I1.lo I2.lo, ZPhiS.minB I1.hi I2.hi⟩

@[inline] def add (I1 I2 : ZIv) : ZIv :=
  if I1.isEmpty || I2.isEmpty then empty
  else ⟨ZPhiS.add I1.lo I2.lo, ZPhiS.add I1.hi I2.hi⟩

@[inline] def sub (I1 I2 : ZIv) : ZIv :=
  if I1.isEmpty || I2.isEmpty then empty
  else ⟨ZPhiS.sub I1.lo I2.hi, ZPhiS.sub I1.hi I2.lo⟩

@[inline] def addPt (I : ZIv) (pt : ZPhiS) : ZIv :=
  if I.isEmpty then empty
  else ⟨ZPhiS.add I.lo pt, ZPhiS.add I.hi pt⟩

@[inline] def subPt (I : ZIv) (pt : ZPhiS) : ZIv :=
  if I.isEmpty then empty
  else ⟨ZPhiS.sub I.lo pt, ZPhiS.sub I.hi pt⟩

@[inline] def half (I : ZIv) : ZIv :=
  if I.isEmpty then empty
  else ⟨ZPhiS.halfLo I.lo, ZPhiS.halfHi I.hi⟩

def hull : List ZIv → ZIv
  | [] => empty
  | I :: rest =>
    let r := hull rest
    if I.isEmpty then r
    else if r.isEmpty then I
    else ⟨ZPhiS.minB I.lo r.lo, ZPhiS.maxB I.hi r.hi⟩

/-- Minimum separation distance between two open intervals (0 if they overlap). -/
@[inline] def minDist (I1 I2 : ZIv) : ZPhiS :=
  if ZPhiS.leB I1.hi I2.lo then ZPhiS.sub I2.lo I1.hi
  else if ZPhiS.leB I2.hi I1.lo then ZPhiS.sub I1.lo I2.hi
  else ZPhiS.zero

end ZIv

/-- Exact 2-letter transition relation in `b5` (only 9 of 25 pairs occur): fast `O(1)` pre-filter. -/
@[inline] def adj5B (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 1 | 0, 4 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 4 | 4, 2 => true
  | _, _ => false

def adj5Word : List (Fin 5) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => adj5B a b && adj5Word (b :: rest)

/-- Fast short-circuiting emptiness check for `cyl w`: stops on the first invalid 2-letter
transition or the first empty prefix cylinder. -/
def cylNonEmptyAux (lo hi sh : ZPhiS) : List (Fin 5) → Bool
  | [] => ZPhiS.ltB lo hi
  | a :: rest =>
    let lo' := ZPhiS.maxB lo (ZPhiS.sub (ZPhiS.pLo a) sh)
    let hi' := ZPhiS.minB hi (ZPhiS.sub (ZPhiS.pHi a) sh)
    if ZPhiS.ltB lo' hi' then cylNonEmptyAux lo' hi' (ZPhiS.add sh (ZPhiS.lS a)) rest
    else false

@[inline] def cylNonEmpty (w : List (Fin 5)) : Bool :=
  adj5Word w && cylNonEmptyAux ZPhiS.jLo ZPhiS.jHi ZPhiS.zero w

/-- Compute the exact open cylinder interval `C(w)` and total shift `1024 · λ'(w)` for `w : List (Fin 5)`. -/
def cylAux (lo hi sh : ZPhiS) : List (Fin 5) → ZIv × ZPhiS
  | [] => (⟨lo, hi⟩, sh)
  | a :: rest =>
    let lo' := ZPhiS.maxB lo (ZPhiS.sub (ZPhiS.pLo a) sh)
    let hi' := ZPhiS.minB hi (ZPhiS.sub (ZPhiS.pHi a) sh)
    cylAux lo' hi' (ZPhiS.add sh (ZPhiS.lS a)) rest

def cyl (w : List (Fin 5)) : ZIv × ZPhiS :=
  cylAux ZPhiS.jLo ZPhiS.jHi ZPhiS.zero w

/-- Right-shifted cylinder `L(w) = C(w) + λ'(w)` (positions immediately after an occurrence of `w`). -/
def lcyl (w : List (Fin 5)) : ZIv :=
  let (C, sh) := cyl w
  C.addPt sh

/-- Write `c = cPt.toReal`. When `0 ≤ I1.lo` or `I1.hi ≤ 0`, the iteration returns `true`
whenever some `x1 ∈ I1` and `x2 ∈ I2` satisfy `x1 + x2 + c ∈ dIv` and `|x1 + x2 + c| < |x1|`.
The wrapper `prop2Feasible` splits by sign and uses `0 ≤ lbᵢ < |xᵢ| < jSpan` for both variables. -/
def prop2Iter (cPt : ZPhiS) (dIv : ZIv) : Nat → ZIv → ZIv → Bool
  | 0, a1, a2 => !(a1.isEmpty || a2.isEmpty)
  | n + 1, a1, a2 =>
    if a1.isEmpty || a2.isEmpty then false
    else if ZPhiS.leB ZPhiS.zero a1.lo then
      let de := ZIv.inter dIv ⟨ZPhiS.neg a1.hi, a1.hi⟩
      if de.isEmpty then false
      else
        let twoHi := ZPhiS.add a1.hi a1.hi
        let b2 := ZIv.inter a2 ⟨ZPhiS.neg (ZPhiS.add twoHi cPt), ZPhiS.neg cPt⟩
        let b2 := ZIv.inter b2 (ZIv.sub (de.subPt cPt) a1)
        if b2.isEmpty then false
        else
          let b1 := ZIv.inter a1 ⟨ZPhiS.halfLo (ZPhiS.neg (ZPhiS.add b2.hi cPt)), a1.hi⟩
          let b1 := ZIv.inter b1 (ZIv.sub (de.subPt cPt) b2)
          prop2Iter cPt dIv n b1 b2
    else
      let de := ZIv.inter dIv ⟨a1.lo, ZPhiS.neg a1.lo⟩
      if de.isEmpty then false
      else
        let twoLo := ZPhiS.add a1.lo a1.lo
        let b2 := ZIv.inter a2 ⟨ZPhiS.neg cPt, ZPhiS.neg (ZPhiS.add twoLo cPt)⟩
        let b2 := ZIv.inter b2 (ZIv.sub (de.subPt cPt) a1)
        if b2.isEmpty then false
        else
          let b1 := ZIv.inter a1 ⟨a1.lo, ZPhiS.halfHi (ZPhiS.neg (ZPhiS.add b2.lo cPt))⟩
          let b1 := ZIv.inter b1 (ZIv.sub (de.subPt cPt) b2)
          prop2Iter cPt dIv n b1 b2

def prop2Feasible (I1 I2 : ZIv) (cPt : ZPhiS) (dIv : ZIv)
    (lb1 lb2 : ZPhiS := ZPhiS.zero) : Bool :=
  let h1p := ZIv.inter I1 ⟨lb1, ZPhiS.jSpan⟩
  let h1n := ZIv.inter I1 ⟨ZPhiS.negSpan, ZPhiS.neg lb1⟩
  let h2p := ZIv.inter I2 ⟨lb2, ZPhiS.jSpan⟩
  let h2n := ZIv.inter I2 ⟨ZPhiS.negSpan, ZPhiS.neg lb2⟩
  prop2Iter cPt dIv 3 h1p h2p ||
  prop2Iter cPt dIv 3 h1p h2n ||
  prop2Iter cPt dIv 3 h1n h2p ||
  prop2Iter cPt dIv 3 h1n h2n

/-- Single opposite-sign step for `|xi + xj + c| < |xi|` assuming `xi` has fixed sign (`0 ≤ xi.lo` or `xi.hi ≤ 0`). -/
@[inline] def oppStep (xi xj : ZIv) (c : ZPhiS) : ZIv × ZIv :=
  if ZPhiS.leB ZPhiS.zero xi.lo then
    let xj' := ZIv.inter xj ⟨ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.hi xi.hi) c), ZPhiS.neg c⟩
    let xi' := ZIv.inter xi ⟨ZPhiS.halfLo (ZPhiS.neg (ZPhiS.add xj'.hi c)), xi.hi⟩
    (xi', xj')
  else
    let xj' := ZIv.inter xj ⟨ZPhiS.neg c, ZPhiS.neg (ZPhiS.add (ZPhiS.add xi.lo xi.lo) c)⟩
    let xi' := ZIv.inter xi ⟨xi.lo, ZPhiS.halfHi (ZPhiS.neg (ZPhiS.add xj'.lo c))⟩
    (xi', xj')

/-- Exact 3-variable propagation for `TT 3` (`0→1, 0→2, 1→2`) using both pairwise bounds
and the 3-variable triangle identity `2 x0 = (y01 - c01) + (y02 - c02) - (y12 - c12)`. -/
def prop3Iter (c01 c02 c12 : ZPhiS) (d01 d02 d12 : ZIv) :
    Nat → ZIv → ZIv → ZIv → Bool
  | 0, x0, x1, x2 => !(x0.isEmpty || x1.isEmpty || x2.isEmpty)
  | n + 1, x0, x1, x2 =>
    if x0.isEmpty || x1.isEmpty || x2.isEmpty then false
    else
      let b0 := if ZPhiS.leB ZPhiS.zero x0.lo then ⟨ZPhiS.neg x0.hi, x0.hi⟩ else ⟨x0.lo, ZPhiS.neg x0.lo⟩
      let b1 := if ZPhiS.leB ZPhiS.zero x1.lo then ⟨ZPhiS.neg x1.hi, x1.hi⟩ else ⟨x1.lo, ZPhiS.neg x1.lo⟩
      let y01 := ZIv.inter (ZIv.inter d01 b0) ((ZIv.add x0 x1).addPt c01)
      let y02 := ZIv.inter (ZIv.inter d02 b0) ((ZIv.add x0 x2).addPt c02)
      let y12 := ZIv.inter (ZIv.inter d12 b1) ((ZIv.add x1 x2).addPt c12)
      if y01.isEmpty || y02.isEmpty || y12.isEmpty then false
      else
        let (x0, x1) := oppStep x0 x1 c01
        let (x0, x2) := oppStep x0 x2 c02
        let (x1, x2) := oppStep x1 x2 c12
        if x0.isEmpty || x1.isEmpty || x2.isEmpty then false
        else
          let s01 := y01.subPt c01
          let s02 := y02.subPt c02
          let s12 := y12.subPt c12
          let x0' := ZIv.inter x0 (ZIv.inter (ZIv.sub s01 x1) (ZIv.sub s02 x2))
          let x1' := ZIv.inter x1 (ZIv.inter (ZIv.sub s01 x0) (ZIv.sub s12 x2))
          let x2' := ZIv.inter x2 (ZIv.inter (ZIv.sub s02 x0) (ZIv.sub s12 x1))
          let x0'' := ZIv.inter x0' (ZIv.half (ZIv.sub (ZIv.add s01 s02) s12))
          let x1'' := ZIv.inter x1' (ZIv.half (ZIv.sub (ZIv.add s01 s12) s02))
          let x2'' := ZIv.inter x2' (ZIv.half (ZIv.sub (ZIv.add s02 s12) s01))
          prop3Iter c01 c02 c12 d01 d02 d12 n x0'' x1'' x2''

def prop3Feasible (dom0 dom1 dom2 : ZIv) (c01 : ZPhiS) (d01 : ZIv)
    (c02 : ZPhiS) (d02 : ZIv) (c12 : ZPhiS) (d12 : ZIv)
    (lb0 lb1 lb2 : ZPhiS := ZPhiS.zero) : Bool :=
  let s0s := [ZIv.inter dom0 ⟨lb0, ZPhiS.jSpan⟩, ZIv.inter dom0 ⟨ZPhiS.negSpan, ZPhiS.neg lb0⟩]
  let s1s := [ZIv.inter dom1 ⟨lb1, ZPhiS.jSpan⟩, ZIv.inter dom1 ⟨ZPhiS.negSpan, ZPhiS.neg lb1⟩]
  let s2s := [ZIv.inter dom2 ⟨lb2, ZPhiS.jSpan⟩, ZIv.inter dom2 ⟨ZPhiS.negSpan, ZPhiS.neg lb2⟩]
  s0s.any fun x0 =>
    !x0.isEmpty && s1s.any fun x1 =>
      !x1.isEmpty && s2s.any fun x2 =>
        !x2.isEmpty && prop3Iter c01 c02 c12 d01 d02 d12 3 x0 x1 x2

end XYXAvoid
