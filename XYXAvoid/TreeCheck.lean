/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

@[expose] public section

namespace XYXAvoid

/-!
# Zero-Mathlib Pure-Kernel Bit-Packed Decision Tree & Sharpness Checkers

This module has **zero Mathlib dependencies** so split certificate data modules
can compile and reduce by pure-kernel `rfl` in milliseconds without loading Mathlib.
Soundness proofs connecting these checkers to `OccursDigraph` and `AvoidsDigraph`
live in `XYXAvoid/TreeCore.lean`.
-/

/-- Extract `len` bits starting at right-offset `roff` from bit-packed word `bits`. -/
@[inline] def sliceBits (bits roff len : Nat) : Nat :=
  (bits >>> roff) % (1 <<< len)

/-- Check that `va ++ vb ++ va` (with bit-lengths `la, lb`) occurs at right-offset `ero`
inside bit-packed word `(bits, wlen)`. Assumes `va < 2^la` and `vb < 2^lb`. -/
@[inline] def checkArcBits (bits wlen va la vb lb ero : Nat) : Bool :=
  let flen := la + lb + la
  if ero + flen ≤ wlen then
    let pat := (((va <<< lb) ||| vb) <<< la) ||| va
    sliceBits bits ero flen == pat
  else false

/-- Extract a single 7-bit field at bit shift `sh` from packed leaf word `code`. -/
@[inline] def field7 (code sh : Nat) : Nat :=
  (code >>> sh) &&& 127

/-- Check a packed `TT 4` leaf witness (4 vertices × 14 bits + 6 arcs × 7 bits = 98 bits):
fields (7 bits each, LSB first):
`l0, r0, l1, r1, l2, r2, l3, r3, e01, e02, e03, e12, e13, e23`. -/
def checkLeaf4 (bits wlen code : Nat) : Bool :=
  let l0 := field7 code 0;   let r0 := field7 code 7
  let l1 := field7 code 14;  let r1 := field7 code 21
  let l2 := field7 code 28;  let r2 := field7 code 35
  let l3 := field7 code 42;  let r3 := field7 code 49
  if 0 < l0 && 0 < l1 && 0 < l2 && 0 < l3 &&
     r0 + l0 ≤ wlen && r1 + l1 ≤ wlen && r2 + l2 ≤ wlen && r3 + l3 ≤ wlen then
    let v0 := sliceBits bits r0 l0
    let v1 := sliceBits bits r1 l1
    let v2 := sliceBits bits r2 l2
    let v3 := sliceBits bits r3 l3
    checkArcBits bits wlen v0 l0 v1 l1 (field7 code 56) &&
    checkArcBits bits wlen v0 l0 v2 l2 (field7 code 63) &&
    checkArcBits bits wlen v0 l0 v3 l3 (field7 code 70) &&
    checkArcBits bits wlen v1 l1 v2 l2 (field7 code 77) &&
    checkArcBits bits wlen v1 l1 v3 l3 (field7 code 84) &&
    checkArcBits bits wlen v2 l2 v3 l3 (field7 code 91)
  else false

/-- Check a packed `TT 5 - e_{ij}` leaf witness for the 6 non-adjacent deletions
(`omitIdx`: `1=(0,2), 2=(0,3), 3=(0,4), 5=(1,3), 6=(1,4), 8=(2,4)`).
Fields (7 bits each, LSB first):
`l0, r0, l1, r1, l2, r2, l3, r3, l4, r4` (70 bits), followed by the 9 present arc
right-offsets in lexicographic order of `(a, b)` (63 bits; total 133 bits). -/
def checkLeaf5Minus (omitIdx bits wlen code : Nat) : Bool :=
  let l0 := field7 code 0;   let r0 := field7 code 7
  let l1 := field7 code 14;  let r1 := field7 code 21
  let l2 := field7 code 28;  let r2 := field7 code 35
  let l3 := field7 code 42;  let r3 := field7 code 49
  let l4 := field7 code 56;  let r4 := field7 code 63
  if 0 < l0 && 0 < l1 && 0 < l2 && 0 < l3 && 0 < l4 &&
     r0 + l0 ≤ wlen && r1 + l1 ≤ wlen && r2 + l2 ≤ wlen &&
     r3 + l3 ≤ wlen && r4 + l4 ≤ wlen then
    let v0 := sliceBits bits r0 l0
    let v1 := sliceBits bits r1 l1
    let v2 := sliceBits bits r2 l2
    let v3 := sliceBits bits r3 l3
    let v4 := sliceBits bits r4 l4
    let e0 := field7 code 70;  let e1 := field7 code 77;  let e2 := field7 code 84
    let e3 := field7 code 91;  let e4 := field7 code 98;  let e5 := field7 code 105
    let e6 := field7 code 112; let e7 := field7 code 119; let e8 := field7 code 126
    match omitIdx with
    | 1 => -- omit (0, 2)
      checkArcBits bits wlen v0 l0 v1 l1 e0 &&
      checkArcBits bits wlen v0 l0 v3 l3 e1 &&
      checkArcBits bits wlen v0 l0 v4 l4 e2 &&
      checkArcBits bits wlen v1 l1 v2 l2 e3 &&
      checkArcBits bits wlen v1 l1 v3 l3 e4 &&
      checkArcBits bits wlen v1 l1 v4 l4 e5 &&
      checkArcBits bits wlen v2 l2 v3 l3 e6 &&
      checkArcBits bits wlen v2 l2 v4 l4 e7 &&
      checkArcBits bits wlen v3 l3 v4 l4 e8
    | 2 => -- omit (0, 3)
      checkArcBits bits wlen v0 l0 v1 l1 e0 &&
      checkArcBits bits wlen v0 l0 v2 l2 e1 &&
      checkArcBits bits wlen v0 l0 v4 l4 e2 &&
      checkArcBits bits wlen v1 l1 v2 l2 e3 &&
      checkArcBits bits wlen v1 l1 v3 l3 e4 &&
      checkArcBits bits wlen v1 l1 v4 l4 e5 &&
      checkArcBits bits wlen v2 l2 v3 l3 e6 &&
      checkArcBits bits wlen v2 l2 v4 l4 e7 &&
      checkArcBits bits wlen v3 l3 v4 l4 e8
    | 3 => -- omit (0, 4)
      checkArcBits bits wlen v0 l0 v1 l1 e0 &&
      checkArcBits bits wlen v0 l0 v2 l2 e1 &&
      checkArcBits bits wlen v0 l0 v3 l3 e2 &&
      checkArcBits bits wlen v1 l1 v2 l2 e3 &&
      checkArcBits bits wlen v1 l1 v3 l3 e4 &&
      checkArcBits bits wlen v1 l1 v4 l4 e5 &&
      checkArcBits bits wlen v2 l2 v3 l3 e6 &&
      checkArcBits bits wlen v2 l2 v4 l4 e7 &&
      checkArcBits bits wlen v3 l3 v4 l4 e8
    | 5 => -- omit (1, 3)
      checkArcBits bits wlen v0 l0 v1 l1 e0 &&
      checkArcBits bits wlen v0 l0 v2 l2 e1 &&
      checkArcBits bits wlen v0 l0 v3 l3 e2 &&
      checkArcBits bits wlen v0 l0 v4 l4 e3 &&
      checkArcBits bits wlen v1 l1 v2 l2 e4 &&
      checkArcBits bits wlen v1 l1 v4 l4 e5 &&
      checkArcBits bits wlen v2 l2 v3 l3 e6 &&
      checkArcBits bits wlen v2 l2 v4 l4 e7 &&
      checkArcBits bits wlen v3 l3 v4 l4 e8
    | 6 => -- omit (1, 4)
      checkArcBits bits wlen v0 l0 v1 l1 e0 &&
      checkArcBits bits wlen v0 l0 v2 l2 e1 &&
      checkArcBits bits wlen v0 l0 v3 l3 e2 &&
      checkArcBits bits wlen v0 l0 v4 l4 e3 &&
      checkArcBits bits wlen v1 l1 v2 l2 e4 &&
      checkArcBits bits wlen v1 l1 v3 l3 e5 &&
      checkArcBits bits wlen v2 l2 v3 l3 e6 &&
      checkArcBits bits wlen v2 l2 v4 l4 e7 &&
      checkArcBits bits wlen v3 l3 v4 l4 e8
    | 8 => -- omit (2, 4)
      checkArcBits bits wlen v0 l0 v1 l1 e0 &&
      checkArcBits bits wlen v0 l0 v2 l2 e1 &&
      checkArcBits bits wlen v0 l0 v3 l3 e2 &&
      checkArcBits bits wlen v0 l0 v4 l4 e3 &&
      checkArcBits bits wlen v1 l1 v2 l2 e4 &&
      checkArcBits bits wlen v1 l1 v3 l3 e5 &&
      checkArcBits bits wlen v1 l1 v4 l4 e6 &&
      checkArcBits bits wlen v2 l2 v3 l3 e7 &&
      checkArcBits bits wlen v3 l3 v4 l4 e8
    | _ => false
  else false

/-- Generic structural-recursion preorder binary decision tree checker.
`0` encodes a branch node; any nonzero `code` encodes a leaf checked by `leafCheck`. -/
def checkPreorder (leafCheck : Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | _, _, _, [] => none
  | 0, bits, wlen, code :: rest =>
    if code == 0 then none
    else if leafCheck bits wlen code then some rest else none
  | fuel + 1, bits, wlen, code :: rest =>
    if code == 0 then
      match checkPreorder leafCheck fuel (bits <<< 1) (wlen + 1) rest with
      | none => none
      | some rest1 => checkPreorder leafCheck fuel ((bits <<< 1) ||| 1) (wlen + 1) rest1
    else
      if leafCheck bits wlen code then some rest else none

/-- Top-level Boolean check for a preorder certificate stream. -/
def checkPreorderOk (leafCheck : Nat → Nat → Nat → Bool)
    (fuel bits wlen : Nat) (ts : List Nat) : Bool :=
  (checkPreorder leafCheck fuel bits wlen ts).isSome

/-! ### Fast BST-Indexed Pure-Kernel Sharpness Verifier (`AvoidsDigraph`) -/

/-- A `Nat`-keyed binary search tree. Lookup visits O(log N) nodes when the tree is balanced. -/
inductive NatBST (α : Type) where
  | leaf : NatBST α
  | node (k : Nat) (v : α) (l r : NatBST α) : NatBST α

def NatBST.lookup {α : Type} : NatBST α → Nat → Option α
  | .leaf, _ => none
  | .node k v l r, key =>
    if key == k then some v
    else if key < k then l.lookup key
    else r.lookup key

def NatBST.keys {α : Type} : NatBST α → List Nat
  | .leaf => []
  | .node k _ l r => k :: (l.keys ++ r.keys)

/-- Injective `Nat` key for a non-empty binary word `(vbits, vlen)` with `vlen < 128` (only a finite subset of `Nat` is attained). -/
@[inline] def packFactor (vbits vlen : Nat) : Nat :=
  (vbits <<< 7) ||| vlen

/-- Check that `kv` is in the adjacency list stored under `ku` in `adj`. -/
@[inline] def hasAdjEdge (adj : NatBST (List Nat)) (ku kv : Nat) : Bool :=
  match adj.lookup ku with
  | none => false
  | some outs => outs.contains kv

/-- Sweep `lb ∈ [1, maxLb]` checking that every `xyx` hit `(u, v)` at right-offset `ro2`
is recorded in `adj`. Structural recursion on `maxLb`. -/
def sweepLb (bits ro2 la : Nat) (adj : NatBST (List Nat)) (u2 : Nat) : Nat → Bool
  | 0 => true
  | lb + 1 =>
    let cur := lb + 1
    let u1 := sliceBits bits (ro2 + la + cur) la
    let ok :=
      if u1 == u2 then
        let v := sliceBits bits (ro2 + la) cur
        hasAdjEdge adj (packFactor u1 la) (packFactor v cur)
      else true
    ok && sweepLb bits ro2 la adj u2 lb

/-- Sweep `la ∈ [1, maxLa]` for fixed right-offset `ro2`. Structural recursion on `maxLa`. -/
def sweepLa (bits wlen ro2 : Nat) (adj : NatBST (List Nat)) : Nat → Bool
  | 0 => true
  | la + 1 =>
    let cur := la + 1
    let maxLb := wlen - ro2 - 2 * cur
    let u2 := sliceBits bits ro2 cur
    sweepLb bits ro2 cur adj u2 maxLb && sweepLa bits wlen ro2 adj la

/-- Sweep `0 ≤ ro2 < rem` to check that `adj` records all `xyx` pairs at these right offsets
in `(bits, wlen)`. -/
def sweepRo (bits wlen : Nat) (adj : NatBST (List Nat)) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let ro2 := n
    let maxLa := (wlen - ro2 - 1) / 2
    sweepLa bits wlen ro2 adj maxLa && sweepRo bits wlen adj n

/-- Complete sweep of all `xyx` occurrences inside bit-packed word `(bits, wlen)`. -/
def checkAdjComplete (bits wlen : Nat) (adj : NatBST (List Nat)) : Bool :=
  sweepRo bits wlen adj wlen

/-- Returns `true` iff `adj` contains NO occurrence of `TT 4` (arcs `01, 02, 03, 12, 13, 23`). -/
def checkNoTT4InAdj (adj : NatBST (List Nat)) : Bool :=
  adj.keys.all fun u0 =>
    match adj.lookup u0 with
    | none => true
    | some o0 =>
      o0.all fun u1 =>
        match adj.lookup u1 with
        | none => true
        | some o1 =>
          o1.all fun u2 =>
            if o0.contains u2 then
              match adj.lookup u2 with
              | none => true
              | some o2 =>
                o2.all fun u3 => !(o0.contains u3 && o1.contains u3)
            else true

/-- Returns `true` iff `adj` contains NO occurrence of `TT 5 - e_{ij}` for one of the
6 non-adjacent deletions `omitIdx ∈ {1, 2, 3, 5, 6, 8}`. -/
def checkNoTT5MinusInAdj (omitIdx : Nat) (adj : NatBST (List Nat)) : Bool :=
  let has02 := omitIdx != 1
  let has03 := omitIdx != 2
  let has04 := omitIdx != 3
  let has13 := omitIdx != 5
  let has14 := omitIdx != 6
  let has24 := omitIdx != 8
  adj.keys.all fun u0 =>
    match adj.lookup u0 with
    | none => true
    | some o0 =>
      o0.all fun u1 =>
        match adj.lookup u1 with
        | none => true
        | some o1 =>
          o1.all fun u2 =>
            if !has02 || o0.contains u2 then
              match adj.lookup u2 with
              | none => true
              | some o2 =>
                o2.all fun u3 =>
                  if (!has03 || o0.contains u3) && (!has13 || o1.contains u3) then
                    match adj.lookup u3 with
                    | none => true
                    | some o3 =>
                      o3.all fun u4 =>
                        !((!has04 || o0.contains u4) &&
                          (!has14 || o1.contains u4) &&
                          (!has24 || o2.contains u4))
                  else true
            else true

/-- Combined pure-kernel sharpness certificate check for `TT 4`. -/
def checkSharpTT4 (bits wlen : Nat) (adj : NatBST (List Nat)) : Bool :=
  checkAdjComplete bits wlen adj && checkNoTT4InAdj adj

/-- Combined pure-kernel sharpness certificate check for `TT 5 - e_{ij}`. -/
def checkSharpTT5Minus (omitIdx bits wlen : Nat) (adj : NatBST (List Nat)) : Bool :=
  checkAdjComplete bits wlen adj && checkNoTT5MinusInAdj omitIdx adj

/-! ### Zero-Mathlib `List.all` Chunking Helper (keeps per-theorem checker RAM tiny) -/

private theorem list_all_append_true {α : Type} {p : α → Bool} :
    ∀ (xs ys : List α), xs.all p = true → ys.all p = true → (xs ++ ys).all p = true
  | [], _, _, hy => hy
  | x :: xs, ys, hx, hy => by
    change (p x && xs.all p) = true at hx
    change (p x && (xs ++ ys).all p) = true
    cases hpx : p x with
    | false => rw [hpx] at hx; cases hx
    | true => rw [hpx] at hx; exact list_all_append_true xs ys hx hy

private theorem list_take_append_drop_eq {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (x :: ·) (list_take_append_drop_eq n xs)

private theorem list_drop_add_eq {α : Type} :
    ∀ (a b : Nat) (xs : List α), (xs.drop a).drop b = xs.drop (a + b)
  | 0, b, xs => by rw [Nat.zero_add]; rfl
  | a + 1, b, [] => by
    have h0 : ∀ k, ([].drop k : List α) = [] := fun k => by cases k <;> rfl
    rw [h0, h0, h0]
  | a + 1, b, _ :: xs => by
    change (xs.drop a).drop b = (_ :: xs).drop (a + 1 + b)
    rw [Nat.add_right_comm]
    exact list_drop_add_eq a b xs

/-- Split `(xs.drop a).all p = true` into chunk `(xs.drop a).take b` and tail `xs.drop (a + b)`. -/
theorem list_all_drop_step {α : Type} {p : α → Bool} {xs : List α} (a b : Nat)
    (h1 : ((xs.drop a).take b).all p = true) (h2 : (xs.drop (a + b)).all p = true) :
    (xs.drop a).all p = true := by
  rw [← list_take_append_drop_eq b (xs.drop a)]
  apply list_all_append_true _ _ h1
  rw [list_drop_add_eq]
  exact h2

/-- Combine four `Bool` conjuncts without re-reducing them. -/
theorem bool_and4_true {a b c d : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) :
    (a && b && c && d) = true := by
  rw [ha, hb, hc, hd]; rfl

end XYXAvoid
