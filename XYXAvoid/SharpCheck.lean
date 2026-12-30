/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TreeCheck

@[expose] public section

namespace XYXAvoid

/-!
# Zero-Mathlib Bitmask Pure-Kernel Sharpness Verifiers (`TT 4` and `TT 5 - e`)

Replaces `O(deg)` `List.contains` scans inside 5-nested loops with a constant number of GMP
`Nat.land` / `Nat.testBit` bit operations (whose running time depends on the number of limbs in
the masks) over dense vertex IDs (`0 .. nNS - 1` for non-sinks), reducing all 7
sharpness certificates (including length-74 `TT 5 - e_{04}`) from >10 minutes to <3 seconds
inside Lean 4's pure kernel (`0 native_decide`).
-/

/-- Bitmask adjacency test: `ku → kv` iff `idTree` maps them to `(iu, iv)` and bit `iv` is set
in `masks.lookup iu`. -/
@[inline] def hasAdjBit (idTree : NatBST Nat) (masks : NatBST (List Nat × Nat))
    (ku kv : Nat) : Bool :=
  match idTree.lookup ku, idTree.lookup kv with
  | some iu, some iv =>
    match masks.lookup iu with
    | some (_, mu) => mu.testBit iv
    | none => false
  | _, _ => false

def sweepLbBit (bits ro2 la : Nat) (idTree : NatBST Nat)
    (masks : NatBST (List Nat × Nat)) (u2 : Nat) : Nat → Bool
  | 0 => true
  | lb + 1 =>
    let cur := lb + 1
    let u1 := sliceBits bits (ro2 + la + cur) la
    let ok :=
      if u1 == u2 then
        let v := sliceBits bits (ro2 + la) cur
        hasAdjBit idTree masks (packFactor u1 la) (packFactor v cur)
      else true
    ok && sweepLbBit bits ro2 la idTree masks u2 lb

def sweepLaBit (bits wlen ro2 : Nat) (idTree : NatBST Nat)
    (masks : NatBST (List Nat × Nat)) : Nat → Bool
  | 0 => true
  | la + 1 =>
    let cur := la + 1
    let maxLb := wlen - ro2 - 2 * cur
    let u2 := sliceBits bits ro2 cur
    sweepLbBit bits ro2 cur idTree masks u2 maxLb &&
      sweepLaBit bits wlen ro2 idTree masks la

def sweepRoBit (bits wlen : Nat) (idTree : NatBST Nat)
    (masks : NatBST (List Nat × Nat)) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let ro2 := n
    let maxLa := (wlen - ro2 - 1) / 2
    sweepLaBit bits wlen ro2 idTree masks maxLa &&
      sweepRoBit bits wlen idTree masks n

def checkAdjCompleteBit (bits wlen : Nat) (idTree : NatBST Nat)
    (masks : NatBST (List Nat × Nat)) : Bool :=
  sweepRoBit bits wlen idTree masks wlen

/-- Pack a list of vertex IDs into a bitmask (`acc ||| (1 <<< v)`). -/
def listToMask (xs : List Nat) : Nat :=
  xs.foldl (fun acc v => acc ||| (1 <<< v)) 0

/-- Verify every key `iu` in `keys` satisfies `iu < nNS` and its `nsOuts` list contains
every non-sink out-neighbor (`< nNS`) whose bit is set in `mu`. -/
def checkMasksValidKeys (nNS : Nat) (masks : NatBST (List Nat × Nat)) (keys : List Nat) : Bool :=
  let nsMask := (1 <<< nNS) - 1
  keys.all fun iu =>
    iu < nNS &&
    match masks.lookup iu with
    | none => false
    | some (nsOuts, mu) => listToMask nsOuts == (mu &&& nsMask)

/-- Verify every key `iu` in `masks` satisfies `iu < nNS` and its `nsOuts` list contains
every non-sink out-neighbor (`< nNS`) whose bit is set in `mu`. -/
def checkMasksValid (nNS : Nat) (masks : NatBST (List Nat × Nat)) : Bool :=
  checkMasksValidKeys nNS masks masks.keys

/-- Search for `TT 4` using the non-sink neighbor lists validated by `checkMasksValid`.
Return `true` if the search finds no occurrence. -/
def checkNoTT4Bit (masks : NatBST (List Nat × Nat)) : Bool :=
  masks.keys.all fun u0 =>
    match masks.lookup u0 with
    | none => true
    | some (ns0, m0) =>
      ns0.all fun u1 =>
        match masks.lookup u1 with
        | none => true
        | some (ns1, m1) =>
          let m01 := m0 &&& m1
          ns1.all fun u2 =>
            if m01.testBit u2 then
              match masks.lookup u2 with
              | none => true
              | some (_, m2) => (m01 &&& m2) == 0
            else true

/-- For masks passing `checkMasksValid` and `omitIdx ∈ {1, 2, 3, 5, 6, 8}`, search from
the starts in `keys` for `TT 5` with the indicated non-adjacent arc deleted.
Return `true` if the search finds no occurrence. -/
def checkNoTT5MinusBitKeys (omitIdx : Nat) (masks : NatBST (List Nat × Nat)) (keys : List Nat) : Bool :=
  let has02 := omitIdx != 1
  let has03 := omitIdx != 2
  let has04 := omitIdx != 3
  let has13 := omitIdx != 5
  let has14 := omitIdx != 6
  let has24 := omitIdx != 8
  keys.all fun u0 =>
    match masks.lookup u0 with
    | none => true
    | some (ns0, m0) =>
      ns0.all fun u1 =>
        match masks.lookup u1 with
        | none => true
        | some (ns1, m1) =>
          ns1.all fun u2 =>
            if !has02 || m0.testBit u2 then
              match masks.lookup u2 with
              | none => true
              | some (ns2, m2) =>
                ns2.all fun u3 =>
                  if (!has03 || m0.testBit u3) && (!has13 || m1.testBit u3) then
                    match masks.lookup u3 with
                    | none => true
                    | some (_, m3) =>
                      let m4 := if has04 then m3 &&& m0 else m3
                      let m4 := if has14 then m4 &&& m1 else m4
                      let m4 := if has24 then m4 &&& m2 else m4
                      m4 == 0
                  else true
            else true

/-- For masks passing `checkMasksValid` and `omitIdx ∈ {1, 2, 3, 5, 6, 8}`, run
`checkNoTT5MinusBitKeys` over all mask keys for the indicated non-adjacent deletion. -/
def checkNoTT5MinusBit (omitIdx : Nat) (masks : NatBST (List Nat × Nat)) : Bool :=
  checkNoTT5MinusBitKeys omitIdx masks masks.keys

def checkSharpTT4Bit (bits wlen nNS : Nat) (idTree : NatBST Nat)
    (masks : NatBST (List Nat × Nat)) : Bool :=
  wlen < 128 &&
  checkMasksValid nNS masks &&
  checkAdjCompleteBit bits wlen idTree masks &&
  checkNoTT4Bit masks

def checkSharpTT5MinusBit (omitIdx bits wlen nNS : Nat) (idTree : NatBST Nat)
    (masks : NatBST (List Nat × Nat)) : Bool :=
  wlen < 128 &&
  checkMasksValid nNS masks &&
  checkAdjCompleteBit bits wlen idTree masks &&
  checkNoTT5MinusBit omitIdx masks

theorem checkMasksValidKeys_drop_step (nNS : Nat) (masks : NatBST (List Nat × Nat))
    (xs : List Nat) (a b : Nat)
    (h1 : checkMasksValidKeys nNS masks ((xs.drop a).take b) = true)
    (h2 : checkMasksValidKeys nNS masks (xs.drop (a + b)) = true) :
    checkMasksValidKeys nNS masks (xs.drop a) = true := by
  unfold checkMasksValidKeys at h1 h2 ⊢
  exact list_all_drop_step a b h1 h2

theorem checkNoTT5MinusBitKeys_drop_step (omitIdx : Nat) (masks : NatBST (List Nat × Nat))
    (xs : List Nat) (a b : Nat)
    (h1 : checkNoTT5MinusBitKeys omitIdx masks ((xs.drop a).take b) = true)
    (h2 : checkNoTT5MinusBitKeys omitIdx masks (xs.drop (a + b)) = true) :
    checkNoTT5MinusBitKeys omitIdx masks (xs.drop a) = true := by
  unfold checkNoTT5MinusBitKeys at h1 h2 ⊢
  exact list_all_drop_step a b h1 h2

end XYXAvoid
