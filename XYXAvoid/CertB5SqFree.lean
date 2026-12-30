/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.TT5Check
import XYXAvoid.CertB5SSolsTree -- serialize CI lake build RAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

def b5SqFreeList : List (List (Fin 5) × List (Fin 5) × List (Fin 5)) :=
  [
  ([], [], []),
  ([], [d2], [d0]),
  ([], [d2], [d2]),
  ([], [d2], [d4]),
  ([], [d4], [d0]),
  ([], [d4], [d4]),
  ([], [d4,d2], [d4]),
  ([d0], [d0], [d0]),
  ([d0], [d0], [d1]),
  ([d0], [d0], [d2]),
  ([d0], [d0], [d3]),
  ([d0], [d0], [d4]),
  ([d0], [d2], [d0]),
  ([d0], [d2], [d1]),
  ([d0], [d2], [d2]),
  ([d0], [d2], [d3]),
  ([d0], [d2], [d4]),
  ([d0], [d3], [d0]),
  ([d0], [d3], [d1]),
  ([d0], [d3], [d2]),
  ([d0], [d3], [d3]),
  ([d0], [d3], [d4]),
  ([d0], [d2,d3], [d2]),
  ([d0], [d4,d2], [d4]),
  ([d0], [d4,d2,d3], [d4]),
  ([d1], [d1], [d0]),
  ([d1], [d1], [d1]),
  ([d1], [d1], [d2]),
  ([d1], [d1], [d3]),
  ([d1], [d1], [d4]),
  ([d1], [d4], [d0]),
  ([d1], [d4], [d2]),
  ([d1], [d4], [d4]),
  ([d1], [d2,d1], [d0]),
  ([d1], [d2,d1], [d2]),
  ([d1], [d2,d1], [d4]),
  ([d1], [d4,d2,d1], [d4]),
  ([d2], [d0], [d0]),
  ([d2], [d2], [d0]),
  ([d2], [d2], [d1]),
  ([d2], [d2], [d2]),
  ([d2], [d2], [d3]),
  ([d2], [d2], [d4]),
  ([d2], [d3], [d1]),
  ([d2], [d3], [d3]),
  ([d2], [d2,d3], [d2]),
  ([d2], [d4,d2], [d0]),
  ([d2], [d4,d2], [d4]),
  ([d2], [d4,d2,d3], [d4]),
  ([d3], [d0], [d0]),
  ([d3], [d0], [d4]),
  ([d3], [d2], [d0]),
  ([d3], [d2], [d1]),
  ([d3], [d2], [d2]),
  ([d3], [d2], [d3]),
  ([d3], [d2], [d4]),
  ([d3], [d3], [d0]),
  ([d3], [d3], [d1]),
  ([d3], [d3], [d2]),
  ([d3], [d3], [d3]),
  ([d3], [d3], [d4]),
  ([d3], [d2,d3], [d0]),
  ([d3], [d2,d3], [d2]),
  ([d3], [d2,d3], [d4]),
  ([d3], [d4,d2], [d4]),
  ([d3], [d4,d2,d3], [d4]),
  ([d4], [d1], [d1]),
  ([d4], [d1], [d3]),
  ([d4], [d4], [d0]),
  ([d4], [d4], [d1]),
  ([d4], [d4], [d2]),
  ([d4], [d4], [d3]),
  ([d4], [d4], [d4]),
  ([d4], [d2,d1], [d2]),
  ([d4], [d4,d2,d1], [d4])
]

def b5SqFreeTree : NatBST Unit :=
  (.node 98369 () (.node 33026 () (.node 32835 () (.node 321 () (.node 195 () (.node 193 () (.node 0 () .leaf .leaf) .leaf) (.node 197 () .leaf .leaf)) (.node 32833 () (.node 2757 () (.node 325 () .leaf .leaf) .leaf) (.node 32834 () .leaf .leaf))) (.node 32963 () (.node 32961 () (.node 32837 () (.node 32836 () .leaf .leaf) .leaf) (.node 32962 () .leaf .leaf)) (.node 32965 () (.node 32964 () .leaf .leaf) (.node 33025 () .leaf .leaf)))) (.node 65668 () (.node 35525 () (.node 33029 () (.node 33028 () (.node 33027 () .leaf .leaf) .leaf) (.node 34563 () .leaf .leaf)) (.node 65666 () (.node 65665 () (.node 55045 () .leaf .leaf) .leaf) (.node 65667 () .leaf .leaf))) (.node 67201 () (.node 65859 () (.node 65857 () (.node 65669 () .leaf .leaf) .leaf) (.node 65861 () .leaf .leaf)) (.node 67205 () (.node 67203 () .leaf .leaf) (.node 87685 () .leaf .leaf))))) (.node 131329 () (.node 101061 () (.node 98501 () (.node 98499 () (.node 98498 () (.node 98497 () .leaf .leaf) .leaf) (.node 98500 () .leaf .leaf)) (.node 100099 () (.node 98564 () (.node 98562 () .leaf .leaf) .leaf) (.node 101057 () .leaf .leaf))) (.node 131266 () (.node 131141 () (.node 131137 () (.node 120581 () .leaf .leaf) .leaf) (.node 131265 () .leaf .leaf)) (.node 131268 () (.node 131267 () .leaf .leaf) (.node 131269 () .leaf .leaf)))) (.node 163970 () (.node 132865 () (.node 131332 () (.node 131331 () (.node 131330 () .leaf .leaf) .leaf) (.node 131333 () .leaf .leaf)) (.node 133829 () (.node 132869 () (.node 132867 () .leaf .leaf) .leaf) (.node 153349 () .leaf .leaf))) (.node 164164 () (.node 164162 () (.node 164161 () (.node 163972 () .leaf .leaf) .leaf) (.node 164163 () .leaf .leaf)) (.node 165507 () (.node 164165 () .leaf .leaf) (.node 185989 () .leaf .leaf))))))

theorem b5SqFree_tree_match :
    bstMatchesList b5SqFreeTree (fun s => packSqState s.1 s.2.1 s.2.2) (fun _ => ()) b5SqFreeList = true := rfl

theorem b5SqFree_closed_ok :
    checkB5SqFreeClosed b5SqFreeList b5SqFreeTree = true := rfl

end XYXAvoid
