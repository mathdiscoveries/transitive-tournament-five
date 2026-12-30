# `XYXAvoid`: Lean 4 library

This library formalizes 2-avoidability of the xyx-formulas of transitive
tournaments. Its main results:

- the binary word `U = τ(b5)` avoids the xyx-formula of the transitive
  tournament `TT 5`, so `TT 5` is 2-avoidable;
- for every `k ≥ 3`, `TT k` is 2-avoidable if and only if `k ≥ 5`;
- sharp finite unavoidability of `TT 3` and `C3` (length 17), of `TT 4`
  (length 47) and of each of the 10 one-arc deletions `TT 5 - e`.

These answer the question about `TT 5` posed in Section 7 of P. Ochem and
M. Rosenfeld, *Avoidability of palindrome patterns*, Electron. J. Combin.
28(1) (2021), #P1.4, https://doi.org/10.37236/9593.

Every theorem compared by `../comparator.json` is proved here outright: none
takes a hypothesis standing for an unchecked computation. Small decision trees are in `Tournaments.lean`,
as is the shared length-16 witness. The longer sharp witnesses are in `SharpCert.lean` and large certificate tables in
`Cert*.lean`. Lean checks these data with proved checkers. No declaration
uses `sorry` or `native_decide`; the axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Modules

| Module | Contents |
|---|---|
| `Basic` | Factors of finite and infinite words, occurrences of the xyx-formula of a loopless digraph, 2-avoidability, homomorphism monotonicity (`avoidable2_of_hom`), `TT k` and `C3`. |
| `Morphisms` | Prolongable morphisms and their fixed points: `b5`, `U = τ(b5)`, `nar` and its images; iterate lengths, prefixes, and short occurrences of `C3`, `TT 3` and `TT 4` in `U`. |
| `Descent` | Prefix and suffix codes, injectivity of `fB5` and `τ` on factors of `b5`, the bigram invariant `ValidB5`, and well-founded descent soundness (`freeze_or_desub_soundness`). |
| `Tournaments` | Decision trees for `TT 3` and `C3` at length 17, avoiding words of length 16, and the threshold `tt_k_avoidability_threshold` stated with its two inputs as hypotheses. |
| `Census` | The 4-vertex loopless digraphs up to isomorphism (`4096` masks, `217` nonempty classes); `four_var_classification` assumes avoidability for 7 classes (`h_min7`) and unavoidability for 5 (`h_max5`). For masks with at most 8 arcs, `four_var_le8_unavoidable` needs only `h_max5` of those two inputs. They are not compared theorems. |
| `B5IET`, `IETCheck` | Five-interval coding of `b5` using integer coefficient pairs for endpoints `(a + bφ)/1024` and directed bounds when halving. |
| `B5Sync`, `TauSync` | Decoders for `fB5` and `τ` with their soundness proofs; `b5_squarefree`. |
| `TT5Check`, `FastChecks`, `TT5Avoid` | Certificate checkers for `U` avoiding `TT 5`, their soundness, and `U_avoids_tt5`. |
| `TreeCheck`, `TreeCore`, `SharpCheck`, `SharpCore`, `SharpCert` | Bit-packed decision trees and sharpness checkers, with soundness proofs. |
| `PropTT4Min` | `tt4_unavoidable_47`, `tt4_sharp_46`, `tt4_not_avoidable2`, `tt5Minus_all_unavoidable_sharp` and `prop_tt4_min_unconditional`. |
| `MaxLean` | `thm_tt5_avoid_unconditional` and `thm_threshold_unconditional` (the threshold with both hypotheses discharged). |
| `Cert*` | Certificate data checked by the kernel. |
| `Draft2` | Imports the whole library. |
| `Verify`, `VerifyDraft2`, `VerifyMaxLean` | `#print axioms` for the 616 explicitly listed public theorems and lemmas of the library (excluding `Sanity.lean`, non-theorem declarations, and compiler auxiliaries such as `*.eq_1`; `VerifyMaxLean`: 382 of them). |

## Check records

| File | Records |
|---|---|
| `receipt.json` | The local check of this library with `Verify.lean` as its axiom file: the result, the SHA-256 of each of the 90 Lean source files and of the `#print axioms` output (`axioms.out`), and the number of declarations checked (616). |
| `receipt-draft2.json` | The same record with `VerifyDraft2.lean` as the axiom file and `axioms-draft2.out` as its output. This older check uses the same 616 axiom queries. `../README.md` refers to `Verify.lean`, whose record is `receipt.json`. |

## Compared theorems

`../Challenge.lean` states 28 theorems; `../Solution.lean` imports this
library, which proves each one under the same name and with the same
statement.

| Module | Theorems |
|---|---|
| `MaxLean` | `thm_tt5_avoid_unconditional`, `thm_threshold_unconditional` |
| `TT5Avoid` | `U_avoids_tt5`, `tt5_avoidable2` |
| `Tournaments` | `tt3_unavoidable_17`, `tt3_not_avoidable2`, `tt3_sharp_16`, `c3_unavoidable_17`, `c3_sharp_16` |
| `PropTT4Min` | `tt4_unavoidable_47`, `tt4_not_avoidable2`, `tt4_sharp_46`, `tt5Minus_all_unavoidable_sharp`, `prop_tt4_min_unconditional` |
| `Descent` | `fB5_strictly_expanding_on_validB5`, `iterMorph_fB5_3_length_ge`, `applyMorph_tau_injective_on_b5_factors`, `validB5_of_isFactorInf_b5`, `fB5_isSuffixCode`, `applyMorph_fB5_injective`, `freeze_or_desub_soundness` |
| `Basic` | `avoidable2_of_hom` |
| `B5Sync` | `b5_squarefree` |
| `Morphisms` | `b5_iter_lengths`, `b5_prefix_17`, `C3_occurs_U_prefix7`, `TT3_occurs_U_prefix9`, `TT4_occurs_U_prefix13` |
