# The Transitive Tournament on Five Vertices Is 2-Avoidable (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving unconditionally that the 10-fragment $\mathrm{xyx}$-formula $F_{\mathrm{TT}_5}$ is $2$-avoidable via $U = \tau(b_5)$, establishing the exact threshold for all $k \ge 3$ ($F_{\mathrm{TT}_k}$ is $2$-avoidable if and only if $k \ge 5$), and certifying sharp finite unavoidability for $\mathrm{TT}_3$, $C_3$, $\mathrm{TT}_4$, and all $10$ single-arc deletions $\mathrm{TT}_5 - e_{ij}$.

- **Coverage:** 5 of 5 main results (100%), 7 of 7 proved preprint claims (597 audited declarations, 28 compared theorems in `Challenge.lean` / `Solution.lean`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Status:** Unrefereed. Generated and checked by AI systems built and directed by Tyler B. Hughes.
- **Companion page & working paper:** https://mathdiscoveries.org/results/transitive-tournament-five

## Prior Work and Antecedents

- **Pascal Ochem, Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"* ([arXiv:2005.05505](https://arxiv.org/abs/2005.05505), [doi:10.37236/9676](https://doi.org/10.37236/9676)) — Introduces xyx-formulas of digraphs, morphism b_5, and poses 2-avoidability of TT_5 in Section 7. Preprint: https://arxiv.org/abs/2005.05505 (arXiv:2005.05505).
