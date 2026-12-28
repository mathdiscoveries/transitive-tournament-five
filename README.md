# The Transitive Tournament on Five Vertices Is 2-Avoidable (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving unconditionally that the 10-fragment $\mathrm{xyx}$-formula $F_{\mathrm{TT}_5}$ is $2$-avoidable via $U = \tau(b_5)$, establishing the exact threshold for all $k \ge 3$ ($F_{\mathrm{TT}_k}$ is $2$-avoidable if and only if $k \ge 5$), and certifying sharp finite unavoidability for $\mathrm{TT}_3$, $C_3$, $\mathrm{TT}_4$, and all $10$ single-arc deletions $\mathrm{TT}_5 - e_{ij}$.

- **Coverage:** 5 of 5 main results (100%), 7 of 7 proved preprint claims (597 audited declarations, 28 compared theorems in `Challenge.lean` / `Solution.lean`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Status:** Unrefereed. Generated and checked by AI systems built and directed by Tyler B. Hughes.
- **Companion page & working paper:** https://mathdiscoveries.org/results/transitive-tournament-five

## Prior Work and Antecedents

- **Pascal Ochem, Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"* ([arXiv:2005.05505](https://arxiv.org/abs/2005.05505), [doi:10.37236/9676](https://doi.org/10.37236/9676)) — Introduces xyx-formulas of digraphs, morphism b_5, and poses 2-avoidability of TT_5 in Section 7. Preprint: https://arxiv.org/abs/2005.05505 (arXiv:2005.05505).
- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of formulas with two variables"*, Electron. J. Combin. 24(4) (2017), #P4.30 (`https://arxiv.org/abs/1606.03955`, arXiv:1606.03955) — Determines 2-avoidability for all formulas with at most two variables.
- **Guilhem Gamard, Pascal Ochem, Gwénaël Richomme, and Patrice Séébold**, *"Avoidability of circular formulas"*, Theor. Comput. Sci. 726 (2018), 1–4 (`https://arxiv.org/abs/1610.04439`, arXiv:1610.04439) — Establishes the exact avoidability index of circular formulas $C_i$.
- **Antoine Domenech and Pascal Ochem**, *"Doubled patterns with reversal and square-free doubled patterns"* (2021, `https://arxiv.org/abs/2105.04673`, arXiv:2105.04673) — Treats 3-variable minimally nice formulas including $F_{C_3} = ABA.BCB.CAC$.
- **Golnaz Badkobeh and Pascal Ochem**, *"More characterizations of morphic words"* (2023, `https://arxiv.org/abs/2312.10757`, arXiv:2312.10757) — Characterizes binary images $h_{12}(b_5)$ and $c(b_5)$ by avoidance constraints; the companion verification archive confirms $U = \tau(b_5)$ has a different factor set from both.
- **M. Lothaire**, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its Applications, Vol. 90, Cambridge University Press (2002, `https://doi.org/10.1017/CBO9781107326019`, DOI: 10.1017/CBO9781107326019) — General background reference for pattern avoidability (Chapter 3; metadata verified via Crossref, print volume unread).
- Pascal Ochem, "The avoidability indices of formulas" ([arXiv:2612.26006](https://arxiv.org/abs/2612.26006)).
- Pascal Ochem, "Undecidability of binary avoidability for triples of distinct variables" ([arXiv:2612.33867](https://arxiv.org/abs/2612.33867)).
- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"*, Electron. J. Combin. 28(1) (2021), #P1.4 (`https://doi.org/10.37236/9593`, `https://arxiv.org/abs/2005.05505`, arXiv:2005.05505) — Introduces xyx-formulas of digraphs, morphism $b_5$, homomorphism monotonicity (Lemma 18), and poses 2-avoidability of $\mathrm{TT}_5$ in Section 7.
