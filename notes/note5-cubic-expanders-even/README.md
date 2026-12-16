# Exact Even Cycle Lengths and Power-of-2 Cycles in High-Girth Cubic Expanders

Companion repository for **Note 5**: *Exact Even Cycle Lengths and Power-of-2 Cycles in High-Girth Cubic Expanders* (Aryan Doshi, December 2026).

## Main Result (Theorem 1)
For every $0 < \alpha \le 1/3$, there exist $C = C(\alpha) > 0$, $c = c(\alpha) > 0$, and $n_0 = n_0(\alpha)$ such that every $n$-vertex ($n \ge n_0$) $3$-regular $\alpha$-expander $G$ with $\operatorname{girth}(G) > 25 \log_2 \log_2 n$ contains a simple cycle of **every even length** $\ell \in [C \log^2 n, c n / \log^2 n]$ (and every integer length in that interval if $G$ is non-bipartite). In particular, $G$ contains $\Omega(\log n)$ power-of-$2$ cycles.

The proof is completely self-contained (requiring neither vertex-transitivity nor local expansion $\beta > 1/2$):
- **Lemma 7 (Binary-Tree Adjuster Packing):** Uses a girth-driven shortcutting loop inside a radius-$O((\log \log n)^2)$ buffer to pack $M = \Theta_\alpha(\log^2 n)$ simple $(s_0, r_0, 1)$-adjusters at pairwise distance $\ge 4\ell_0 + 1$, plus one global step-$1$ adjuster from a shortest odd cycle when $G$ is non-bipartite.
- **Lemmas 1 to 6:** Constant-rate $\Delta = 3$ versions of deletion stability, short connection, linear-size small-radius ball (`cl-egg`), 2-expansion enlarging (`lem-large-exp`), approximate-length path (`lem-conexp`), and a short pigeonhole expansion lemma.

## Contents
- `paper/note5_cubic_expander_even_cycles.tex` and `.pdf`: Full self-contained `amsart` manuscript.
- `scripts/verify_note5_constants_and_examples.py`: Deterministic verification of all numerical inequalities and cubic examples.
- `.github/workflows/verify.yml`: Continuous-integration workflow running the verification script.
