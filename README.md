# Towards the Erdős-Gyárfás Conjecture: Unified Master Paper

This directory holds the unified, self-contained manuscript consolidating our verified asymptotic and non-asymptotic theorems on Erdős Problem #64 ($\delta(G) \ge 3 \implies \exists C_{2^k}, k \ge 2$).

## Contents

- `paper/erdos_gyarfas_master_paper.tex` / `.pdf`: Self-contained `amsart` manuscript proving:
  1. **Theorem 1 (High-Girth $r$-Regular Graphs, $r \ge 3$):** Absolute constants $C_0, C, c, n_0 > 0$ (independent of $r$) eliminating every $r$-regular graph on $n \ge n_0$ vertices with $\operatorname{girth}(G) > C_0(\log_2\log_2 n)^4$ (no expansion, connectivity, or symmetry assumption).
  2. **Theorem 2 (Small-Cut Certificates & Odd-Left-Endpoint Parity Exclusion):** Unconditional $2$-edge-cut certificates ($r_1 \ne r_2$, $2^k + 1 \in L_1^{(1)} + L_2^{(1)}$, $2^m + 2 \in L_1^{(2)} + L_2^{(2)}$), bipartite parity impossibility, ring implication ($\max S_K \ge 2\min S_K + 1$), and elimination of every $C_3$-, $H_{15}$-, or mixed $C_3$/$H_{15}$ cubic vertex-expansion as a minimal counterexample (all finite $n$).
  3. **Theorem 3 (Mixed-Degree Eliminations):** Hub-neighbor suppression, unconditional elimination of $G[L] = \bigsqcup C_3$, and the distance-$1$ contraction criterion for $G[L] = \bigsqcup C_5$ (all finite $n$).
  4. **Theorem 4 (Master Reduction):** Reduces any minimum-order, minimum-size counterexample to three explicit remaining open regimes, with zero handwaving.

## Companion Verification Repositories

- High-girth constants & log-space checks: `https://github.com/adoshi-6/high-girth-cubic-power-of-2-cycles` (commit `4154610`)
- Small-cut `nauty-geng` checks (N3 traps & N4 $n \le 15$ $3$-edge-cut classification): `https://github.com/adoshi-6/erdos-gyarfas-cut-obstructions` (commit `6d4280b`)
