# Day 2 Report: Odd-Cycle-Plus-One H1a+ and Perfect-Matching Alternating Cycles

Date: 2026-12-22
Branch: `agent-loop`

## 1. Theorem H1a+ (Triangles + Pentagons in Cubic Graphs): Proved and Kernel-Verified

Starting from the Day 1 `H1aplus_C3root` UNSAT signal at `N = 12`, we found an exact 10-line elementary proof that eliminates triangles completely in any `{C_4, C_8}`-free cubic graph whose edges all lie on `C_3` or `C_5`:

- **Theorem (`SprintOddCyclePlusOneH1aPlus.cubic_every_edge_on_C3_or_C5_has_C4_or_C8`):**
  Let `G` be any simple cubic graph (finite or infinite) with at least one edge such that every edge of `G` lies on a simple `C_3` or a simple `C_5`. Then `G` contains a simple `C_4` or a simple `C_8`.
- **Proof mechanism:**
  1. If `G` has no triangle, every edge lies on a `C_5`, and our Phase 8 theorem H1a (`AgentOddCyclePlusOneH1a.cubic_every_edge_on_C5_has_C4_or_C8`) yields `C_4` or `C_8`.
  2. Otherwise `G` contains a triangle `(u_1, u_2, u_3)` with three external spoke neighbors `(v_1, v_2, v_3)`. Assuming `G` is `{C_4, C_8}`-free, the vertices `v_1, v_2, v_3` are pairwise distinct, disjoint from `{u_1, u_2, u_3}`, and pairwise nonadjacent.
  3. No spoke edge `u_i v_i` can lie on a `C_3` (else `C_4`), so every spoke lies on a `C_5`. This forces each `v_i` to share a common neighbor with some `v_j` (`j != i`).
  4. By pigeonhole, some `v_b` (WLOG `v_2`) has a common neighbor `w_12` with `v_1` and a common neighbor `w_23` with `v_3`. If `w_12 != w_23`, then `(u_1, v_1, w_12, v_2, w_23, v_3, u_3, u_2)` is a simple `C_8`.
  5. Hence `w_12 = w_23 = w` with `N(w) = {v_1, v_2, v_3}`. Let `x_1` be the third neighbor of `v_1`. The edge `v_1 x_1` cannot lie on a `C_3` (both `u_1` and `w` already have degree 3), so it lies on a `C_5`. Every valid `C_5` through `v_1 x_1` either closes a `C_4` `(v_1, w, v_j, x_1)` or forces an edge `x_1 c` with `c` adjacent to `v_j` (`j in {2, 3}`), producing the simple `C_8` `(u_1, v_1, x_1, c, v_j, w, v_k, u_k)`.
- **Lean 4 verification:**
  - File: `sprint_6day/lean/OddCyclePlusOneH1aPlus.lean`
  - Compilation: `H1APLUS_LEAN_EXIT=0` (0 errors, 0 warnings, 0 `sorry`)
  - Axioms: `[propext, Classical.choice, Quot.sound]`
  - Independent kernel replay: `lean4checker --fresh OddCyclePlusOneH1aPlus` exited with code `0` (`H1APLUS_CHECKER_EXIT=0`).
- **Scope boundary:** This closes the full `k in {1, 2}` regime (`C_3 U C_5`) of Ducoffe and Dumitru Lemma 2.1 for cubic graphs. It does not close the mixed regime `H1b` (`C_3 U C_5 U C_9` or unbounded `k`).

## 2. Coverage Diagnostic for H1b (`C_3 U C_5 U C_9`)

Using `sprint_6day/experiments/day3_h1b_and_markstrom.py`:
- `G_78` (`n = 78`, `{C_4, C_8, C_16}`-free): `102 / 117` edges lie on `C_3 U C_5 U C_9` (66 on `C_3`, 55 on `C_5`, 9 on `C_9`); the 15 inter-gadget edges require `C_17` or `C_33`.
- `McGee` (`n = 24`, girth 7): `36 / 36` edges lie on `C_9`, and the graph contains `C_8` and `C_16`.
- `3xH7 + C3` (`n = 24`): `36 / 36` edges lie on `C_3 U C_5 U C_9`, and the graph contains `C_8` and `C_16`.

## 3. Perfect-Matching Alternating Cycles (`M_1 delta M_2`)

Testing the replacement hypothesis (whether 3-connected cubic graphs admit two perfect matchings `M_1, M_2` whose symmetric difference contains a `C_{2^k}`):

| Graph | `n` | PMs checked | Pairs with `C_{2^k}` | Power-of-2 lengths hit |
|---|---:|---:|---:|---|
| Petersen | 10 | 6 | 15 / 15 | `[8]` |
| `GP(7,2)`, `GP(7,3)` | 14 | 15 | 42 / 105 | `[8]` |
| `GP(9,2)` | 18 | 22 | 117 / 231 | `[8, 16]` |
| `GP(11,2)` | 22 | 45 | 550 / 990 | `[8, 16]` |
| `GP(13,2)` | 26 | 79 | 1,781 / 3,081 | `[8, 16]` |
| Coxeter | 28 | 84 | 462 / 3,486 | `[8, 16]` |
| `G_78` (`{C_4,C_8,C_16}`-free) | 78 | 120 (sampled) | 542 / 7,140 | `[32, 64]` |

Every tested 3-connected cubic graph (including `G_78`) has abundant `M_1 delta M_2` power-of-2 cycles. However, we found no proof mechanism converting minimum degree 3 into a guaranteed power-of-2 component of `M_1 delta M_2`, so this remains an empirical invariant.
