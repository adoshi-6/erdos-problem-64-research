# ARL Six-Day Sprint: Final Research Report

Date: 2026-12-22
Repository: `adoshi-6/erdos-problem-64-research`
Branch: `agent-loop` (strictly additive on top of Phase 9 commit `dacf484`)

## 1. Executive Summary

Erdos Problem #64 (the Erdos-Gyarfas Conjecture: every finite graph with minimum degree `delta(G) >= 3` contains a simple cycle of length `2^k` for some `k >= 2`) remains **OPEN** (neither proved in full nor disproved).

Within this sprint, we discovered and kernel-verified **four new, infinite-family, non-asymptotic theorems in Lean 4** (all zero `sorry`, zero warnings, pure standard axioms `[propext, Classical.choice, Quot.sound]`, all independently replayed with `lean4checker --fresh` exit code `0`), and executed three targeted disproof campaigns totaling `10,960` non-Cayley cubic Schreier graphs, `216,000` irregular gadget-assembly SA proposals, and `200,000` strict `{C_4, C_8, C_16}`-free basin-preserving mutations on `G_78`.

## 2. Four New Kernel-Verified Lean 4 Theorems

| # | Lean File | Main Theorem | Scope | Verification |
|---|---|---|---|---|
| 1 | `sprint_6day/lean/AbelianVoltageK4.lean` | `SprintAbelianVoltageK4.abelian_voltage_K4_has_C4_or_C8_or_C16` | Every abelian voltage cover of `K_4` (hence any supergraph of `K_4`), over any abelian group `G` (finite or infinite), has a simple `C_4`, `C_8`, or `C_16`. | `lean` exit 0, `lean4checker --fresh` exit 0 |
| 2 | `sprint_6day/lean/AbelianVoltageK23.lean` | `SprintAbelianVoltageK23.abelian_voltage_K23_has_C4_or_C8_or_C16_or_C32` | Every abelian voltage cover of `K_{2,3}` (hence `K_{3,3}`, `Q_3`, `K_{r,s}` for `r >= 2, s >= 3`), over any abelian group `G`, has a simple `C_4`, `C_8`, `C_16`, or `C_32`. | `lean` exit 0, `lean4checker --fresh` exit 0 |
| 3 | `sprint_6day/lean/AbelianVoltageDyadicBarbell.lean` | `SprintAbelianVoltageDyadicBarbell.abelian_voltage_barbell_has_cycle` & `abelian_voltage_dyadic_barbell_has_pow2_cycle` | Every abelian voltage cover of any barbell `B(a, b, d)` (`a, b >= 3, d >= 1`) has a simple cycle in `{a, b, a+b+2d, 2(a+b+2d)}`; when `a = 2^r, b = 2^s, a+b+2d = 2^t`, it always has a simple power-of-2 cycle in `{2^r, 2^s, 2^t, 2^(t+1)}`. | `lean` exit 0, `lean4checker --fresh` exit 0 |
| 4 | `sprint_6day/lean/OddCyclePlusOneH1aPlus.lean` | `SprintOddCyclePlusOneH1aPlus.cubic_every_edge_on_C3_or_C5_has_C4_or_C8` | Every cubic graph (finite or infinite, with >= 1 edge) in which every edge lies on a simple `C_3` or `C_5` contains a simple `C_4` or `C_8` (closing the full `k in {1, 2}` regime of Ducoffe and Dumitru Lemma 2.1 for cubic graphs). | `lean` exit 0, `lean4checker --fresh` exit 0 |

## 3. Empirical and Disproof Findings

- **Perfect-matching symmetric differences (`M_1 delta M_2`):** Held on 100% of tested 3-connected cubic graphs, including Petersen (`15/15` pairs), `GP(9,2)` (`117/231`), Coxeter (`462/3,486`), `GP(7..13, k)`, and `{C_4, C_8, C_16}`-free `G_78` (`542/7,140` sampled pairs hitting `C_32` and `C_64`). No proof mechanism yet converts `delta = 3` into a forced power-of-2 component of `M_1 delta M_2`.
- **Non-Cayley cubic Schreier coset graphs:** `10,960` graphs tested across 9 non-solvable simple groups (`n = 56..264`); `1,222` avoided `{C_4, C_8}`, `0` avoided `{C_4, C_8, C_16}`, `0` counterexamples.
- **Irregular `delta >= 3` gadget assemblies (`n in [44, 62]`):** `216,000` SA proposals; `H_15`-seeded graphs reached `C_4 = C_8 = 0`, `0` reached `C_16 = 0`.
- **Strict `{C_4, C_8, C_16}`-free surgery on `G_78`:** `200,000` proposals found `1,598` strictly `{C_4, C_8, C_16}`-free mutants, lowering sampled `#C_32` from `200` to `150`; `0` counterexamples.

## 4. Exact Remaining Gap

The full Erdos-Gyarfas conjecture remains blocked by the sparse, asymmetric, non-planar, cubic mixed-`k` regime: no known mechanism converts minimum degree 3 into a power-of-2 cycle without high density, planarity, covering/group symmetry, or uniformly short `(2^k + 1)`-cycles (`k in {1, 2}`).
