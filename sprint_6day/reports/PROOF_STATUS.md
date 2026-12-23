# PROOF STATUS: Erdos Problem #64 (Erdos-Gyarfas Conjecture)

Date: 2026-12-22
Branch: `agent-loop`

## Overall Status

**OPEN (NOT PROVED, NOT DISPROVED)**

- Full conjecture (`delta(G) >= 3 => exists k >= 2, G has simple C_{2^k}`): **OPEN**.
- Genuine counterexample found: **NO** (0 candidates across 10,960 non-Cayley cubic Schreier graphs, 216,000 irregular gadget SA proposals, and 200,000 strict `{C_4, C_8, C_16}`-free `G_78` surgery proposals).

## New Kernel-Verified Theorems Produced in This Sprint

All four theorems below have 0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`, and passed independent `lean4checker --fresh` replay with exit code 0:

1. `SprintAbelianVoltageK4.abelian_voltage_K4_has_C4_or_C8_or_C16` (`sprint_6day/lean/AbelianVoltageK4.lean`): **VERIFIED**.
2. `SprintAbelianVoltageK23.abelian_voltage_K23_has_C4_or_C8_or_C16_or_C32` (`sprint_6day/lean/AbelianVoltageK23.lean`): **VERIFIED**.
3. `SprintAbelianVoltageDyadicBarbell.abelian_voltage_barbell_has_cycle` & `abelian_voltage_dyadic_barbell_has_pow2_cycle` (`sprint_6day/lean/AbelianVoltageDyadicBarbell.lean`): **VERIFIED**.
4. `SprintOddCyclePlusOneH1aPlus.cubic_every_edge_on_C3_or_C5_has_C4_or_C8` (`sprint_6day/lean/OddCyclePlusOneH1aPlus.lean`): **VERIFIED**.

## Honest Claim Classification

- **Does any of these four theorems close the full Erdos-Gyarfas conjecture?** No. Theorems 1-3 require abelian voltage-cover symmetry; Theorem 4 requires every edge of a cubic graph to lie on `C_3` or `C_5` (`k in {1, 2}` of Ducoffe and Dumitru Lemma 2.1).
- **Are these theorems non-vacuous and non-asymptotic?** Yes. They hold for all abelian groups (finite or infinite) and all cubic graphs (finite or infinite) satisfying their hypotheses, with explicit finite witness constructions.
