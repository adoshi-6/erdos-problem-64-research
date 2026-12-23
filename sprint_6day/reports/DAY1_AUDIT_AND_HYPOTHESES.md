# Day 1 Report: Repository Audit and Hypothesis Selection

Date: 2026-12-22
Branch: `agent-loop`
Starting commit: `dacf484` (Phase 9)

## 1. Independent Audit of Starting State

Before launching new experiments, we audited the repository state on `agent-loop`, the verified Lean 4 artifacts, the fetched arXiv LaTeX sources, and the Phase 7-9 logs:

- **Verified Lean 4 baseline (up to `dacf484`):**
  - `lean/agent/HeisenbergNonMetabelian.lean`, `HeisenbergFidelityAudit.lean`, `HeisenbergTau2.lean` (`lean4checker --fresh` exit 0).
  - `lean/agent/OddCyclePlusOneH1a.lean` and `OddCyclePlusOneH1aAudit.lean` (`lean4checker --fresh` exit 0; non-vacuity verified on Petersen and Dodecahedron).
- **Verified literature baseline:**
  - Ducoffe and Dumitru (`arXiv:2609.28594`, `/root/phase9/ducoffe/main_3.tex`): cubic graphs verified to `n = 48`, general `delta >= 3` graphs verified to `n = 40`; Lemma 2.1 (lines 205-217) states that every edge of a minimal counterexample lies on a `(2^k + 1)`-cycle for some `k >= 1` (including triangles `k = 1`).
  - Carr (`arXiv:2605.22844`, `/root/phase9/carr/main__10_.tex`) and Burkhart (`arXiv:2611.05060`).
- **Killed directions strictly excluded from this sprint:**
  - 2-factor component potentials (killed in Phase 7 by Petersen and `GP(9,2)`).
  - Spectrum-density conjectures (`W(c)`, `TR`, `TR-bip`), Hub Equalization, Lemma R (`2^j`-subdivisions), lazy-`C_8` CEGAR, shift-closed spectral predicates, and raw Hashimoto traces.

## 2. Three Plan Modifications Adopted

1. **Replaced 2-factor component potentials** with two live mechanisms: (a) symmetric differences `M_1 delta M_2` of perfect matchings in 3-connected cubic graphs, and (b) topological zero-homology walks in abelian voltage covers.
2. **Tightened H1a to H1a+ (`C_3 U C_5`)** to match Ducoffe and Dumitru Lemma 2.1 (`k >= 1` includes triangles).
3. **Started construction-directed disproof compute early** in parallel on `eq-server-ts`, targeting non-Cayley cubic Schreier coset graphs, irregular `delta >= 3` assemblies on `n in [41, 63]`, and strict `{C_4, C_8, C_16}`-free basin surgery on `G_78`.

## 3. Day 1 Experiments and Results

### 3.1 H1a+ and Non-Cubic H1a Local-Patch SAT (`sprint_6day/experiments/day1_h1a_extensions_v2.py`)
- `NonCubic_H1a_patch` (`delta >= 3`, `C_5`-only, no `C_4, C_8`): `N = 12` `UNSAT` (1.63s); `N = 14, 16` `TIMEOUT` at 25s (lazy CEGAR).
- `H1aplus_C5root` (cubic, root `C_5` + 5 distinct spokes, `C_3 U C_5`, no `C_4, C_8`): `UNSAT` at `N = 12` (0.16s), `N = 14` (0.39s), `N = 16` (0.60s).
- `H1aplus_C3root` (cubic, root `C_3` + 3 spokes, `C_3 U C_5`, no `C_4, C_8`): `N = 12` `UNSAT` (12.82s); `N = 14, 16` `TIMEOUT` at 25s.

### 3.2 Early Disproof Run 1: Non-Cayley Cubic Schreier Coset Graphs (`schreier_hunter.g` + `schreier_checker.c`)
- Filter discovery: even-order maximal subgroups contain involutions and therefore produce zero fixed-point-free involutions on `G/H`. Restricting to non-normal **odd-order** subgroups `H <= G` guarantees every involution acts fixed-point-freely on `G/H`.
- Tested 13 non-normal odd-order subgroups of index 56 to 220 across `A_6, L_2(8), L_2(11), L_2(13), L_2(17), A_7`:
  - **9,491** connected, simple, non-Cayley, non-vertex-transitive cubic Schreier coset graphs tested.
  - **977** avoided `{C_4, C_8}`.
  - **0** avoided `{C_4, C_8, C_16}`.
  - **0** counterexample candidates.
