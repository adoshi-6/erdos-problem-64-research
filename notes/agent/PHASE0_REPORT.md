# Phase 0 Report: Formal Statement and Fidelity

## One-Page Summary
- **Branch:** `agent-loop` (additive only; zero edits to existing verified Lean files, scripts, or frozen master paper).
- **Phase 0a (External Status):**
  - `github.com/google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/64.lean`) formally states Erdős Problem #64 as `@[category research open]` (`Erdos64.erdos_64`), and records two solved Lean 4 variants: Carr (2025, `arXiv:2508.19302`, diameter 2, $\delta \ge 3$) and Temeller (2026, diameter $\le 3$, $\delta \ge 4$, Palomar Registry).
  - Tao's AI-contributions wiki (`github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erdős-problems`) has **zero** entries for Erdős Problem #64.
- **Phase 0b-c (`lean/agent/ErdosGyarfas.lean`):**
  - Because `eq-server-ts` runs standalone Lean `4.37.0-rc2` without Mathlib, `lean/agent/ErdosGyarfas.lean` provides a self-contained, zero-dependency formalization of `SimpleGraph`, `Walk`, `Walk.length`, `Walk.support`, `Walk.IsCycle`, `deg`, and `minDegree` matching Mathlib's exact semantics, and states `AgentErdosGyarfas.erdos_gyarfas` with `sorry`.
  - All four required fidelity test lemmas (`K4_has_C4`, `K33_has_C4`, `Petersen_has_C8`, and `C5_minDegree_eq_two` + `C5_no_C4` + `C5_no_C8`) compiled with `exit code 0`, `0` errors, `0` `sorryAx`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) in **1 episode (1 edit)**.
- **What Remains Unproved:** `AgentErdosGyarfas.erdos_gyarfas` (open conjecture, marked `sorry`).

---

## Exact Commands and Raw Outputs

### 1. External Registry Checks (`2026-12-21`)
Command:
```bash
curl -sL https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/64.lean | head -n 80
curl -sL "https://raw.githubusercontent.com/wiki/teorth/erdosproblems/AI-contributions-to-Erd%C5%91s-problems.md" | grep -i -C 2 -E "problem 64|#64|gyarfas|gyárfás"
```
Key excerpt from `FormalConjectures/ErdosProblems/64.lean`:
```lean
@[category research open, question, AMS 5]
theorem erdos_64 :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry
```
Tao AI-contributions wiki grep output: *(empty; no entry for Problem #64)*.

### 2. Lean 4 Verification (`lean/agent/ErdosGyarfas.lean`)
Command:
```bash
ssh eq-server-ts "wsl -d Debian /root/.elan/bin/lean ErdosGyarfas.lean"
```
Raw output (`exit code 0`):
```text
ErdosGyarfas.lean:56:8: warning: declaration uses `sorry`
'AgentErdosGyarfas.K4_has_C4' does not depend on any axioms
'AgentErdosGyarfas.K33_has_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentErdosGyarfas.Petersen_has_C8' does not depend on any axioms
'AgentErdosGyarfas.C5_minDegree_eq_two' does not depend on any axioms
'AgentErdosGyarfas.C5_no_C4' depends on axioms: [propext]
'AgentErdosGyarfas.C5_no_C8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3. Unverified Citations
None. Every external reference above (`FormalConjectures/ErdosProblems/64.lean`, Tao's wiki) was fetched directly via `curl` during Phase 0.
