# Phase 8 Report: Kernel-Verified Odd-Cycle-Plus-One Theorem H1a and Construction-Directed Counterexample Search

Date: 2026-12-22 / 2026-12-23 UTC  
Branch: `agent-loop` (strictly additive; no existing verified files edited)

## 1. Immediate Verification: Minimum Degree of $B_{18}$
Confirmed from [sat_exact_g_table_results.json](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/notes/note2-2degenerate-density/scripts/sat_exact_g_table_results.json): $B_{18}$ has minimum degree 2 (degree sequence `[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6]`, six degree-2 vertices). It refutes the edge-density bound $\mathrm{ex}_{\mathrm{pow2}}(n) < 3n/2$, and is not a counterexample to Erdős Problem #64.

---

## 2. Experiment 1 (Direction 1 — Odd-Cycle-Plus-One Structure): Theorem H1a PROVED & KERNEL-VERIFIED

### 5-Point Discipline Check
1. **Exact statement (H1a):** Every nonempty cubic graph $G$ (finite or infinite) in which every edge lies on a simple 5-cycle contains either a simple 4-cycle ($C_4$) or a simple 8-cycle ($C_8$).
2. **Direct link to Erdős #64:** By Ducoffe-Dumitru (`arXiv:2609.28594`, Lemma 2.1), every edge of a minimal counterexample lies on a $(2^k + 1)$-cycle. H1a settles the uniform $k = 2$ base case for cubic graphs using purely local 5-cycle intersection geometry (Directions 1 and 2).
3. **Exact falsifier:** Any $\{C_4, C_8\}$-free cubic graph with every edge on a $C_5$.
4. **Result:** **PROVED** in [OddCyclePlusOneH1a.lean](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/lean/agent/OddCyclePlusOneH1a.lean) (`cubic_every_edge_on_C5_has_C4_or_C8`), compiled with Lean `4.37.0-rc2` (`0` errors, `0` warnings, `0` `sorry`, pure standard axioms `[propext, Classical.choice, Quot.sound]`) and independently replayed with `lean4checker --fresh` (`CHECKER_EXIT=0`).
5. **Proof mechanism and honest scope:**
   - Start from any $C_5 = (v_0, v_1, v_2, v_3, v_4)$ (chordless by $C_4$-freeness) with third neighbors $w_i \notin V(C_5)$.
   - Apply the $C_5$-edge-cover hypothesis to spoke $v_0 w_0$: the resulting $C_5'$ must share either 1 edge with $C_5$ (immediately yielding a simple $C_8$ or $C_4$) or 2 consecutive edges $v_0 - v_1 - v_2$ (forcing the ear edge $w_0 w_2$).
   - Applying the $C_5$-edge-cover hypothesis to the middle spoke $v_1 w_1$ forces one of two symmetric subcases, both of which close an explicit simple $C_8$ (or $C_4$).
   - **Boundary of H1a:** Uses $\deg(v) = 3$ (to force $C_5'$ through $v_0$ to share an edge with $C_5$ and to forbid 4-neighbor collisions at $v_3, v_4$) and uniform $k = 2$ (all edges on $C_5$). Extending to mixed $k \in \{2, 3\}$ (Hypothesis H1b: every edge on $C_5$ or $C_9$ forces $C_4, C_8,$ or $C_{16}$) is the next direct target.

---

## 3. Experiment 2 (Direction 8 — Construction-Directed Search for $C_4 = C_8 = C_{16} = C_{32} = \emptyset$)

### 5-Point Discipline Check
1. **Exact statement tested:** Does any cubic graph in five structured construction families (Generalized Petersen $\mathrm{GP}(m, s)$, periodic `LCF2`, periodic `LCF4`, abelian $\mathbb{Z}_m$-voltage lifts of $K_4, K_{3,3}, \text{Petersen}$, or random non-abelian permutation lifts of $K_4, K_{3,3}, \text{Petersen}$) avoid all of $C_4, C_8, C_{16}, C_{32}$?
2. **Direct link to Erdős #64:** Any hit at $n \le 63$ is an immediate disproof of Erdős #64; any hit at $n \ge 64$ is a direct counterexample candidate for $C_{64}$ testing.
3. **Exact falsifier (of the conjecture):** A simple cubic graph verified by exact MITM to have $C_4 = C_8 = C_{16} = C_{32} = 0$ (and no larger $C_{2^k}$).
4. **Result (`48,093` structured cubic graphs tested, exact MITM verification):**

| Construction Family | Order Range $N$ | Graphs Tested | Avoid $\{C_4, C_8\}$ | Avoid $\{C_4, C_8, C_{16}\}$ | Avoid $\{C_4, C_8, C_{16}, C_{32}\}$ |
|---|---:|---:|---:|---:|---:|
| Generalized Petersen $\mathrm{GP}(m, s)$ | $50..300$ | 5,229 | 0 | 0 | 0 |
| Periodic `LCF2` $[a, -a]^{N/2}$ | $50..200$ | 2,204 | 1,691 | 0 | 0 |
| Periodic `LCF4` $[a, b, -a, -b]^{N/4}$ | $52..160$ | 2,079 | 1,701 | 0 | 0 |
| Abelian $\mathbb{Z}_m$-lifts of $K_4$ | $52..140$ | 6,426 | 3,985 | 0 | 0 |
| Abelian $\mathbb{Z}_m$-lifts of $K_{3,3}$ | $54..150$ | 4,925 | 208 | 0 | 0 |
| Abelian $\mathbb{Z}_m$-lifts of Petersen | $50..160$ | 4,759 | 920 | 0 | 0 |
| Random permutation lifts of $K_4, K_{3,3}, \text{Petersen}$ | $48..160$ | 22,471 | 0 | 0 | 0 |
| **Total** | | **48,093** | **8,505** | **0** | **0** |

5. **Finite theorems extracted from Experiment 2 (Direction 4 — Voltage Lifts):**
   - Every $\mathrm{GP}(m, s)$ ($m \ge 8, s \ge 2$) contains $C_4$ or $C_8$ via the explicit 8-cycle `(0, 1, m+1, m+1+s, 1+s, s, m+s, m)`.
   - All `16,110` abelian $\mathbb{Z}_m$-lifts of $K_4, K_{3,3}, \text{Petersen}$ (`5,113` of which avoid $C_4$ and $C_8$) contain $C_{16}$ (`0` avoid $\{C_4, C_8, C_{16}\}$), pointing directly to a **Direction 4** abelian-voltage commutator lifting theorem forcing $C_{16}$ whenever the base graph contains two overlapping short cycles.

## Files Added in Phase 8
- [lean/agent/OddCyclePlusOneH1a.lean](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/lean/agent/OddCyclePlusOneH1a.lean)
- [scripts/agent/phase8_verify_h1a.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase8_verify_h1a.sh)
- [scripts/agent/phase8_exp1_h1a.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase8_exp1_h1a.py)
- [scripts/agent/phase8_exp2_constructions.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase8_exp2_constructions.c)
- [scripts/agent/phase8_exp2b_nonabelian.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase8_exp2b_nonabelian.c)
- [scripts/agent/phase8_run_exps.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase8_run_exps.sh)
- [logs/agent/phase8.log](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/logs/agent/phase8.log)
- [notes/agent/PHASE8_REPORT.md](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/notes/agent/PHASE8_REPORT.md)
