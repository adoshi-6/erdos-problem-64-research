# Phase 7 Report: Brutal 10-Route Audit on Erdős Problem #64

Date: 2026-12-22 / 2026-12-23 UTC  
Branch: `agent-loop` (strictly additive; no existing verified files edited)  
Objective: Evaluate all 10 proposed routes one by one using the 3-loop Obstacle-Breaker and 3-loop Implicit-Differentiation Backtracking protocols, killing every route that breaks under hostile counterexample checks or known barriers, and testing direct disproof (counterexample search) on `eq-server-ts`.

## Master Verdict Table (All 10 Routes)

| # | Route | Verdict | Exact Kill Witness / Blocking Barrier |
|---:|---|---|---|
| **9** | Forbidden-cycle extremal bound $\mathrm{ex}_{\mathrm{pow2}}(n) < 3n/2$ | **KILLED** | $B_{18}$ ($n = 18, m = 27 = 3n/2$, 2-connected, planar, 0 power-of-2 cycles); block-cactus of $k \ge 2$ copies has $m = \frac{27}{17}(n - 1) > \frac{3}{2} n$ edges with 0 power-of-2 cycles. 3-connected restriction is circular. |
| **3** | Binary cycle space $C(G)$ / coding theory | **KILLED** | $C(B_{18})$ has exact cubic parameters ($m = 27, \dim = 10$), `21` weight-8 codewords and `138` weight-16 codewords, all `100%` disconnected/Eulerian (`0` simple cycles of weight $4, 8, 16$). Linear-code weight enumerators cannot isolate circuits (minimal-support codewords). |
| **5** | Ihara zeta function & non-backtracking matrix $B$ | **KILLED** | On $B_{18}$ (0 simple $C_4, C_8, C_{16}$), $\operatorname{tr}(B^8) = 432$ and $\operatorname{tr}(B^{16}) = 384{,}816$ (`384,384` primitive walks). On Petersen (0 simple $C_{16}$), $\operatorname{tr}(B^{16}) = 69{,}840$ (`69,600` primitive walks). Perron eigenvalue $\lambda_1 = 2$ swamps simple cycles for all $k \ge 2g$. |
| **6** | 2-factors & perfect matchings | **KILLED** | Petersen ($n = 10$, 3-connected cubic): `6/6` perfect matchings give complementary 2-factor $C_5 \sqcup C_5$ (`0` power-of-2 components). $\mathrm{GP}(9, 2)$ ($n = 18$, 3-connected cubic): `22/22` perfect matchings give `{(5, 13): 9, (7, 11): 9, (18,): 3, (9, 9): 1}` (`0` power-of-2 components). |
| **4** | Spanning trees & fundamental cycles | **KILLED** | Petersen's BFS tree has fundamental cycle lengths `[5, 5, 5, 5, 5, 5]` (0 powers of 2). Every spanning tree of $B_{18}$ has 10 fundamental cycles generating 0 simple power-of-2 cycles. Controlling when XORs are simple reduces to Route 3. |
| **7** | Weighted cubic reductions | **KILLED** | Strictly harder than unweighted cubic Erdős-Gyárfás ($w \equiv 1$ is a special case); false for general positive integer weights ($K_4$ with all edge weights 3 has only cycle weights 9 and 12). |
| **8** | Probability & entropy ($\mathbb{E}[X] > 0$) | **KILLED** | For a fixed graph $G$, $\mathbb{E}[X(H)] = \sum_{C \in \mathcal{C}_{2^k}(G)} \Pr[C \subseteq H]$ is circular (vanishes identically if $\mathcal{C}_{2^k}(G) = \emptyset$). Non-subset random objects reduce to Routes 4, 5, 6, or Liu-Montgomery absorption (which requires large average degree). |
| **1** | Minimal counterexample theory | **EXHAUSTED / BLOCKED** | 2-connectivity, $> 2/3$ degree-3 fraction, every edge on $C_{2^k+1}$, and no $2^j$-subdivisions are already proved (Ducoffe-Dumitru `arXiv:2609.28594` + our Lean files). Proving 3-connectivity or cubicity is blocked by the Relativization Barrier and +1/+2 Shift Wall (Gaps 1 and 2). |
| **2** | Binary arithmetic / overlapping cycles | **BLOCKED** | Single-path overlap $|C_1| + |C_2| - 2|P| = 2^k$ is our Bridge B4' / theta-graph problem. $B_{18}$ avoids all power-of-2 theta cycles; forcing equal exponents and single-path intersection in $\delta \ge 3$ graphs has no known mechanism and is blocked by the Relativization Barrier without using base cases. |
| **10** | Counterexample / obstruction discovery | **ALIVE (ONLY ROUTE FOR DISPROOF)** | 4-core C 2-opt simulated annealing ran `27.5M` steps (`3,436` restarts) at $N \in \{50, 54, 58, 62\}$ (reached `c4 = 0, c8 = 1`, `0` counterexamples found). Finding a counterexample at $n \ge 50$ requires structured girth-$\ge 7$ / voltage-lift / algebraic-graph-guided search, as naive random cubic 2-opt stalls at $C_8$. |

---

## Detailed 3-Loop Audit Notes

### Route 9 (Extremal Edge Density)
- **Kill witness:** $B_{18}$ ([sat_exact_g_table_results.json](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/notes/note2-2degenerate-density/scripts/sat_exact_g_table_results.json)) is a planar, 2-connected, 2-degenerate graph on 18 vertices and 27 edges (`m = 3n/2`) with exact cycle spectrum `{3: 4, 5: 9, 6: 15, 7: 6, 9: 12, 10: 24, 11: 12, 12: 8, 13: 24, 14: 24, 15: 8}` (0 power-of-2 cycles). Gluing $k \ge 2$ copies at a cut vertex gives $n = 17k + 1$ vertices and $m = 27k = \frac{27}{17}(n - 1) > \frac{3}{2} n$ edges with 0 power-of-2 cycles.
- **Obstacle-Breaker / Backtracking:** Adding 2-connectivity already fails at $B_{18}$ (`m = 27 = 3n/2`). Adding 3-connectivity implies $\delta \ge 3$ automatically, making the bound circular (equivalent to the 3-connected conjecture).

### Route 3 (Binary Cycle-Space Coding Theory)
- **Kill witness ([phase7_routes35_audit.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_routes35_audit.py)):** $C(B_{18})$ has code length $m = 27$ and dimension $\dim C(B_{18}) = 10 = n/2 + 1$ (identical to an 18-vertex connected cubic graph). Out of $2^{10} = 1,024$ codewords, there are `21` codewords of weight 8 and `138` codewords of weight 16, and **0** of them are simple cycles (all 159 are disconnected or non-simple Eulerian subgraphs).
- **Obstacle-Breaker / Backtracking:** Linear-code invariants (dimension, weight enumerator, MacWilliams dual) cannot distinguish minimal-support codewords (circuits) from disjoint unions of shorter circuits ($C_3 \sqcup C_5$, $C_5 \sqcup C_{11}$). Restricting to circuits of graphic matroids with dual minimum weight $\ge 3$ is a verbatim restatement of the conjecture.

### Route 5 (Ihara Zeta Function & Non-Backtracking Matrix $B$)
- **Kill witness ([phase7_routes35_audit.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_routes35_audit.py)):**
  - On $B_{18}$ (0 simple $C_4, C_8, C_{16}$): $\operatorname{tr}(B^4) = 0$, $\operatorname{tr}(B^8) = 432$ (`432` primitive oriented walks), $\operatorname{tr}(B^{16}) = 384{,}816$ (`384,384` primitive oriented walks).
  - On Petersen (0 simple $C_{16}$, since $n = 10 < 16$): $\operatorname{tr}(B^{16}) = 69{,}840$ (`69,600` primitive oriented walks).
- **Obstacle-Breaker / Backtracking:** In any cubic graph, $B$ has Perron eigenvalue $\lambda_1 = 2$, so $\operatorname{tr}(B^k) \sim 2^k > 0$ for every $k \ge 2g$ due to non-simple primitive walks (figure-eights, dumbbells), regardless of whether any simple $k$-cycle exists. Extracting simple cycles from $\operatorname{tr}(B^k)$ requires full inclusion-exclusion over all self-intersecting walk topologies.

### Route 6 (2-Factors & Perfect Matchings)
- **Kill witnesses ([phase7_routes246_audit.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_routes246_audit.py)):**
  - Petersen $\mathrm{GP}(5, 2)$ ($n = 10$, 3-connected cubic): `6/6` perfect matchings yield complementary 2-factor `(5, 5)` (`0` power-of-2 components).
  - $\mathrm{GP}(9, 2)$ ($n = 18$, 3-connected cubic): `22/22` perfect matchings yield complementary 2-factors `{(5, 13): 9, (7, 11): 9, (18,): 3, (9, 9): 1}` (`0` power-of-2 components).

### Routes 4, 7, 8, 1, 2
- **Route 4 (Spanning trees):** Petersen's BFS tree has fundamental cycle lengths `[5, 5, 5, 5, 5, 5]`; $B_{18}$ has 10 fundamental cycles generating 0 simple power-of-2 cycles.
- **Route 7 (Weighted cubic reductions):** Strictly harder than unweighted cubic ($w \equiv 1$); false for arbitrary positive integer weights ($K_4$ with all weights 3 has only cycle weights 9 and 12).
- **Route 8 (Probability/entropy):** Linearity of expectation over subgraphs of a fixed $G$ is circular; random-walk / random-2-factor / absorption versions reduce to Routes 5, 6, and Liu-Montgomery (large average degree).
- **Route 1 (Minimal counterexample):** Already pushed to the Relativization Barrier and +1/+2 Shift Wall (2-connectivity, $> 2/3$ degree-3 fraction, every edge on $C_{2^k+1}$, no $2^j$-subdivisions).
- **Route 2 (Binary arithmetic / overlapping cycles):** Reduces to Bridge B4' / theta-subgraph spectrum control; $B_{18}$ avoids all power-of-2 theta cycles.

### Route 10 (Direct Counterexample Hunt)
- Ran [phase7_route10_hunter.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_route10_hunter.c) across 4 cores on `eq-server-ts` at $N \in \{50, 54, 58, 62\}$ (`120s` each, `27.47M` total 2-opt moves across `3,436` restarts).
- Best state reached from random cubic starts was `c4 = 0, c8 = 1` (`0` $\{C_4, C_8, C_{16}\}$-free graphs reached, `0` counterexamples found). Naive random 2-opt cannot easily cross the $\{C_4, C_8\}$-free barrier at $n \ge 50$; any serious disproof attempt needs to start inside the $\{C_4, C_8, C_{16}\}$-free basin (e.g., mutating/lifting girth-$\ge 7$ cubic graphs, $G_{78}$, or non-Cayley vertex-transitive / generalized-voltage families of order $n \in [50, 126]$).

## Files Added in Phase 7
- [scripts/agent/phase7_route9_ex_pow2.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_route9_ex_pow2.py)
- [scripts/agent/phase7_routes35_audit.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_routes35_audit.py)
- [scripts/agent/phase7_routes246_audit.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_routes246_audit.py)
- [scripts/agent/phase7_route10_hunter.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_route10_hunter.c)
- [scripts/agent/phase7_run_routes4610.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase7_run_routes4610.sh)
- [logs/agent/phase7.log](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/logs/agent/phase7.log)
- [notes/agent/PHASE7_TEN_ROUTES_VERDICT.md](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/notes/agent/PHASE7_TEN_ROUTES_VERDICT.md)
