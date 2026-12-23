# Phase 9 Report: H1a Fidelity Audit, Exact Lemma 2.1 Reformulation, and H1b Local-Patch SAT

Date: 2026-12-22 / 2026-12-23 UTC  
Branch: `agent-loop` (strictly additive; no existing verified files edited)

---

## Task A: H1a Fidelity, Non-Vacuity, Kernel Replay, and Literature Audit

### 1. Exact Lean 4 Statement ([OddCyclePlusOneH1a.lean](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/lean/agent/OddCyclePlusOneH1a.lean))
```lean
def IsCubic {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ a b c : V,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ w : V, G.Adj v w ↔ w = a ∨ w = b ∨ w = c

def EdgeOnC5 {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ c d e : V,
    [u, v, c, d, e].Nodup ∧
    G.Adj u v ∧ G.Adj v c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e u

theorem cubic_every_edge_on_C5_has_C4_or_C8 {V : Type} (G : SimpleGraph V)
    (hcub : IsCubic G)
    (hedgeC5 : ∀ u v, G.Adj u v → EdgeOnC5 G u v)
    (hnonempty : ∃ u v, G.Adj u v) :
    HasC4 G ∨ HasC8 G
```
- `IsCubic G` asserts that every vertex has exactly 3 distinct neighbors.
- `EdgeOnC5 G u v` asserts a 5-vertex nodup cyclic adjacency sequence `[u, v, c, d, e]`, which is equivalent to a simple cycle (`Walk.IsCycle`) of length 5 containing edge `(u, v)`.
- `HasC4 G` and `HasC8 G` assert 4-vertex and 8-vertex nodup cyclic adjacency sequences (simple 4-cycles and 8-cycles).

### 2. Non-Vacuity Proof in Lean 4 ([OddCyclePlusOneH1aAudit.lean](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/lean/agent/OddCyclePlusOneH1aAudit.lean))
We proved in Lean 4 (importing `OddCyclePlusOneH1a` directly, 0 `sorry`, pure standard axioms `[propext, Classical.choice, Quot.sound]`) that:
- **Petersen (`Fin 10`):** `petersen_is_cubic`, `petersen_every_edge_on_C5`, `petersen_h1a_applied`, and explicit witness `petersen_has_C8` (`[0, 1, 2, 7, 9, 6, 8, 5]`).
- **Dodecahedron (`Fin 20`):** `dodecahedron_is_cubic`, `dodecahedron_every_edge_on_C5`, `dodecahedron_h1a_applied`, and explicit witness `dodecahedron_has_C8` (`[0, 1, 2, 3, 4, 13, 14, 5]`).

### 3. Independent Kernel Replay (`lean4checker --fresh`)
- `lean4checker --fresh OddCyclePlusOneH1a`: **`CHECKER_EXIT=0`**
- `lean4checker --fresh OddCyclePlusOneH1aAudit`: **`AUDIT_CHECKER_EXIT=0`**

### 4. Literature Search (Fetched LaTeX Sources)
We fetched and grepped the LaTeX sources of all three papers:
- **Ducoffe-Dumitru (`arXiv:2609.28594`, `main_3.tex`, 54 KB):** Contains Lemma 2.1 (`\label{lm:cycle-edge}`, lines 205–217) proving every edge of a minimal counterexample lies on a $(2^k+1)$-cycle for some $k \ge 1$. Contains **no** pentagon / $C_5$-edge-cover theorem.
- **Carr (`arXiv:2605.22844`, `main__10_.tex`, 11 KB):** **0** hits for pentagons, 5-cycles, or $(2^k+1)$-cycles.
- **Burkhart (`arXiv:2611.05060`, `main.tex`, 29 KB):** Only mentions $C_5$ as the cyclic group of order 5 in the Frobenius $m = 5$ case (line 214). **0** hits for H1a or $(2^k+1)$-cycles.

---

## Task B: Exact Statement of Lemma 2.1 and H1 $\iff$ Erdős-Gyárfás Reformulation

### Exact Verbatim Quote from `arXiv:2609.28594` (`main_3.tex`, Section 2 "Connectivity", lines 205–217)
> **Lemma 2.1 (`\label{lm:cycle-edge}`).** *In a minimal counter-example $G = (V, E)$, every edge is contained in a cycle of length $2^k + 1$, for some integer $k \ge 1$.*
>
> *Proof.* Let $e \in E$ be arbitrary. If $e$ belongs to some triangle, then the result follows for $k = 1$. Otherwise, let $G' = G / e$ be the graph that results from the contraction of the edge $e$ (removing loops and multiple edges). Since $e$ does not belong to a triangle, its two end-vertices do not have common neighbors in $G$. Therefore, the minimum degree of $G'$ is at least three. By minimality of $G$, $G'$ contains a cycle of length $2^k$, for some integer $k \ge 2$. As this cycle does not exist in $G$, it must contain the vertex $v_e$ resulting from the contraction of the edge $e$. Therefore, there is a cycle of length $2^k + 1$ in $G$ that contains the edge $e$. $\square$

### Two Critical Corrections from Reading the Exact Text
1. **`k >= 1` (triangles $C_3$ are allowed!):** The earlier draft wrote $k \ge 2$, which omits triangles. Lemma 2.1 explicitly includes $k = 1$ ($2^1 + 1 = 3$, triangles) so that edge contraction only needs to be applied to edges outside triangles.
2. **General $\delta \ge 3$ minimality (not cubic):** On line 251, Ducoffe-Dumitru explicitly note: *"Note that bipartite graphs and cubic graphs are not stable under edge contractions. Therefore, our results above cannot be applied to minimal bipartite counter-examples, nor to minimal cubic counter-examples."* Thus H1 must be stated for general $\delta(G) \ge 3$ graphs, not restricted to cubic graphs.

### Precise Statement of H1
> **Hypothesis H1:** Let $G$ be a finite simple graph with $\delta(G) \ge 3$ such that every edge $e \in E(G)$ lies on a simple cycle of length $2^k + 1$ for some integer $k \ge 1$ (where $k$ may depend on $e$, and $k = 1$ allows triangles $C_3$). Then $G$ contains a simple cycle of length $2^j$ for some integer $j \ge 2$.

### 5-Line Proof that $\text{H1} \iff \text{Erdős-Gyárfás}$
1. ($\text{EG} \implies \text{H1}$): If Erdős-Gyárfás holds, every finite simple graph with $\delta(G) \ge 3$ contains a simple cycle of length $2^j$ ($j \ge 2$), so H1 holds immediately. `[trivial]`
2. ($\text{H1} \implies \text{EG}$): Suppose Erdős-Gyárfás fails, and let $G$ be a counterexample minimizing $|V(G)|$ (and $|E(G)|$). `[trivial]`
3. Then $G$ is a finite simple graph with $\delta(G) \ge 3$ and no simple cycle of length $2^j$ ($j \ge 2$). `[trivial]`
4. Every edge of $G$ lies on a simple cycle of length $2^k + 1$ for some integer $k \ge 1$. `[from lemma: Ducoffe-Dumitru arXiv:2609.28594, Lemma 2.1]`
5. Applying H1 to $G$ yields a simple cycle of length $2^j$ ($j \ge 2$), contradicting step 3. `[trivial]`

---

## Task C: Local-Patch SAT for H1b (with H1a Control)

Using [phase9_taskC_patch_sat.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase9_taskC_patch_sat.py) (explicit witness-path variables per interior edge + eager $C_4$ + lazy $C_8/C_{16}$ CEGAR in CaDiCaL):

| Test | Patch Spec | $N$ | Vars | Init Clauses | Verdict | CEGAR Iters | Time |
|---|---|---:|---:|---:|---|---:|---:|
| **Control (`H1a_CTRL`)** | Root $C_5$ + 5 spokes, all 10 edges on $C_5$, no $C_4, C_8$ | 12 | 1,596 | 6,419 | **UNSAT** | 17 | 0.15s |
| **Control (`H1a_CTRL`)** | Root $C_5$ + 5 spokes, all 10 edges on $C_5$, no $C_4, C_8$ | 14 | 2,125 | 9,827 | **UNSAT** | 34 | 0.37s |
| **Control (`H1a_CTRL`)** | Root $C_5$ + 5 spokes, all 10 edges on $C_5$, no $C_4, C_8$ | 16 | 2,722 | 14,470 | **UNSAT** | 45 | 0.68s |
| **H1b (`r = 1`)** | Root $e_0 = (0, 1)$ + 4 incident edges on $C_5 \lor C_9$, no $C_4, C_8, C_{16}$ | 20 | 3,616 | 30,921 | **SAT** | 23 | 0.73s |
| **H1b (`r = 1`)** | Root $e_0 = (0, 1)$ + 4 incident edges on $C_5 \lor C_9$, no $C_4, C_8, C_{16}$ | 30 | 7,181 | 37,026 | **SAT** | 33 | 1.20s |
| **H1b (`r = 1`)** | Root $e_0 = (0, 1)$ + 4 incident edges on $C_5 \lor C_9$, no $C_4, C_8, C_{16}$ | 40 | 11,846 | 65,866 | **SAT** | 43 | 2.78s |
| **H1b (`r = 2`)** | Root $e_0$ + depth-1 & depth-2 tree (13 edges) on $C_5 \lor C_9$, no $C_4, C_8, C_{16}$ | 30 | 14,525 | 88,170 | **TIMEOUT** | 1,281 | 179.1s |
| **H1b (`r = 2`)** | Root $e_0$ + depth-1 & depth-2 tree (13 edges) on $C_5 \lor C_9$, no $C_4, C_8, C_{16}$ | 40 | 23,350 | 156,610 | **TIMEOUT** | 865 | 179.1s |

### Interpretation of Task C
- **Control passed:** The exact same encoding reproduces Theorem H1a (`UNSAT` in `< 1s` at $N = 12, 14, 16$).
- **H1b at `r = 1` is SAT:** Explicit 13-edge $\{C_4, C_8, C_{16}\}$-free patch at $N = 20$:
  `[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,9),(4,7),(4,10),(5,6),(7,8),(8,9)]`
  (edges `(0, 1), (0, 2), (1, 4), (1, 5)` lie on $C_5$'s sharing $P_3$ to form a $C_6$, while `(0, 3)` lies on the $C_9$ `0-3-9-8-7-2-6-5-1-0`). Thus radius `r = 1` is too small to force a contradiction for H1b.
- **H1b at `r = 2` is inconclusive (timeout):** Lazy CEGAR over $C_8/C_{16}$ stalls after ~1,000 iterations at `r = 2`, so resolving `r = 2` requires SMS or symmetry-broken eager encoding rather than lazy CEGAR.

## Files Added in Phase 9
- [lean/agent/OddCyclePlusOneH1aAudit.lean](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/lean/agent/OddCyclePlusOneH1aAudit.lean)
- [scripts/agent/phase9_fetch_lit.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase9_fetch_lit.sh)
- [scripts/agent/phase9_verify_audit.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase9_verify_audit.sh)
- [scripts/agent/phase9_taskC_patch_sat.py](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase9_taskC_patch_sat.py)
- [logs/agent/phase9.log](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/logs/agent/phase9.log)
- [notes/agent/PHASE9_REPORT.md](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/notes/agent/PHASE9_REPORT.md)
