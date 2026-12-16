# Girth-Dependent Lower Bounds on Degree-3 Vertices in 3-Core-Critical Graphs

Companion Lean 4 proofs, finite witnesses, and verification scripts for *"Girth-Dependent Lower Bounds on Degree-3 Vertices in 3-Core-Critical Graphs"* by Aryan Doshi.

## What Was Found

A finite simple graph $G$ with minimum degree at least 3 is **3-core-critical** if deleting any vertex or edge leaves no nonempty subgraph of minimum degree at least 3. Write $L$ for the degree-3 vertices, $H$ for the vertices of degree at least 4, $h = |H|$, and $\delta' = \sum_{v \in H}(\deg(v) - 4)$.

- **Main bound (Theorem 1):** Every 3-core-critical graph on $n$ vertices with girth at least $g \ge 3$ satisfies
  $$(g + 1)|L| \ge (g - 1)(4h + \delta'), \qquad |L| \ge \frac{4(g - 1)}{5g - 3}\,n, \qquad h \le \frac{g + 1}{5g - 3}\,n.$$
- **Restricted Erdos-Gyarfas corollaries:** Any minimal counterexample to the Erdos-Gyarfas Conjecture in the triangle-free class ($g \ge 5$) would satisfy $|L| \ge \frac{8}{11}n$ ($h \le \frac{3}{11}n$). Any minimal counterexample in the bipartite class ($g \ge 6$) would satisfy $|L| \ge \frac{20}{27}n$ ($h \le \frac{7}{27}n$).
- **Sharpness witnesses:** Four explicit `graph6` witnesses in `ancillary/` hit zero slack in Theorem 1 at $g = 3$ ($n = 78, 240$), $g = 5$ ($n = 264$), and bipartite $g = 6$ ($n = 432$). All four contain longer power-of-2 cycles and are not Erdos-Gyarfas counterexamples.
- **Triangle barrier:** When triangles are allowed ($g = 3$), an Eulerian-triangle construction on 4-regular graphs of large girth achieves $|L| = 2h$ while forbidding any finite list $\{C_4, C_8, \dots, C_{2^K}\}$.

## How It Was Found and Verified

The proof uses componentwise handshaking in the induced subgraph $G[L]$ and a deletion argument on tree components: removing a tree component $C \subseteq G[L]$ forces some hub in $H$ to have two neighbors in $C$, closing a cycle of length at least $g$ whose path inside $C$ supplies at least $g - 3$ internal vertices.

Every core claim is checked independently in three ways:

1. **Lean 4 formalization (`lean4/`):** Formalizes Lemma 1, Theorem 1, Corollaries 1 and 2, non-vacuity at girths 3 and 5 (including the Petersen graph), and sharpness/hypothesis mutations from root Mathlib `SimpleGraph` definitions (`leanprover/lean4:v4.37.0-rc2`, zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only).
   ```bash
   cd lean4
   lake exe cache get
   lake build C3Theorem1
   lake env lean AxiomCheck.lean
   ```
2. **Witness verifiers (`ancillary/`):** Run from inside `ancillary/` (checksum paths in `SHA256SUMS.txt` are relative to that folder). `verify_witnesses.py` uses the Python standard library only (`< 1s`); `verify_witnesses_nx.py` cross-checks the same four graphs with NetworkX (`>= 3.3`).
   ```bash
   cd ancillary
   sha256sum -c SHA256SUMS.txt
   python verify_witnesses.py
   python verify_witnesses_nx.py
   ```
3. **Fuzzing audit (`fuzz/`):** `fuzz/fuzz_audit.py` tests Theorem 1 and the edge bound $m \le 2n - g + 1$ on 4,382 peel-and-retest verified 3-core-critical graphs with 0 violations (`fuzz/fuzz_audit_results.json`).

## What It Means

- **Tighter structural limits for restricted classes:** Inside the triangle-free and bipartite classes, minimal Erdos-Gyarfas counterexamples must be even more predominantly cubic than the universal $2/3$ bound ($8/11 \approx 72.7\%$ and $20/27 \approx 74.1\%$), tightening degree-count constraints in bipartite SAT searches without using edge contractions.
- **Pinpointing the general-case obstacle:** At $g = 3$, forbidding finite sets of power-of-2 cycles alongside 3-core criticality cannot push past $|L| = 2h$ when triangles are present. Any improvement past $2/3$ in general graphs must exploit structure beyond 3-core criticality and local cycle exclusions.

## Use of AI Tools

Large language model assistants were used during this project for exploratory proof search, drafting, literature retrieval, Python scripting, and Lean 4 tactic assistance. Correctness is checked by the Lean 4 kernel (`AxiomCheck.lean`), two independent Python witness verifiers, and author review of the proofs and Lean statements.

## License

MIT License. See [LICENSE](LICENSE).
