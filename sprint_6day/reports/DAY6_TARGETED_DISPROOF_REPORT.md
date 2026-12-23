# Day 6 Report: Targeted Construction-Directed Disproof Attack

Date: 2026-12-22
Branch: `agent-loop`

## 1. Objective

Conduct an adversarial, construction-directed search for a genuine counterexample to Erdos Problem #64 (a finite simple graph with `delta(G) >= 3` and no simple cycle of length `2^k`, `k >= 2`), targeting regimes that bypass prior cubic exhaustive bounds (`n <= 48`, Ducoffe and Dumitru `arXiv:2609.28594`) and prior Cayley/symmetric searches.

## 2. Three Targeted Disproof Campaigns Executed

### Campaign 1: Non-Cayley, Non-Vertex-Transitive Cubic Schreier Coset Graphs
- **Scripts:** `sprint_6day/counterexamples/schreier_hunter.g`, `schreier_checker.c`, `schreier_hunter_v3.g`, `check_schreier_v3.py`.
- **Method:** Enumerated non-normal odd-order subgroups `H <= G` (ensuring every involution acts fixed-point-freely on `G/H`) across 9 non-solvable simple groups (`A_6, L_2(8), L_2(11), L_2(13), L_2(17), A_7, L_2(19), L_2(23), M_11`) with even indices `n in [56, 264]`, sampling triples of involutions yielding simple connected cubic Schreier coset graphs.
- **Results:**
  - Run 1 (`A_6, L_2(8..17), A_7`, 13 subgroups, `n in [56, 220]`): **9,491** graphs tested, **977** avoided `{C_4, C_8}`, **0** avoided `{C_4, C_8, C_16}`.
  - Run 2 (`L_2(19), L_2(23), M_11`, 4 subgroups, `n in [60, 264]`): **1,469** graphs tested, **245** avoided `{C_4, C_8}`, **0** avoided `{C_4, C_8, C_16}` (0 budget-exceeded).
  - **Total:** **10,960** non-Cayley cubic Schreier graphs tested; **1,222** avoided `{C_4, C_8}`; **0** avoided `{C_4, C_8, C_16}`; **0** counterexample candidates.

### Campaign 2: Gadget-Assembled Irregular `delta >= 3` Graphs on `n in [44, 62]` (and `n = 78`)
- **Script:** `sprint_6day/counterexamples/basin_disproof_hunter.c`.
- **Rationale:** Any graph on `n <= 63` vertices cannot contain `C_64`, so avoiding `{C_4, C_8, C_16, C_32}` is a complete counterexample. General `delta >= 3` graphs are only exhaustively verified to `n = 40`, leaving `n in [41, 63]` open.
- **Method:** Built irregular `delta >= 3` seeds from 3 or 4 copies of Garcia's `{C_4, C_8, C_16}`-free 15-vertex gadget `H_15` plus 0-5 hub vertices (`n = 46, 48, 50, 60, 62`), and 6-11 copies of `H_7` plus hubs (`n = 44, 52, 58, 78`), then ran simulated annealing with 2-edge switches and irregular edge additions/deletions preserving `delta >= 3`.
- **Results:** 27 trials x 8,000 steps (216,000 SA proposals). All `H_15`-seeded configurations reached `c4 = 0, c8 = 0`, yet none reached `c16 = 0` (`best c16 = 200` capped). Zero counterexamples found.

### Campaign 3: Strict `{C_4, C_8, C_16}`-Free Basin-Preserving Surgery on `G_78`
- **Scripts:** `sprint_6day/experiments/day3_g78_strict_basin_and_h1b.py`, `sprint_6day/counterexamples/g78_strict_basin_surgery.c`.
- **Method:** Reconstructed Exoo/Garcia's `G_78` (`n = 78`, cubic, exact `C_4 = C_8 = C_16 = 0`), verified its cycle-free status independently, and ran 200,000 2-edge switch proposals that strictly rejected every move creating any `C_4`, `C_8`, or `C_16`, optimizing to minimize sampled `#C_32` across 16 start vertices.
- **Results:**
  - **1,598** strictly `{C_4, C_8, C_16}`-free 2-edge switch neighbors discovered inside the `G_78` manifold (`0.80%` acceptance rate).
  - Sampled `#C_32` dropped from **200** (initial `G_78`) to **150** (step 2,240) and hit a persistent floor at **150** through step 200,000.
  - **0** counterexamples found.

## 3. Honest Disproof Verdict

Zero counterexamples were found across all three campaigns (`10,960` non-Cayley cubic Schreier graphs, `216,000` gadget-assembled irregular SA proposals, and `200,000` strict `{C_4, C_8, C_16}`-free basin-surgery proposals on `G_78`). Absence of a counterexample in finite searches does not prove the conjecture; it narrows the plausible counterexample space further away from Schreier coset graphs and local 2-switch perturbations of `G_78`.
