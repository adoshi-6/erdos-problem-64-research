# Day 3 Report: Topological Zero-Homology Mechanism for Abelian Voltage Covers

Date: 2026-12-22
Branch: `agent-loop`

## 1. The Topological Discovery

In an abelian voltage cover `B x_alpha G` of a finite base graph `B` over ANY abelian group `(G, +, 0, -)` (finite or infinite, arbitrary rank and torsion), any non-backtracking closed walk `W` in `B` that is **null-homologous in `H_1(B; Z)`** (zero net voltage in every abelian group `G`) automatically closes to a cycle of length `|W|` in `B x_alpha G`, provided its prefix vertices do not collide. Whenever a prefix collision occurs, the sub-walk between colliding prefixes has net voltage `0` in `G`, giving an explicit linear relation among the cycle voltages of `B`.

If every collision relation forces a shorter simple power-of-2 cycle in `B x_alpha G`, then a finite family of explicit walks yields an **unconditional, non-asymptotic theorem for ALL abelian groups `G` and ALL voltage assignments `alpha`**.

## 2. Three New Kernel-Verified Universal Abelian Voltage-Cover Theorems

All three theorems are self-contained (zero Mathlib imports), have 0 `sorry`, 0 warnings, depend only on `[propext, Classical.choice, Quot.sound]`, and passed independent replay via `lean4checker --fresh`:

### Theorem A: Universal Abelian Voltage Cover of `K_4`
- **File:** `sprint_6day/lean/AbelianVoltageK4.lean`
- **Theorem:** `SprintAbelianVoltageK4.abelian_voltage_K4_has_C4_or_C8_or_C16`
- **Statement:** For any abelian group `G` and any `(x, y, z) in G^3`, `K4Lift G x y z` contains a simple `C_4`, `C_8`, or `C_16`.
- **Proof:** 15 explicit walks (3 four-cycles, 6 eight-cycles, and 6 symmetric permutations of the zero-homology Diamond Walk `[0,1,2,0,1,2,0,3,2,1,0,2,1,0,2,3]` of length 16).
- **Corollary:** Every abelian voltage cover of any base graph containing `K_4` as a subgraph contains `C_4`, `C_8`, or `C_16`.
- **Verification:** `AVK4_LEAN_EXIT=0`, `AVK4_CHECKER_EXIT=0`.

### Theorem B: Universal Abelian Voltage Cover of `K_{2,3}` (Covering `K_{3,3}` and `Q_3`)
- **File:** `sprint_6day/lean/AbelianVoltageK23.lean`
- **Theorem:** `SprintAbelianVoltageK23.abelian_voltage_K23_has_C4_or_C8_or_C16_or_C32`
- **Statement:** For any abelian group `G` and any `(x, y) in G^2`, `K23Lift G x y` contains a simple `C_4`, `C_8`, `C_16`, or `C_32`.
- **Proof:** Exhaustive DFS on the universal abelian cover `K_{3,3} x Z^4` first showed that no zero-homology simple `C_8` or `C_16` exists in `K_{3,3} x Z^4`, and meet-in-the-middle found a zero-homology simple `C_32` living entirely inside `K_{2,3} = Theta(2,2,2)`. Its 13 collision forms are covered with zero circularity by 3 `C_4` walks, 6 `C_8` walks, and 4 `C_16` walks (14 walks total). Sharpness at `C_32` is witnessed at `Z_19` (36 voltage pairs avoid `{C_4, C_8, C_16}` and hit `C_32`).
- **Corollary:** Every abelian voltage cover of any base graph containing `K_{2,3}` as a subgraph (including `K_{3,3}`, `Q_3`, and every `K_{r,s}` with `r >= 2, s >= 3`) contains `C_4`, `C_8`, `C_16`, or `C_32`.
- **Verification:** `AVK23_LEAN_EXIT=0`, `AVK23_CHECKER_EXIT=0`.

### Theorem C: Universal Abelian Voltage Cover of Arbitrary Barbells `B(a, b, d)`
- **File:** `sprint_6day/lean/AbelianVoltageDyadicBarbell.lean`
- **Theorem:** `SprintAbelianVoltageDyadicBarbell.abelian_voltage_barbell_has_cycle` and `abelian_voltage_dyadic_barbell_has_pow2_cycle`
- **Statement:** For any abelian group `G`, any integers `a >= 3`, `b >= 3`, `d >= 1`, and any `(x, y) in G^2`, the abelian voltage cover of the barbell `B(a, b, d)` (two disjoint cycles `C_a, C_b` joined by a path `P_d`) contains a simple cycle of length in `{a, b, a + b + 2d, 2(a + b + 2d)}`.
- **Dyadic Corollary:** Whenever `a = 2^r` (`r >= 2`), `b = 2^s` (`s >= 2`), and `a + b + 2d = 2^t`, every abelian voltage cover of any base graph containing `B(a, b, d)` contains a simple cycle of length in `{2^r, 2^s, 2^t, 2^(t+1)}`.
- **Proof:** 4 cases: `x = 0` (`C_a`), `y = 0` (`C_b`), `x = +-y != 0` (`C_1 P C_2^{-+1} P^{-1}` of length `a + b + 2d`), and `x, y, x - y, x + y != 0` (the commutator walk `C_1 P C_2 P^{-1} C_1^{-1} P C_2^{-1} P^{-1}` of length `2(a + b + 2d)`).
- **Verification:** `BARBELL_LEAN_EXIT=0`, `lean4checker --fresh` replay confirmed.

## 3. Why This Does Not Solve the Full Conjecture

All three theorems rely on the base graph `B` carrying an abelian deck-transformation symmetry (abelian voltage cover). An arbitrary minimal counterexample to Erdos Problem #64 has no known covering projection onto a smaller base graph with a nontrivial abelian deck group. Extending this mechanism to general asymmetric cubic graphs remains open.
