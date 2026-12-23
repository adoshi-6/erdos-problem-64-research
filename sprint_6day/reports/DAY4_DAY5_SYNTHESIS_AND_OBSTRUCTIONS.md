# Days 4-5 Report: Structural Synthesis and Honest Obstruction Analysis

Date: 2026-12-22
Branch: `agent-loop`

## 1. What Survived and What Failed

Across Days 1-5 of this sprint (building on Phases 0-9), we now have a precise map separating proved mechanisms from the irreducible core of Erdos Problem #64:

### Proved and Kernel-Verified Mechanisms (All `lean4checker --fresh` Exit 0)
1. **Local odd-cycle-plus-one forcing for small `k`:**
   - Phase 8 `OddCyclePlusOneH1a.lean`: cubic + every edge on `C_5` implies `C_4` or `C_8`.
   - Sprint Day 2 `OddCyclePlusOneH1aPlus.lean`: cubic + every edge on `C_3` or `C_5` implies `C_4` or `C_8`.
2. **Global topological zero-homology forcing for abelian covers:**
   - Sprint Day 1 `AbelianVoltageK4.lean`: every abelian cover of `K_4` (or any supergraph) has `C_4`, `C_8`, or `C_16`.
   - Sprint Day 2 `AbelianVoltageK23.lean`: every abelian cover of `K_{2,3}` (including `K_{3,3}`, `Q_3`, `K_{r,s}`) has `C_4`, `C_8`, `C_16`, or `C_32`.
   - Sprint Day 3 `AbelianVoltageDyadicBarbell.lean`: every abelian cover of any graph containing a dyadic barbell `B(2^r, 2^s, d)` with `2^r + 2^s + 2d = 2^t` has a simple cycle in `{2^r, 2^s, 2^t, 2^(t+1)}`.
3. **Algebraic word laws on non-abelian Cayley graphs (Phases 4-5):**
   - `HeisenbergNonMetabelian.lean` and `HeisenbergTau2.lean` (`lean4checker --fresh` exit 0).

### Exact Remaining Obstruction to the Full Conjecture
Every known proof mechanism for power-of-2 cycles in `delta >= 3` graphs requires one of four structural inputs:
1. **High density / expansion** (Liu and Montgomery: large average degree forces a full interval of even cycle lengths).
2. **Planar discharging** (Heckman and Krakovski: Euler's formula forces local face configurations in 3-connected cubic planar graphs).
3. **Group or covering symmetry** (Burkhart's odd-order Cayley theorem, our Heisenberg `C_16` theorems, and our three universal Abelian Voltage-Cover theorems).
4. **Uniformly short odd-cycle-plus-one forcing** (our H1a and H1a+ theorems for `k in {1, 2}`).

The general sparse, asymmetric, non-planar, cubic regime with mixed/large `k` (where an edge's shortest `(2^k + 1)`-cycle can be `C_9`, `C_17`, or `C_33`, as seen on `G_78`) has no known mechanism that converts `delta >= 3` into an exact power-of-2 cycle length. Bridging from H1a+ (`k in {1, 2}`) to general H1 (`k >= 1` varying per edge) is logically equivalent to the full Erdos-Gyarfas conjecture, and remains open.
