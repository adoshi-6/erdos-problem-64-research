#!/usr/bin/env python3
"""
Hostile Counterexample Check for the Treewidth-3 Triangle-Expansion Theorem!
Tests whether ANY 3-connected cubic base graph B (K4, Prism, K33, Cube Q3, Wagners M8,
and circular ladders C_r x K2) admits non-negative integer vertex weights k_v >= 0
such that for EVERY simple cycle Z in B, the lifted solid interval
  [|Z| + sum_{v in Z} k_v,  |Z| + 2 * sum_{v in Z} k_v]
avoids all powers of 2!
"""
from pysat.solvers import Cadical195

POW2 = {4, 8, 16, 32, 64, 128, 256, 512}


def interval_avoids_pow2(L, s):
    lo, hi = L + s, L + 2 * s
    return not any(lo <= p <= hi for p in POW2)


def all_simple_cycles(adj):
    n = len(adj)
    cycles = []
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            for nb in adj[cur]:
                if nb == start and len(path) >= 3:
                    if path[1] < path[-1]:
                        cycles.append(list(path))
                elif nb > start and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return cycles


def test_weights_z3_or_bruteforce(name, adj, max_k=15):
    """Search for weights k_v in [0, max_k] avoiding all powers of 2 on every cycle."""
    n = len(adj)
    cycles = all_simple_cycles(adj)
    print(f"\n=== {name} (n={n}, #cycles={len(cycles)}) ===")

    # Use backtracking with constraint propagation (very fast for n <= 12)
    # Order cycles by length ascending
    cycles.sort(key=len)
    # Precompute allowed s for each cycle length L
    allowed_s = {}
    for L in set(len(c) for c in cycles):
        allowed_s[L] = {s for s in range(n * max_k + 1) if interval_avoids_pow2(L, s)}

    # Check with Z3 if available, else DFS
    try:
        import z3
        opt = z3.Solver()
        ks = [z3.Int(f"k_{i}") for i in range(n)]
        for k in ks:
            opt.add(k >= 0, k <= max_k)
        for cyc in cycles:
            L = len(cyc)
            s = z3.Sum([ks[v] for v in cyc])
            # Forbid every power of 2 p in [L, L + 2*L*max_k]
            for p in POW2:
                if p >= L and p <= L + 2 * L * max_k:
                    # Not (L + s <= p <= L + 2*s)
                    opt.add(z3.Or(L + s > p, L + 2 * s < p))
        res = opt.check()
        if res == z3.sat:
            m = opt.model()
            vals = [m[k].as_long() for k in ks]
            print(f"  [COUNTEREXAMPLE FOUND!] weights k = {vals}")
            for cyc in cycles[:8]:
                s = sum(vals[v] for v in cyc)
                print(f"    L={len(cyc)}, s={s}, interval=[{len(cyc)+s}, {len(cyc)+2*s}]")
        else:
            print(f"  UNSAT for all k_v in [0, {max_k}]! (NO weighting avoids powers of 2)")
    except ImportError:
        print("  z3 not installed")


if __name__ == "__main__":
    # 1. K4
    K4 = [[1,2,3],[0,2,3],[0,1,3],[0,1,2]]
    test_weights_z3_or_bruteforce("K4", K4, max_k=30)

    # 2. Triangular Prism (C3 x K2)
    Prism = [[1,2,3],[0,2,4],[0,1,5],[0,4,5],[1,3,5],[2,3,4]]
    test_weights_z3_or_bruteforce("Triangular Prism (C3 x K2)", Prism, max_k=30)

    # 3. K_{3,3}
    K33 = [[3,4,5],[3,4,5],[3,4,5],[0,1,2],[0,1,2],[0,1,2]]
    test_weights_z3_or_bruteforce("K_{3,3}", K33, max_k=30)

    # 4. Cube Q3 (n=8)
    Q3 = [[1,3,4],[0,2,5],[1,3,6],[0,2,7],[0,5,7],[1,4,6],[2,5,7],[3,4,6]]
    test_weights_z3_or_bruteforce("Cube Q3", Q3, max_k=25)

    # 5. Wagner graph M8 (Mobius ladder, n=8, tw=3)
    M8 = [[1,7,4],[0,2,5],[1,3,6],[2,4,7],[3,5,0],[4,6,1],[5,7,2],[6,0,3]]
    test_weights_z3_or_bruteforce("Wagner M8 (tw=3)", M8, max_k=25)

    # 6. Pentagonal Prism (C5 x K2, n=10, tw=3? No, C5 x K2 has tw=4! Actually C_r x K2 has tw=3 for r=3,4 and tw=4 for r>=5? Wait: C5 x K2 has tw=3? Let's check!)
    P5 = [[1,4,5],[0,2,6],[1,3,7],[2,4,8],[3,0,9],[0,6,9],[1,5,7],[2,6,8],[3,7,9],[4,8,5]]
    test_weights_z3_or_bruteforce("Pentagonal Prism (C5 x K2)", P5, max_k=20)
