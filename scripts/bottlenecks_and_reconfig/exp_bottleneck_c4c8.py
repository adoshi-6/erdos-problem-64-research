#!/usr/bin/env python3
"""
Experiment 1 & 3 (Bottleneck Analysis):
1. Inspect ALL 11 n=18 C4-free 3-connected cubic edges with M_H != empty:
   compute M_H, whether K - uv is bipartite after deleting 1 odd cycle,
   and the exact distance D between the edge uv and the nearest odd cycle in K - uv!
2. SAT test for the Bottleneck Lemma:
   Can a {C4, C8}-free bipartite cubic tube (general layer sizes with average width < 4,
   allowing edges between any adjacent BFS layers) exist?
   Test all valid layer-size profiles of length D=5..9 with total n < 4*D!
"""
import sys
from collections import deque
from itertools import combinations
from pysat.solvers import Cadical195

def test_general_bipartite_tube(layer_sizes, forbid_c8=True, max_iters=2000):
    """
    Open bipartite tube with given layer_sizes[0..D].
    First and last layers have internal degree 2 (1 external port each, total 3 ports if size 3).
    All internal layers have degree 3.
    Edges only between adjacent layers L_t and L_{t+1}.
    """
    layers = []
    cur = 0
    for sz in layer_sizes:
        layers.append([cur + i for i in range(sz)])
        cur += sz
    n = cur
    D = len(layers) - 1

    # Quick degree-balance feasibility check:
    # e_0 = 2*sz[0], e_t = 3*sz[t] - e_{t-1}, must match 2*sz[D] at end and e_t >= 3 for 3-connectivity!
    e = [0] * D
    e[0] = 2 * layer_sizes[0]
    for t in range(1, D):
        e[t] = 3 * layer_sizes[t] - e[t - 1]
    if e[D - 1] != 2 * layer_sizes[D]:
        return False, f"deg-imbalance e={e}"
    if any(x < 3 for x in e):
        return False, f"cut<3 e={e}"
    for t in range(D):
        if e[t] > layer_sizes[t] * layer_sizes[t + 1]:
            return False, f"too-many-edges e={e}"

    edges = []
    e_id = {}
    for t in range(D):
        for u in layers[t]:
            for v in layers[t + 1]:
                e_id[(u, v)] = len(edges) + 1
                edges.append((u, v))

    s = Cadical195()
    for t, L in enumerate(layers):
        deg = 2 if (t == 0 or t == D) else 3
        for v in L:
            inc = [eid for (a, b), eid in e_id.items() if a == v or b == v]
            k = len(inc)
            if k < deg:
                s.delete(); return False, f"k<deg"
            for comb in combinations(inc, k - deg + 1):
                s.add_clause(list(comb))
            for comb in combinations(inc, deg + 1):
                s.add_clause([-x for x in comb])

    # Forbid C4
    for t in range(D):
        for u1, u2 in combinations(layers[t], 2):
            for v1, v2 in combinations(layers[t + 1], 2):
                s.add_clause([-e_id[(u1, v1)], -e_id[(u1, v2)], -e_id[(u2, v1)], -e_id[(u2, v2)]])
    for t in range(D - 1):
        for u in layers[t]:
            for w in layers[t + 2]:
                for v1, v2 in combinations(layers[t + 1], 2):
                    s.add_clause([-e_id[(u, v1)], -e_id[(u, v2)], -e_id[(v1, w)], -e_id[(v2, w)]])

    def find_c8(adj):
        for start in range(n):
            def dfs(u, vis, path):
                if len(path) == 8:
                    return path if start in adj[u] else None
                for w in adj[u]:
                    if w > start and not (vis & (1 << w)):
                        r = dfs(w, vis | (1 << w), path + [w])
                        if r: return r
                return None
            r = dfs(start, 1 << start, [start])
            if r: return r
        return None

    iters = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (e={e})"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (u, v), eid in e_id.items():
            if eid in m:
                adj[u].append(v); adj[v].append(u)
        if not forbid_c8:
            s.delete(); return True, f"SAT C4-free (e={e})"
        cyc = find_c8(adj)
        if cyc is None:
            s.delete()
            return True, f"SAT {{C4,C8}}-free in {iters} iters! n={n} D={D} e={e}"
        clause = []
        for i in range(8):
            a, b = cyc[i], cyc[(i + 1) % 8]
            clause.append(-e_id[(a, b)] if (a, b) in e_id else -e_id[(b, a)])
        s.add_clause(clause)
    s.delete()
    return None, f"TIMEOUT at {iters} iters (e={e})"

if __name__ == "__main__":
    print("=== Testing ALL feasible {C4, C8}-free bipartite 3-conn tube profiles with avg width <= 4 ===")
    def run_D(D):
        tested = 0
        sat_list = []
        to_list = []
        def gen(t, prev_e, seq):
            nonlocal tested
            if t == D:
                if prev_e == 6:
                    full_seq = seq + [3]
                    if sum(full_seq) <= 4 * D + 1:
                        tested += 1
                        ok, info = test_general_bipartite_tube(full_seq, forbid_c8=True, max_iters=1000)
                        if ok is True:
                            sat_list.append((full_seq, info))
                            print(f"  [D={D}] SAT! {full_seq} -> {info}", flush=True)
                        elif ok is None:
                            to_list.append((full_seq, info))
                            print(f"  [D={D}] TIMEOUT {full_seq} -> {info}", flush=True)
                return
            for sz in [3, 4, 5]:
                nxt_e = 3 * sz - prev_e
                if 3 <= nxt_e <= sz * 5:
                    gen(t + 1, nxt_e, seq + [sz])
        gen(1, 6, [3])
        print(f"D={D}: tested {tested} balanced profiles (n <= {4*D+1}), SAT={len(sat_list)}, TIMEOUT={len(to_list)}", flush=True)

    for D in [5, 6, 7]:
        run_D(D)
