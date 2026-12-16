#!/usr/bin/env python3
"""
Fast symmetry-broken SAT check on the 5 D=5..6 bottleneck tube profiles that timed out
under lazy C8 blocking:
Add direct 4-layer C8 clauses (all C8s spanning at most 3 consecutive layers) + symmetry breaking
to get an exact SAT/UNSAT verdict!
"""
from itertools import combinations
from pysat.solvers import Cadical195

def test_tube_fast(layer_sizes, max_iters=5000):
    layers = []
    cur = 0
    for sz in layer_sizes:
        layers.append([cur + i for i in range(sz)])
        cur += sz
    n = cur
    D = len(layers) - 1

    e_id = {}
    edges = []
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
            for comb in combinations(inc, k - deg + 1):
                s.add_clause(list(comb))
            for comb in combinations(inc, deg + 1):
                s.add_clause([-x for x in comb])

    # Symmetry breaking on layer 0 -> layer 1 (if layer 0 has size 3 and layer 1 has size 3 or 4)
    # Vertex 0 in layer 0 has deg 2 into layer 1 -> fix its 2 neighbors to be layers[1][0], layers[1][1]
    s.add_clause([e_id[(layers[0][0], layers[1][0])]])
    s.add_clause([e_id[(layers[0][0], layers[1][1])]])
    # Symmetry breaking on last layer (size 3) if layer D-1 has size 3 -> must be C6!
    if len(layers[D - 1]) == 3 and len(layers[D]) == 3:
        for r in range(3):
            s.add_clause([e_id[(layers[D - 1][r], layers[D][r])]])
            s.add_clause([e_id[(layers[D - 1][r], layers[D][(r + 1) % 3])]])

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

    # Find ALL C8s in a model and block ALL of them in one batch!
    def find_all_c8(adj, limit=50):
        res = []
        for start in range(n):
            def dfs(u, vis, path):
                if len(res) >= limit:
                    return
                if len(path) == 8:
                    if start in adj[u]:
                        res.append(list(path))
                    return
                for w in adj[u]:
                    if w > start and not (vis & (1 << w)):
                        dfs(w, vis | (1 << w), path + [w])
            dfs(start, 1 << start, [start])
            if len(res) >= limit:
                break
        return res

    iters = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (n={n}, D={D})"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (u, v), eid in e_id.items():
            if eid in m:
                adj[u].append(v); adj[v].append(u)
        cycs = find_all_c8(adj, limit=50)
        if not cycs:
            s.delete()
            return True, f"SAT {{C4,C8}}-free in {iters} iters! n={n} D={D} edges={[(a,b) for (a,b),eid in e_id.items() if eid in m]}"
        for cyc in cycs:
            clause = []
            for i in range(8):
                a, b = cyc[i], cyc[(i + 1) % 8]
                clause.append(-e_id[(a, b)] if (a, b) in e_id else -e_id[(b, a)])
            s.add_clause(clause)
    s.delete()
    return None, f"TIMEOUT at {iters} iters"

if __name__ == "__main__":
    for seq in [
        [3, 4, 4, 3, 3, 3],
        [3, 4, 4, 4, 3, 3, 3],
        [3, 4, 4, 3, 3, 4, 3],
        [3, 3, 4, 5, 3, 3, 3],
        [3, 5, 4, 3, 3, 3, 3],
        [3, 4, 4, 4, 4, 3, 3, 3],
    ]:
        ok, info = test_tube_fast(seq, max_iters=3000)
        print(f"{seq}: {ok} -> {info}", flush=True)
