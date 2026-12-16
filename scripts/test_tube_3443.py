#!/usr/bin/env python3
"""
Test whether a {C4, C8}-free 3-connected bipartite cubic tube with layer sizes
repeating (3, 4, 4, 3) (average width 3.5 < 4) exists!
If SAT, attaching T1 at left (with uv in T1 and 3rd vertex offset by 1 layer so K - uv - E(T2) is bipartite)
and T2 at right gives an infinite family of {C4, C8}-free 3-connected cubic graphs
where ALL odd u-v paths have length >= 2D+1 ~ (4/7)L > L/2, DISPROVING top_half_odd_100%
even for {C4, C8}-free 3-connected cubic graphs!
"""
from itertools import combinations
from pysat.solvers import Cadical195

def test_periodic_tube(layer_sizes, forbid_c8=True, forbid_c16=False):
    # Open tube: first layer has degree 2 inside (1 boundary edge each -> T1),
    # last layer has degree 2 inside (1 boundary edge each -> T2),
    # all internal layers have degree 3.
    layers = []
    cur = 0
    for sz in layer_sizes:
        layers.append([cur + i for i in range(sz)])
        cur += sz
    n = cur

    edges = []
    e_id = {}
    for t in range(len(layers) - 1):
        for u in layers[t]:
            for v in layers[t + 1]:
                e_id[(u, v)] = len(edges) + 1
                edges.append((u, v))

    s = Cadical195()
    for t, L in enumerate(layers):
        deg = 2 if (t == 0 or t == len(layers) - 1) else 3
        for v in L:
            inc = [eid for (a, b), eid in e_id.items() if a == v or b == v]
            k = len(inc)
            if k < deg:
                s.delete(); return False, f"impossible deg at layer {t}"
            for comb in combinations(inc, k - deg + 1):
                s.add_clause(list(comb))
            for comb in combinations(inc, deg + 1):
                s.add_clause([-x for x in comb])

    # Forbid C4
    for t in range(len(layers) - 1):
        for u1, u2 in combinations(layers[t], 2):
            for v1, v2 in combinations(layers[t + 1], 2):
                s.add_clause([-e_id[(u1, v1)], -e_id[(u1, v2)], -e_id[(u2, v1)], -e_id[(u2, v2)]])
    for t in range(len(layers) - 2):
        for u in layers[t]:
            for w in layers[t + 2]:
                for v1, v2 in combinations(layers[t + 1], 2):
                    s.add_clause([-e_id[(u, v1)], -e_id[(u, v2)], -e_id[(v1, w)], -e_id[(v2, w)]])

    def find_cycle(adj, length):
        for start in range(n):
            def dfs(u, vis, path):
                if len(path) == length:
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
    while iters < 3000:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (n={n}, D={len(layers)-1})"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (u, v), eid in e_id.items():
            if eid in m:
                adj[u].append(v); adj[v].append(u)
        cyc = None
        if forbid_c8:
            cyc = find_cycle(adj, 8)
        if cyc is None and forbid_c16:
            cyc = find_cycle(adj, 16)
        if cyc is None:
            s.delete()
            return True, (n, len(layers)-1, iters, adj)
        clause = []
        for i in range(len(cyc)):
            a, b = cyc[i], cyc[(i + 1) % len(cyc)]
            clause.append(-e_id[(a, b)] if (a, b) in e_id else -e_id[(b, a)])
        s.add_clause(clause)
    s.delete()
    return None, f"TIMEOUT at {iters} iters"

if __name__ == "__main__":
    for name, sizes in [
        ("3,4,4,3 x2 (D=7)", [3,4,4,3,4,4,3]),
        ("3,4,4,3 x3 (D=10)", [3,4,4,3,4,4,3,4,4,3]),
        ("3,3,4,4,3,3 (D=5)", [3,3,4,4,3,3]),
        ("3,4,3,4,3,4,3 (D=6)", [3,4,3,4,3,4,3]),
    ]:
        ok, info = test_periodic_tube(sizes, forbid_c8=True)
        print(f"{name}: ok={ok}, info={info if not ok else f'SAT n={info[0]} D={info[1]} iters={info[2]}'}", flush=True)
