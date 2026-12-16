#!/usr/bin/env python3
"""
Hostile test of the Bottleneck Lemma:
Can an all-4-wide bipartite {C4, C8}-free cubic tube [4, 4, ..., 4] (e_t = 6 for all t) exist?
Also test [4, 5, 4, 5, 4, 5] (avg 4.5) and [4, 4, 5, 4, 4, 5] (avg 4.33) and [3, 5, 3, 5, 3, 5] (avg 4.0)!
"""
from itertools import combinations
from pysat.solvers import Cadical195

def test_open_tube(layer_sizes, e_left, e_right, max_iters=3000):
    """
    layer_sizes[0..D].
    Internal layers 1..D-1 have degree 3.
    Layer 0 has sum of degrees = e_left (each vertex deg in {1, 2, 3} -> wait: let's just fix deg=2 or deg in [1,2] for boundary, or even simpler: periodic RING of layers!).
    """
    # Actually, testing a PERIODIC RING of length P (even P, so bipartite!) is EVEN CLEANER and has NO boundary artifacts!
    P = len(layer_sizes)
    assert P % 2 == 0
    layers = []
    cur = 0
    for sz in layer_sizes:
        layers.append([cur + i for i in range(sz)])
        cur += sz
    n = cur

    e_id = {}
    edges = []
    for t in range(P):
        nt = (t + 1) % P
        for u in layers[t]:
            for v in layers[nt]:
                a, b = (u, v) if u < v else (v, u)
                if (a, b) not in e_id:
                    e_id[(a, b)] = len(edges) + 1
                    edges.append((a, b))

    s = Cadical195()
    for v in range(n):
        inc = [eid for (a, b), eid in e_id.items() if a == v or b == v]
        k = len(inc)
        if k < 3:
            s.delete(); return False, "k<3"
        for comb in combinations(inc, k - 2):
            s.add_clause(list(comb))
        for comb in combinations(inc, 4):
            s.add_clause([-x for x in comb])

    # Forbid C4: between adjacent layers and across 3 consecutive layers
    for t in range(P):
        nt = (t + 1) % P
        for u1, u2 in combinations(layers[t], 2):
            for v1, v2 in combinations(layers[nt], 2):
                def g(x, y): return e_id[(x, y)] if x < y else e_id[(y, x)]
                s.add_clause([-g(u1, v1), -g(u1, v2), -g(u2, v1), -g(u2, v2)])
    for t in range(P):
        t1 = (t + 1) % P
        t2 = (t + 2) % P
        if t2 == t: continue
        for u in layers[t]:
            for w in layers[t2]:
                for v1, v2 in combinations(layers[t1], 2):
                    def g(x, y): return e_id[(x, y)] if x < y else e_id[(y, x)]
                    s.add_clause([-g(u, v1), -g(u, v2), -g(v1, w), -g(v2, w)])

    def find_all_c8(adj, limit=50):
        res = []
        for start in range(n):
            def dfs(u, vis, path):
                if len(res) >= limit: return
                if len(path) == 8:
                    if start in adj[u]: res.append(list(path))
                    return
                for w in adj[u]:
                    if w > start and not (vis & (1 << w)):
                        dfs(w, vis | (1 << w), path + [w])
            dfs(start, 1 << start, [start])
            if len(res) >= limit: break
        return res

    iters = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (n={n}, P={P})"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (a, b), eid in e_id.items():
            if eid in m:
                adj[a].append(b); adj[b].append(a)
        cycs = find_all_c8(adj, limit=50)
        if not cycs:
            # Check edge counts between layers
            ec = []
            for t in range(P):
                nt = (t + 1) % P
                cnt = sum(1 for u in layers[t] for v in layers[nt] if v in adj[u])
                ec.append(cnt)
            s.delete()
            return True, f"SAT {{C4,C8}}-free RING! n={n} P={P} ec={ec} (iters={iters})"
        for cyc in cycs:
            clause = []
            for i in range(8):
                a, b = cyc[i], cyc[(i + 1) % 8]
                clause.append(-e_id[(a, b)] if a < b else -e_id[(b, a)])
            s.add_clause(clause)
    s.delete()
    return None, f"TIMEOUT at {iters} iters"

if __name__ == "__main__":
    for name, seq in [
        ("all-4 P=6 (n=24)", [4]*6),
        ("all-4 P=8 (n=32)", [4]*8),
        ("all-4 P=10 (n=40)", [4]*10),
        ("3,5 alt P=6 (n=24)", [3,5]*3),
        ("3,5 alt P=8 (n=32)", [3,5]*4),
        ("3,4,4,4 P=8 (n=30, avg=3.75)", [3,4,4,4]*2),
        ("4,4,5 P=6 (n=26, avg=4.33)", [4,4,5]*2),
    ]:
        ok, info = test_open_tube(seq, 0, 0, max_iters=3000)
        print(f"{name:32s}: {ok} -> {info}", flush=True)
