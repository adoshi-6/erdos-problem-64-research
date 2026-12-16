#!/usr/bin/env python3
"""
Exact SAT test of the 1-Edge-Bipartization Bottleneck Lemma:
Can a {C4, C8}-free bipartite graph B with:
  - L_0 = {u, v} (size 2, deg 2 each -> e_0 = 4)
  - L_D = {a, b} (size 2, deg 2 each -> e_{D-1} = 4)
  - internal layers L_1 .. L_{D-1} of degree 3
  - edges ONLY between L_t and L_{t+1}
exist with total n <= 4*D + 2 (which is required for 2D + 1 > (n-1)/2)?
Note: we allow L_1 to have size 3 (if u,v share a neighbor -> triangle u-v-x) or size 4 (disjoint neighbors).
"""
from itertools import combinations
from pysat.solvers import Cadical195

def test_bipartite_bottleneck(layer_sizes, max_iters=3000):
    D = len(layer_sizes) - 1
    e = [0] * D
    e[0] = 2 * layer_sizes[0] # = 4
    for t in range(1, D):
        e[t] = 3 * layer_sizes[t] - e[t - 1]
    if e[D - 1] != 2 * layer_sizes[D]:
        return False, "imbalanced"
    if any(x < 3 for x in e): # 3-connectivity of K = B + uv + ab requires e_t >= 3!
        return False, f"cut<3 e={e}"
    for t in range(D):
        if e[t] > layer_sizes[t] * layer_sizes[t + 1]:
            return False, f"too-dense e={e}"

    layers = []
    cur = 0
    for sz in layer_sizes:
        layers.append([cur + i for i in range(sz)])
        cur += sz
    n = cur

    e_id = {}
    for t in range(D):
        for u in layers[t]:
            for v in layers[t + 1]:
                e_id[(u, v)] = len(e_id) + 1

    s = Cadical195()
    for t, L in enumerate(layers):
        deg = 2 if (t == 0 or t == D) else 3
        for v in L:
            inc = [eid for (a, b), eid in e_id.items() if a == v or b == v]
            k = len(inc)
            if k < deg:
                s.delete(); return False, "k<deg"
            for comb in combinations(inc, k - deg + 1): s.add_clause(list(comb))
            for comb in combinations(inc, deg + 1): s.add_clause([-x for x in comb])

    # Symmetry breaking on L_0 -> L_1:
    # u = 0 connects to layers[1][0], layers[1][1]
    s.add_clause([e_id[(0, layers[1][0])]])
    s.add_clause([e_id[(0, layers[1][1])]])
    if len(layers[1]) == 3:
        # v = 1 must share 1 neighbor with u (cannot share 2 -> C4!)
        s.add_clause([e_id[(1, layers[1][1])]])
        s.add_clause([e_id[(1, layers[1][2])]])
    elif len(layers[1]) == 4:
        # If u,v share a neighbor, 1 vertex in L1 has deg 0 from L0 -> impossible in BFS!
        # Wait: every vertex in L_1 MUST have deg >= 1 from L_0 (BFS layer!), so v=1 MUST connect to layers[1][2], layers[1][3]!
        s.add_clause([e_id[(1, layers[1][2])]])
        s.add_clause([e_id[(1, layers[1][3])]])

    # Also BFS property: every vertex in L_t (t >= 1) has at least 1 neighbor in L_{t-1}!
    for t in range(1, D + 1):
        for v in layers[t]:
            s.add_clause([e_id[(u, v)] for u in layers[t - 1]])

    # Forbid C4 (including C4 through uv or ab! Wait: uv is an edge in K, so u,v cannot have a path of length 3 in B!
    # In B, u and v are in the SAME color class, so every u-v path in B has EVEN length (no length 3!).
    # Wait: what about u-x-v (length 2) + uv = C3 (allowed!). What about C4 inside B:
    for t in range(D):
        for u1, u2 in combinations(layers[t], 2):
            for v1, v2 in combinations(layers[t + 1], 2):
                s.add_clause([-e_id[(u1, v1)], -e_id[(u1, v2)], -e_id[(u2, v1)], -e_id[(u2, v2)]])
    for t in range(D - 1):
        for u in layers[t]:
            for w in layers[t + 2]:
                for v1, v2 in combinations(layers[t + 1], 2):
                    s.add_clause([-e_id[(u, v1)], -e_id[(u, v2)], -e_id[(v1, w)], -e_id[(v2, w)]])

    def find_all_c8(adj, limit=80):
        res = []
        # Also include edges (0,1) and (n-2,n-1) when checking C8 of K = B + uv + ab!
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
            return False, f"UNSAT in {iters} iters (n={n}, e={e})"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (a, b), eid in e_id.items():
            if eid in m:
                adj[a].append(b); adj[b].append(a)
        # Add uv=(0,1) and ab=(n-2,n-1) to check C8 in K!
        adj[0].append(1); adj[1].append(0)
        adj[n-2].append(n-1); adj[n-1].append(n-2)
        cycs = find_all_c8(adj, limit=80)
        if not cycs:
            s.delete()
            return True, f"SAT {{C4,C8}}-FREE BOTTLENECK! n={n} D={D} seq={layer_sizes} e={e} (iters={iters})"
        for cyc in cycs:
            cl = []
            for i in range(8):
                a, b = cyc[i], cyc[(i + 1) % 8]
                if (a, b) in e_id: cl.append(-e_id[(a, b)])
                elif (b, a) in e_id: cl.append(-e_id[(b, a)])
            if cl:
                s.add_clause(cl)
    s.delete()
    return None, f"TIMEOUT at {iters} iters (n={n}, e={e})"

def main():
    for D in [3, 5, 7]:
        tested, sat, to = 0, 0, 0
        def gen(t, prev_e, seq):
            nonlocal tested, sat, to
            if t == D:
                if prev_e == 4:
                    full = seq + [2]
                    if sum(full) <= 4 * D + 2:
                        tested += 1
                        ok, info = test_bipartite_bottleneck(full, max_iters=2000)
                        if ok is True:
                            sat += 1
                            print(f"  [D={D}] *** {info} ***", flush=True)
                        elif ok is None:
                            to += 1
                            print(f"  [D={D}] TIMEOUT {full} -> {info}", flush=True)
                return
            lo = 3 if t == 1 else 2
            hi = 4 if t == 1 else 6
            for sz in range(lo, hi + 1):
                nxt_e = 3 * sz - prev_e
                if 3 <= nxt_e <= sz * 6:
                    gen(t + 1, nxt_e, seq + [sz])
        gen(1, 4, [2])
        print(f"D={D}: tested {tested} balanced profiles (n <= {4*D+2}), SAT={sat}, TIMEOUT={to}", flush=True)

if __name__ == "__main__":
    main()
