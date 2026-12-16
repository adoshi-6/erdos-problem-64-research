#!/usr/bin/env python3
"""
Hostile counterexample tests for:
1. 3-rail bipartite cylinder + 2 triangles (C4-free, 3-connected cubic):
   verify it misses ALL odd lengths in (L/2, ~2L/3), disproving top_half_odd_100% without C8-freeness.
2. SAT search for a {C4, C8}-free 3-connected bipartite cubic tube with diam > n/4
   (average layer size <= 4): if SAT, expanding endpoints a,b to triangles T1, T2
   gives a {C4, C8}-free 3-connected cubic counterexample to top_half_odd_100%!
"""
import sys
from pysat.solvers import Cadical195

def build_3rail_cylinder_2tri(m):
    """
    m pairs of layers (2m layers of 3 vertices each) + 2 triangles T1 (at layer 0) and T2 (at layer 2m-1).
    Wait: layer 0 has 3 vertices (color A), connected to T1 (3 vertices, triangle) by 3 matching edges.
    Layer 2m-1 has 3 vertices (color B), connected to T2 (3 vertices, triangle) by 3 matching edges.
    Between layer 2t and 2t+1: C6. Between layer 2t+1 and 2t+2: matching M3.
    Total n = 6m + 6.
    """
    n = 6 * m + 6
    adj = [[] for _ in range(n)]
    def add(x, y):
        adj[x].append(y); adj[y].append(x)
    # T1 = 0, 1, 2
    add(0, 1); add(1, 2); add(2, 0)
    # T2 = n-3, n-2, n-1
    t2 = n - 3
    add(t2, t2 + 1); add(t2 + 1, t2 + 2); add(t2 + 2, t2)
    # Connect T1 to layer 0 (vertices 3, 4, 5)
    for r in range(3):
        add(r, 3 + r)
    # Layers 0 .. 2m-1: layer L starts at 3 + 3*L
    for L in range(2 * m - 1):
        base0 = 3 + 3 * L
        base1 = 3 + 3 * (L + 1)
        if L % 2 == 0:
            # C6 between layer L and L+1
            for r in range(3):
                add(base0 + r, base1 + r)
                add(base0 + r, base1 + (r + 1) % 3)
        else:
            # Matching between layer L and L+1
            for r in range(3):
                add(base0 + r, base1 + r)
    # Connect layer 2m-1 to T2
    last_base = 3 + 3 * (2 * m - 1)
    for r in range(3):
        add(last_base + r, t2 + r)
    return n, adj

def test_tube_sat(num_layers, width=4, forbid_c8=True):
    """
    Search for a bipartite {C4, C8}-free cubic graph organized in BFS layers:
    L_0 (size 1, vertex 0), L_1 (size 3), L_2..L_{num_layers-2} (size `width`), L_{num_layers-1} (size 3), L_{num_layers} (size 1).
    Edges ONLY between L_t and L_{t+1}, every vertex has degree 3.
    Total n = 1 + 3 + (num_layers - 3)*width + 3 + 1 = 8 + (num_layers - 3)*width.
    Distance(start, end) = num_layers.
    We want 2*num_layers + 1 > (n + 4)/2, i.e., 4*num_layers > n + 2.
    For width=4: n = 4*num_layers - 4, so 2*num_layers + 1 = n/2 + 3 > L/2!
    Wait: even better, check if a simple periodic 4-layer-width {C4, C8}-free bipartite cubic tube exists!
    """
    layers = [[0]]
    cur = 1
    layers.append([cur, cur+1, cur+2]); cur += 3
    for _ in range(num_layers - 3):
        layers.append([cur + i for i in range(width)]); cur += width
    layers.append([cur, cur+1, cur+2]); cur += 3
    layers.append([cur]); cur += 1
    n = cur

    # Candidate edges only between adjacent layers
    edges = []
    e_id = {}
    for t in range(len(layers) - 1):
        for u in layers[t]:
            for v in layers[t + 1]:
                e_id[(u, v)] = len(edges) + 1
                edges.append((u, v))

    s = Cadical195()
    # Degree 3 for every vertex
    from itertools import combinations
    for v in range(n):
        inc = [eid for (a, b), eid in e_id.items() if a == v or b == v]
        # Exactly 3 of inc are true
        # At least 3: every subset of size len(inc)-2 has at least 1 true
        k = len(inc)
        if k < 3:
            s.delete(); return False, None
        for comb in combinations(inc, k - 2):
            s.add_clause(list(comb))
        for comb in combinations(inc, 4):
            s.add_clause([-x for x in comb])

    # Forbid C4: between layer t and t+1, no K_{2,2}
    for t in range(len(layers) - 1):
        A, B = layers[t], layers[t + 1]
        for u1, u2 in combinations(A, 2):
            for v1, v2 in combinations(B, 2):
                s.add_clause([-e_id[(u1, v1)], -e_id[(u1, v2)], -e_id[(u2, v1)], -e_id[(u2, v2)]])
    # Also no C4 spanning L_t - L_{t+1} - L_{t+2} (impossible in bipartite! Wait: u in L_t, v1,v2 in L_{t+1}, w in L_{t+2} IS a C4!)
    for t in range(len(layers) - 2):
        for u in layers[t]:
            for w in layers[t + 2]:
                for v1, v2 in combinations(layers[t + 1], 2):
                    s.add_clause([-e_id[(u, v1)], -e_id[(u, v2)], -e_id[(v1, w)], -e_id[(v2, w)]])

    # Lazy C8 blocking loop
    iters = 0
    while True:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (n={n}, D={num_layers})"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (u, v), eid in e_id.items():
            if eid in m:
                adj[u].append(v); adj[v].append(u)
        if not forbid_c8:
            s.delete(); return True, (n, adj)
        # Find any C8
        found_c8 = None
        for start in range(n):
            def dfs(u, vis, path):
                if len(path) == 8:
                    if start in adj[u]:
                        return path
                    return None
                for w in adj[u]:
                    if w > start and not (vis & (1 << w)):
                        res = dfs(w, vis | (1 << w), path + [w])
                        if res:
                            return res
                return None
            res = dfs(start, 1 << start, [start])
            if res:
                found_c8 = res
                break
        if found_c8 is None:
            s.delete()
            return True, (n, adj, iters)
        # Block this C8
        clause = []
        for i in range(8):
            a, b = found_c8[i], found_c8[(i + 1) % 8]
            if (a, b) in e_id: clause.append(-e_id[(a, b)])
            else: clause.append(-e_id[(b, a)])
        s.add_clause(clause)
        if iters >= 5000:
            s.delete()
            return None, f"TIMEOUT at {iters} iters"

if __name__ == "__main__":
    # 1. Verify 3-rail cylinder + 2 triangles (m=3, n=24)
    n, adj = build_3rail_cylinder_2tri(3)
    print(f"3-rail cylinder + 2 triangles: n={n}, degs={set(len(a) for a in adj)}")
    # Compute u-v spectrum for e=(0, 1)
    u, v = 0, 1
    nbr = [0] * n
    for i in range(n):
        for w in adj[i]:
            if not ((i == u and w == v) or (i == v and w == u)):
                nbr[i] |= (1 << w)
    spec = set()
    v_bit = 1 << v
    full = (1 << n) - 1
    def dfs(curr, vis, length):
        if nbr[curr] & v_bit:
            spec.add(length + 1)
        unvis = full ^ vis
        if not (nbr[v] & (unvis | (1 << curr))):
            return
        m = nbr[curr] & unvis & ~v_bit
        while m:
            lsb = m & -m
            dfs(lsb.bit_length() - 1, vis | lsb, length + 1)
            m ^= lsb
    dfs(u, 1 << u, 0)
    spec = sorted(spec)
    L = max(spec)
    miss_odds = [x for x in range(L // 2 + 1, L + 1) if x % 2 == 1 and x not in spec]
    print(f"  e=(0,1): L={L}, min_odd={min(x for x in spec if x%2==1)}, miss_top_odds={miss_odds}")
    print(f"  spec={spec}")

    # 2. Test {C4, C8}-free width-4 bipartite tube
    for D in [6, 7, 8]:
        res, info = test_tube_sat(D, width=4, forbid_c8=True)
        print(f"Width-4 {{C4,C8}}-free bipartite tube D={D}: res={res}, info={info if not res else f'SAT n={info[0]} iters={info[2]}'}")
