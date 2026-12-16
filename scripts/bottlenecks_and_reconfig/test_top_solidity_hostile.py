#!/usr/bin/env python3
"""
Hostile counterexample checks for Step 1 (Top-3 Solidity {L-2, L-1, L} and Same-Parity Top-2 {L-2, L})
and Step 2 (top_half_odd_100%: every odd integer in (L/2, L] is in S_H(u,v)).

Tests:
1. Exact u-v path spectrum on:
   - McGee graph (n=24, girth 7, non-bipartite, 3-connected cubic)
   - Coxeter graph (n=28, girth 7, non-Hamiltonian, 3-connected cubic)
   - Flower snarks J_5 (n=20), J_7 (n=28) (non-Hamiltonian, 3-connected cubic, C4-free)
   - Blanuša snarks (n=18, non-Hamiltonian, 3-connected cubic, C4-free)
   - Loupekine snark (n=22, non-Hamiltonian, C4-free)
   - Mostly-bipartite + 1 triangle expansion test (e.g. Tutte-Coxeter / Heawood / Horton-like / Georges)
2. Exhaustive check on n=18 C4-free 3-connected cubic graphs (if g6 input provided).
"""
import sys
import time
from collections import deque

def is_connected(n, adj, banned=None):
    banned = banned or set()
    start = next((i for i in range(n) if i not in banned), None)
    if start is None:
        return True
    vis = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in banned and w not in vis:
                vis.add(w)
                q.append(w)
    return len(vis) == n - len(banned)

def is_3_connected(n, adj):
    for i in range(n):
        for j in range(i + 1, n):
            if not is_connected(n, adj, {i, j}):
                return False
    return True

def is_bipartite(n, adj):
    col = [-1] * n
    for s in range(n):
        if col[s] != -1:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if col[w] == -1:
                    col[w] = 1 - col[u]
                    q.append(w)
                elif col[w] == col[u]:
                    return False
    return True

def has_c4(n, adj):
    adj_set = [set(a) for a in adj]
    for u in range(n):
        for v in range(u + 1, n):
            if len(adj_set[u] & adj_set[v]) >= 2:
                return True
    return False

def uv_spectrum_bitmask(n, adj, u, v, max_states=None):
    """Exact u-v simple path spectrum in H = G - uv via DFS with reachability pruning."""
    adj_h = [[w for w in adj[i] if not ((i == u and w == v) or (i == v and w == u))] for i in range(n)]
    # Use bitmask DFS with pruning: if v is unreachable from curr in remaining vertices, prune.
    # For n <= 28, fast C-like iterative/recursive DFS.
    spec = set()
    # Precompute neighbor bitmasks
    nbr = [0] * n
    for i in range(n):
        m = 0
        for w in adj_h[i]:
            m |= (1 << w)
        nbr[i] = m
    v_bit = 1 << v
    full = (1 << n) - 1

    # Also track per-vertex max path length if needed? No, just spectrum.
    # Fast BFS reachability check every few steps or when remaining is small.
    nodes_visited = 0

    def dfs(curr, vis, length):
        nonlocal nodes_visited
        nodes_visited += 1
        if max_states and nodes_visited > max_states:
            return
        # Direct edge to v
        if nbr[curr] & v_bit:
            spec.add(length + 1)
        # Check if v is still reachable from curr via unvisited vertices
        unvis = full ^ vis
        if not (unvis & v_bit):
            return
        # Quick 1-step check: does v have any unvisited neighbor (or curr)?
        if not (nbr[v] & (unvis | (1 << curr))):
            return
        m = nbr[curr] & unvis & ~v_bit
        while m:
            lsb = m & -m
            nxt = lsb.bit_length() - 1
            dfs(nxt, vis | lsb, length + 1)
            m ^= lsb

    dfs(u, 1 << u, 0)
    return sorted(spec), (max_states is not None and nodes_visited > max_states)

def build_coxeter():
    # Standard 28-vertex Coxeter graph (3-connected, girth 7, non-Hamiltonian, vertex-transitive)
    # 3 heptagons (A0..A6, B0..B6, C0..C6) + center 7-star? Wait: standard construction:
    # 7-cycle A (step 1), 7-cycle B (step 2), 7-cycle C (step 3), plus 7 vertices D0..D6
    # where Di connects to Ai, Bi, Ci.
    n = 28
    adj = [[] for _ in range(n)]
    def add(x, y):
        adj[x].append(y)
        adj[y].append(x)
    for i in range(7):
        add(i, (i + 1) % 7)             # A: 0..6, step 1
        add(7 + i, 7 + (i + 2) % 7)     # B: 7..13, step 2
        add(14 + i, 14 + (i + 3) % 7)   # C: 14..20, step 3
        add(21 + i, i)                  # D: 21..27
        add(21 + i, 7 + i)
        add(21 + i, 14 + i)
    return n, adj

def build_mcgee():
    # McGee graph: 24-vertex (3,7)-cage, LCF [12, 7, -7]^8
    n = 24
    adj = [[] for _ in range(n)]
    def add(x, y):
        if y not in adj[x]:
            adj[x].append(y)
            adj[y].append(x)
    shifts = [12, 7, -7]
    for i in range(n):
        add(i, (i + 1) % n)
        add(i, (i + shifts[i % 3]) % n)
    return n, adj

def build_flower_snark(k):
    # Flower snark J_k (k odd >= 5), n = 4k, 3-connected, C4-free, non-Hamiltonian
    n = 4 * k
    adj = [[] for _ in range(n)]
    def add(x, y):
        adj[x].append(y)
        adj[y].append(x)
    # For each i in 0..k-1: center a_i = 4i, b_i = 4i+1, c_i = 4i+2, d_i = 4i+3
    for i in range(k):
        a, b, c, d = 4*i, 4*i+1, 4*i+2, 4*i+3
        add(a, b); add(a, c); add(a, d)
        ni = (i + 1) % k
        nb, nc, nd = 4*ni+1, 4*ni+2, 4*ni+3
        add(b, nb)
        if i < k - 1:
            add(c, nc)
            add(d, nd)
        else:
            # Twist!
            add(c, nd)
            add(d, nc)
    return n, adj

def build_blanusa1():
    # Blanusa snark 1 (18 vertices, non-Hamiltonian, 3-connected, girth 5)
    edges = [
        (0,1),(0,2),(0,16),(1,3),(1,17),(2,4),(2,5),(3,6),(3,7),
        (4,8),(4,11),(5,9),(5,10),(6,8),(6,9),(7,10),(7,11),
        (8,12),(9,13),(10,14),(11,15),(12,14),(12,16),(13,15),(13,17),
        (14,17),(15,16)
    ]
    n = 18
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    return n, adj

def check_graph(name, n, adj, edges_to_test=None, max_states=None):
    c3 = is_3_connected(n, adj)
    bip = is_bipartite(n, adj)
    c4 = has_c4(n, adj)
    print(f"\n=== {name} (n={n}, 3-conn={c3}, bip={bip}, has_C4={c4}) ===", flush=True)
    if edges_to_test is None:
        edges_to_test = [(u, v) for u in range(n) for v in adj[u] if u < v]
    for u, v in edges_to_test:
        t0 = time.time()
        spec, trunc = uv_spectrum_bitmask(n, adj, u, v, max_states=max_states)
        dt = time.time() - t0
        L = max(spec)
        top3 = all((L - d) in spec for d in (0, 1, 2))
        top2_same = (L - 2) in spec
        top_odds = [x for x in range(L // 2 + 1, L + 1) if x % 2 == 1]
        miss_odds = [x for x in top_odds if x not in spec]
        print(f"  e=({u},{v}): L={L}, top3={top3}, L-2={top2_same}, miss_top_odds={miss_odds}, spec={spec} ({dt:.2f}s{' TRUNC' if trunc else ''})", flush=True)

if __name__ == "__main__":
    # 1. Blanusa 1 (n=18, non-Hamiltonian, girth 5)
    n, adj = build_blanusa1()
    check_graph("Blanusa-1", n, adj)

    # 2. Flower snark J_5 (n=20, non-Hamiltonian, girth 5)
    n, adj = build_flower_snark(5)
    # Test representative edges: (0,1), (0,2), (1,5), (2,6)
    check_graph("Flower J_5", n, adj, edges_to_test=[(0,1), (0,2), (1,5), (2,6)])

    # 3. McGee (n=24, girth 7)
    n, adj = build_mcgee()
    # Edge orbits of McGee: (0,1), (0,12), (1,8)
    check_graph("McGee", n, adj, edges_to_test=[(0,1), (0,12), (1,8)])
