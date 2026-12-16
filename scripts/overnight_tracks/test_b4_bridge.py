#!/usr/bin/env python3
"""
Hostile counterexample test for Backward Bridge B4' (Pow2Plus1Overlap):
For every 3-connected C4-free cubic graph G (Petersen n=10, n=12, n=14, McGee n=24?):
Enumerate ALL simple cycles of length 2^r + 1 (r >= 1: lengths 3, 5, 9, 17).
Check whether there ALWAYS exist two such cycles C1 (len 2^a + 1), C2 (len 2^b + 1)
whose intersection is a SINGLE contiguous path of length:
  - t = 1 (when a == b), giving C_{2^(a+1)}, OR
  - t = 2^(a-1) + 1 (when 1 <= a <= b, b >= 2), giving C_{2^b}!

Also test specifically on M??CBBOQcWAgM?H_? (n=14) and M14_outlier (n=14) and Petersen (n=10)!
"""
from collections import deque

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j); adj[j].append(i)
    return n, adj

def find_all_cycles_of_lens(n, adj, targets):
    tset = set(targets)
    max_t = max(targets)
    res = {t: [] for t in targets}
    seen = set()
    for start in range(n):
        def dfs(u, vis, path):
            L = len(path)
            if L in tset and start in adj[u]:
                p = list(path)
                if p[1] > p[-1]:
                    p = [p[0]] + p[1:][::-1]
                tp = tuple(p)
                if tp not in seen:
                    seen.add(tp)
                    res[L].append(tp)
            if L == max_t:
                return
            for w in adj[u]:
                if w > start and not (vis & (1 << w)):
                    dfs(w, vis | (1 << w), path + [w])
        dfs(start, 1 << start, [start])
    return res

def cycle_edge_set(c):
    es = set()
    L = len(c)
    for i in range(L):
        a, b = c[i], c[(i + 1) % L]
        es.add((a, b) if a < b else (b, a))
    return es

def is_single_simple_cycle(edges):
    if not edges:
        return False
    deg = {}
    adj = {}
    for a, b in edges:
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if any(d != 2 for d in deg.values()):
        return False
    st = next(iter(deg))
    vis = {st}; q = deque([st])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in vis: vis.add(y); q.append(y)
    return len(vis) == len(deg)

def test_graph_b4prime(name, n, adj):
    # r = 1, 2, 3 -> lengths 3, 5, 9 (and 17 if n >= 17)
    r_list = [r for r in [1, 2, 3, 4] if (2**r + 1) <= n]
    targets = [2**r + 1 for r in r_list]
    cycs = find_all_cycles_of_lens(n, adj, targets)
    es_map = {r: [cycle_edge_set(c) for c in cycs[2**r + 1]] for r in r_list}
    hits_equal_t1 = 0
    hits_uneq = 0
    for a in r_list:
        # Equal length, t = 1 -> len 2^(a+1)
        L_a = es_map[a]
        for i in range(len(L_a)):
            for j in range(i + 1, len(L_a)):
                inter = L_a[i] & L_a[j]
                if len(inter) == 1:
                    xor = L_a[i] ^ L_a[j]
                    if is_single_simple_cycle(xor):
                        hits_equal_t1 += 1
        # General a <= b, b >= 2, t = 2^(a-1) + 1 -> len 2^b
        t_need = 2**(a - 1) + 1
        for b in r_list:
            if b < max(2, a):
                continue
            L_b = es_map[b]
            for i in range(len(L_a)):
                j_start = (i + 1) if a == b else 0
                for j in range(j_start, len(L_b)):
                    inter = L_a[i] & L_b[j]
                    if len(inter) == t_need:
                        xor = L_a[i] ^ L_b[j]
                        if is_single_simple_cycle(xor):
                            hits_uneq += 1
    counts = {2**r + 1: len(es_map[r]) for r in r_list}
    print(f"{name:22s} (n={n:2d}): cycles={counts}, B4(t=1)={hits_equal_t1}, B4'(t=2^(a-1)+1)={hits_uneq}")
    return (hits_equal_t1 + hits_uneq) > 0

if __name__ == "__main__":
    # 1. Petersen (n=10)
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    adj_p = [[] for _ in range(10)]
    for a, b in pet_edges: adj_p[a].append(b); adj_p[b].append(a)
    test_graph_b4prime("Petersen", 10, adj_p)

    # 2. Heawood (n=14, bipartite! ZERO odd cycles -> 0 cycles of length 2^r + 1!)
    adj_h = [[] for _ in range(14)]
    shifts = [5, -5]
    for i in range(14):
        for j in [(i + 1) % 14, (i + shifts[i % 2]) % 14]:
            if j not in adj_h[i]: adj_h[i].append(j); adj_h[j].append(i)
    test_graph_b4prime("Heawood (bipartite!)", 14, adj_h)

    # 3. M??CBBOQcWAgM?H_? (n=14)
    n, adj = parse_g6("M??CBBOQcWAgM?H_?")
    test_graph_b4prime("M14_cover_witness", n, adj)

    # 4. M14_outlier (n=14)
    n, adj = parse_g6("M?AAD?WoR_AoJ?Ag?")
    test_graph_b4prime("M14_outlier", n, adj)

    # 5. Trunc(K4) (n=12, girth 3, C4-free)
    tk4 = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(6,7),(7,8),(8,6),(9,10),(10,11),(11,9),
           (0,3),(1,6),(2,9),(4,7),(5,10),(8,11)]
    adj_tk = [[] for _ in range(12)]
    for a, b in tk4: adj_tk[a].append(b); adj_tk[b].append(a)
    test_graph_b4prime("Trunc(K4)", 12, adj_tk)
