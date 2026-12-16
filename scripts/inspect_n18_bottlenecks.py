#!/usr/bin/env python3
"""
For the 5 distinct n=18 C4-free 3-connected cubic graphs with M_H != empty,
compute:
- exact M_H = {m odd: L/2 <= m <= L, m not in S_H}
- min odd u-v path length
- distance from {u,v} to nearest odd cycle in K - uv (and min odd cycle length)
- whether K - uv is bipartite after removing 1 edge!
"""
from collections import deque

cases = [
    ("Q????A?WAoW_g_KOAo?X?AS?B_?", (0, 8)),
    ("Q????A?WAoW_g_CSAS?[?@W?h??", (0, 8)),
    ("Q????A?WC`P_AgQOI_?e?H_?`O?", (0, 8)),
    ("Q????A?WC`P_AgQOI_?M?K_?`O?", (0, 8)),
    ("Q????A?WC`P_AgEOI_AE?H_?`O?", (0, 8)),
]

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63
                idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j); adj[j].append(i)
    return n, adj

def is_bipartite_edges(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    col = [-1] * n
    for s in range(n):
        if col[s] != -1: continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if col[w] == -1: col[w] = 1 - col[u]; q.append(w)
                elif col[w] == col[u]: return False, col
    return True, col

for g6, (u, v) in cases:
    n, adj = parse_g6(g6)
    edges_h = [(i, j) for i in range(n) for j in adj[i] if i < j and not (i == u and j == v)]
    # Check 1-edge bipartization of H = K - uv
    bip1 = []
    for idx_e, (a, b) in enumerate(edges_h):
        ok, col = is_bipartite_edges(n, edges_h[:idx_e] + edges_h[idx_e+1:])
        if ok:
            bip1.append(((a, b), col[u] == col[v]))
    # Compute BFS distances from {u, v} in H
    dist = [-1] * n
    dist[u] = dist[v] = 0
    q = deque([u, v])
    while q:
        x = q.popleft()
        for w in adj[x]:
            if (x == u and w == v) or (x == v and w == u): continue
            if dist[w] == -1:
                dist[w] = dist[x] + 1
                q.append(w)
    print(f"{g6} e=({u},{v}): 1-edge-bipartizable={len(bip1)>0}")
    for (a, b), same_col in bip1[:3]:
        print(f"  remove edge ({a},{b}): u,v same_color={same_col}, dist_from_uv=({dist[a]},{dist[b]})")
    if not bip1:
        # Check 2-edge bipartization
        found2 = 0
        for i in range(len(edges_h)):
            for j in range(i + 1, len(edges_h)):
                ok, col = is_bipartite_edges(n, [e for k, e in enumerate(edges_h) if k != i and k != j])
                if ok and col[u] == col[v]:
                    found2 += 1
                    if found2 <= 2:
                        e1, e2 = edges_h[i], edges_h[j]
                        print(f"  remove 2 edges {e1},{e2}: u,v same_color=True, dists=({dist[e1[0]]},{dist[e1[1]]}),({dist[e2[0]]},{dist[e2[1]]})")
        print(f"  total 2-edge same-color bipartizations: {found2}")
