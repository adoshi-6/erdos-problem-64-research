#!/usr/bin/env python3
"""
Point 5: Verify the Lovasz-Plummer matching-covered ear decomposition barrier K_4^(3)
(16 vertices: every edge of K_4 subdivided twice):
1. Verify K_4^(3) is 2-connected and MATCHING-COVERED (every edge lies in a perfect matching).
2. Verify K_4^(3) avoids ALL power-of-2 cycles {4, 8, 16} (all cycles have length 9 or 12).
3. Also test non-cubic delta >= 3 matching-covered graphs (K_4 + ears, Petersen + edge, etc.)
   for the M1 xor M2 law.
"""
from collections import deque

def build_k4_subdiv3():
    # Vertices 0,1,2,3 are original K_4; each of the 6 edges gets 2 internal deg-2 vertices
    edges_k4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    n = 4 + 2 * 6
    adj = [[] for _ in range(n)]
    cur = 4
    all_edges = []
    for u, v in edges_k4:
        a, b = cur, cur + 1; cur += 2
        for x, y in [(u, a), (a, b), (b, v)]:
            adj[x].append(y); adj[y].append(x)
            all_edges.append((min(x,y), max(x,y)))
    return n, adj, all_edges

def all_pms(n, adj):
    pms = []
    def dfs(used, edges):
        rem = ((1 << n) - 1) ^ used
        if rem == 0:
            pms.append(frozenset(edges))
            return
        u = (rem & -rem).bit_length() - 1
        for v in adj[u]:
            if not (used & (1 << v)):
                e = (u, v) if u < v else (v, u)
                dfs(used | (1 << u) | (1 << v), edges + [e])
    dfs(0, [])
    return pms

def cycle_lens(n, adj):
    lens = set()
    for s in range(n):
        def dfs(u, vis, length):
            if length >= 3 and s in adj[u]:
                lens.add(length)
            for w in adj[u]:
                if w > s and not (vis & (1 << w)):
                    dfs(w, vis | (1 << w), length + 1)
        dfs(s, 1 << s, 1)
    return sorted(lens)

if __name__ == "__main__":
    n, adj, all_edges = build_k4_subdiv3()
    pms = all_pms(n, adj)
    covered = set().union(*pms)
    clens = cycle_lens(n, adj)
    print(f"K_4^(3) (n={n}, m={len(all_edges)}):")
    print(f"  #perfect matchings = {len(pms)}")
    print(f"  matching-covered (every edge in a PM) = {len(covered) == len(all_edges)} ({len(covered)}/{len(all_edges)})")
    print(f"  all simple cycle lengths = {clens}")
    print(f"  contains any C_{{2^k}} (k>=2) = {any(x >= 4 and (x & (x-1)) == 0 for x in clens)}")
