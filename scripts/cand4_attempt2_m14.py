#!/usr/bin/env python3
"""
Candidate 4, Attempt 2:
Part A: Dissect M14_outlier (M?AAD?WoR_AoJ?Ag?, n=14, e=(3,8), L=13, M_H={7}):
  - List all C8s in M14_outlier
  - Check whether every C8 uses a specific edge or whether the 9->5 / 9->8->6->5 bypass
    can exist in a {C4, C8}-free graph at larger n!
Part B: Test top_half_odd_100% on actual {C4, C8}-free 3-connected cubic graphs:
  - Balaban 10-cage (n=70, girth 10, bipartite, {C4,C8}-free) - sample/check odd lengths in [L/2, L]
  - Any {C4, C8}-free graphs we can construct (e.g., generalized Petersen / Cayley / 72-vertex graph)
"""
from collections import deque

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

def find_all_cycles_len(n, adj, target):
    cycs = set()
    for start in range(n):
        def dfs(u, vis, path):
            if len(path) == target:
                if start in adj[u]:
                    # canonicalize
                    p = list(path)
                    if p[1] > p[-1]:
                        p = [p[0]] + p[1:][::-1]
                    cycs.add(tuple(p))
                return
            for w in adj[u]:
                if w > start and not (vis & (1 << w)):
                    dfs(w, vis | (1 << w), path + [w])
        dfs(start, 1 << start, [start])
    return sorted(cycs)

def dissect_m14():
    s = "M?AAD?WoR_AoJ?Ag?"
    n, adj = parse_g6(s)
    print(f"=== Part A: Dissecting M14_outlier (n={n}, e=(3,8)) ===")
    # Print adjacency list
    for i in range(n):
        print(f"  {i:2d}: {adj[i]}")
    for L in [3, 4, 5, 6, 7, 8, 9]:
        cs = find_all_cycles_len(n, adj, L)
        print(f"  #C_{L} = {len(cs)}")
        if L == 8:
            # Check which edges appear in C8s
            edge_c8 = {}
            for c in cs:
                for i in range(8):
                    a, b = c[i], c[(i+1)%8]
                    e = (min(a,b), max(a,b))
                    edge_c8[e] = edge_c8.get(e, 0) + 1
            all_edges = [(i, j) for i in range(n) for j in adj[i] if i < j]
            no_c8_edges = [e for e in all_edges if e not in edge_c8]
            print(f"  Edges NOT in any C8 ({len(no_c8_edges)}/{len(all_edges)}): {no_c8_edges}")
            print(f"  Sample C8s: {cs[:5]}")

if __name__ == "__main__":
    dissect_m14()
