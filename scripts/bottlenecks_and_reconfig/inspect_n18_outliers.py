#!/usr/bin/env python3
"""
Inspect the 11 n=18 fail_top_odd graphs from g18.g6:
- Check if they contain C8 or C16
- Print their structure (triangles, C8s, min odd cycle, why 9 is missed)
"""
import sys

g6_list = [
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
                idx += 1
                bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j)
                adj[j].append(i)
    return n, adj

def has_cycle_len(n, adj, target):
    for start in range(n):
        def dfs(u, vis, length):
            if length == target - 1:
                return start in adj[u]
            for w in adj[u]:
                if w > start and not (vis & (1 << w)):
                    if dfs(w, vis | (1 << w), length + 1):
                        return True
            return False
        if dfs(start, 1 << start, 0):
            return True
    return False

for g6, (u, v) in g6_list:
    n, adj = parse_g6(g6)
    c3 = has_cycle_len(n, adj, 3)
    c4 = has_cycle_len(n, adj, 4)
    c8 = has_cycle_len(n, adj, 8)
    c16 = has_cycle_len(n, adj, 16)
    print(f"{g6} e=({u},{v}): C3={c3} C4={c4} C8={c8} C16={c16}")
    # Print edges
    edges = [(i, j) for i in range(n) for j in adj[i] if i < j]
    # Check 3-edge-cuts or small cycles
    tris = []
    for a in range(n):
        for b in adj[a]:
            if b > a:
                for c in adj[b]:
                    if c > b and c in adj[a]:
                        tris.append((a, b, c))
    print(f"  triangles ({len(tris)}): {tris}")
