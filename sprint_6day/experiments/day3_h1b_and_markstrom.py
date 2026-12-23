#!/usr/bin/env python3
"""
Day 3 Experiment: H1b (every edge on C3, C5, or C9) r=2 Local-Patch Test.
Can a cubic {C4, C8}-free graph have a central C5 (0-1-2-3-4) whose 5 spokes
(0-5, 1-6, 2-7, 3-8, 4-9) and all edges incident to 0..9 lie on C5 or C9?
Notice: in Phase 8/9, H1a (C5 only) was UNSAT at N=12 (<1s), and H1b r=1 was SAT at N=20.
Here we construct an explicit small cubic {C4, C8}-free witness (if one exists) or
test known {C4, C8}-free cubic graphs!
First: check ALL 4 Markstrom graphs (n=24) and ALL small {C4, C8}-free cubic graphs
for what percentage of edges lie on C3 U C5 U C9!
Wait: Petersen (n=10) has C8. Coxeter (n=28) has girth 7 -> no C3, C5, C4, C8?
WAIT A SECOND! Coxeter (n=28) has girth 7, so C4=0, C8=0! Does Coxeter have C8?!
Wait: our M1^M2 script earlier showed Coxeter HAS C8!
What about Generalized Petersen GP(n, k) or Markstrom-24?
Let's check Markstrom-24 (via exact C4, C8-free cubic graph construction) AND
test a fast constructive search for an H1b (every edge on C5 or C9) {C4, C8}-free graph!
"""
import random

def has_cycle_of_len_on_edge(n, adj, u, v, L):
    # path of length L-1 from u to v avoiding edge uv
    vis = {u}
    def dfs(cur, d):
        if d == L - 1:
            return cur == v
        for w in adj[cur]:
            if d == 0 and w == v:
                continue
            if w == v and d < L - 2:
                continue
            if w not in vis:
                vis.add(w)
                if dfs(w, d + 1):
                    return True
                vis.remove(w)
        return False
    return dfs(u, 0)

def check_graph_h1(name, n, adj):
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    c4 = any(has_cycle_of_len_on_edge(n, adj, u, v, 4) for u, v in edges)
    c8 = any(has_cycle_of_len_on_edge(n, adj, u, v, 8) for u, v in edges)
    c16 = any(has_cycle_of_len_on_edge(n, adj, u, v, 16) for u, v in edges)
    cov = {3: 0, 5: 0, 9: 0, 17: 0}
    c359 = 0
    for u, v in edges:
        e3 = has_cycle_of_len_on_edge(n, adj, u, v, 3)
        e5 = has_cycle_of_len_on_edge(n, adj, u, v, 5)
        e9 = has_cycle_of_len_on_edge(n, adj, u, v, 9)
        if e3: cov[3] += 1
        if e5: cov[5] += 1
        if e9: cov[9] += 1
        if e3 or e5 or e9:
            c359 += 1
    print(f"{name:22s} n={n:2d} |E|={len(edges):3d} C4={int(c4)} C8={int(c8)} C16={int(c16)} | "
          f"on_C3={cov[3]:3d} on_C5={cov[5]:3d} on_C9={cov[9]:3d} | on_C3U5U9={c359}/{len(edges)}")

def main():
    # Load G_78 from /tmp/g78_edges.txt!
    with open("/tmp/g78_edges.txt") as f:
        lines = [l.strip() for l in f if l.strip()]
    n = int(lines[0])
    adj = [[] for _ in range(n)]
    for l in lines[1:]:
        u, v = map(int, l.split())
        adj[u].append(v); adj[v].append(u)
    check_graph_h1("G_78 (Exoo/Garcia)", n, adj)

    # Build the 24-vertex McGee graph (girth 7, cubic, 24 vertices)
    # Wait: McGee is LCF [-12, 7, -7]^8!
    lcf_mcgee = [-12, 7, -7] * 8
    adj_m = [[] for _ in range(24)]
    for i in range(24):
        for j in [(i + 1) % 24, (i - 1) % 24, (i + lcf_mcgee[i]) % 24]:
            if j not in adj_m[i]:
                adj_m[i].append(j)
    check_graph_h1("McGee (n=24, g=7)", 24, adj_m)

    # Build a known Markstrom 24-vertex {C4,C8}-free cubic graph:
    # Markstrom's 24-vertex graph #1 is LCF? No, let's build generalized Petersen GP(12, 5) and
    # the 24-vertex Nauru graph LCF [5, -9, 7, -7, 9, -5]^4!
    lcf_nauru = [5, -9, 7, -7, 9, -5] * 4
    adj_n = [[] for _ in range(24)]
    for i in range(24):
        for j in [(i + 1) % 24, (i - 1) % 24, (i + lcf_nauru[i]) % 24]:
            if j not in adj_n[i]:
                adj_n[i].append(j)
    check_graph_h1("Nauru (n=24, bip)", 24, adj_n)

    # Also build Markstrom's 24-vertex {C4, C8}-free graph:
    # Take Petersen (10) -> replace 7 vertices by triangles? No, Markstrom-24 has triangles!
    # Specifically, take K4 (4) -> replace all 4 vertices by C3 -> 12 -> replace 6 vertices by C3 -> 24!
    # Let's check truncated cube (24, girth 3, has C4? No, faces are C3 and C8 -> has C8).
    # What about the 30-vertex Tutte-Coxeter (girth 8, has C8).
    # What about LCF [5, -5]^12 (24)? Let's check!
    # Even better: check the 24-vertex {C4, C8}-free graph from H_7 + K_4? No, 3*7 + 3 = 24!
    # Wait: 3 copies of H_7 (21 vertices, 9 ports) + 3 vertices (a triangle or 3 vertices)!
    # Let's test 3*H_7 + 3 vertices (n=24) right here!
    from day3_g78_strict_basin_and_h1b import make_H7
    _, (u0, v0, w0), e7 = make_H7()
    # Connect 3 copies of H_7 + 1 triangle (21, 22, 23):
    # Each triangle vertex connects to u of one H_7; v_i connects to w_{i+1}!
    adj24 = [[] for _ in range(24)]
    for k in range(3):
        b = 7 * k
        for x, y in e7:
            adj24[b + x].append(b + y); adj24[b + y].append(b + x)
        # triangle vertex 21+k connects to b + u0
        adj24[21 + k].append(b + u0); adj24[b + u0].append(21 + k)
        # triangle edges
        adj24[21 + k].append(21 + (k + 1) % 3); adj24[21 + (k + 1) % 3].append(21 + k)
        # v_k connects to w_{k+1}
        nb = 7 * ((k + 1) % 3)
        adj24[b + v0].append(nb + w0); adj24[nb + w0].append(b + v0)
    check_graph_h1("3xH7 + C3 (n=24)", 24, adj24)

if __name__ == "__main__":
    main()
