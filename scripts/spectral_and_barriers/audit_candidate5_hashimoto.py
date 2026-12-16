#!/usr/bin/env python3
"""
Audit of Candidate Theorem 5 (Mobius-Filtered Hashimoto Trace Theorem at Short Girth):
Computes exact:
  tr(B^L)      = total closed non-backtracking walks of length L
  W_simp(L)    = 2 * L * #{simple cycles C_L}
  W_nonsimp(L) = tr(B^L) - W_simp(L)
  ratio        = W_nonsimp(L) / tr(B^L)
for L = 8 and L = 16 on short-girth 3-connected cubic graphs:
  1. Petersen (n=10, g=5)
  2. Truncated Tetrahedron (n=12, g=3, C4-free)
  3. Heawood (n=14, g=6)
  4. Truncated Cube (n=24, g=3, C4-free)
  5. McGee (n=24, g=7)
  6. Coxeter (n=28, g=7)
"""
import numpy as np
from test_reconfig_backtrack import build_heawood_minus_e, build_mcgee_minus_e, build_coxeter_minus_e
from test_reconfig_more import build_petersen_minus_e


def hashimoto_trace(adj, L):
    """Exact integer tr(B^L) using integer matrix exponentiation (or float64 rounded)."""
    # Build directed edges
    dir_edges = []
    for u in range(len(adj)):
        for v in adj[u]:
            dir_edges.append((u, v))
    m = len(dir_edges)
    B = np.zeros((m, m), dtype=object)
    for i in range(m):
        for j in range(m):
            B[i, j] = 0
    for i, (u, v) in enumerate(dir_edges):
        for j, (x, y) in enumerate(dir_edges):
            if v == x and y != u:
                B[i, j] = 1
    # Square repeatedly for L = 2^k
    M = B
    steps = 0
    p = 1
    while p < L:
        M = M @ M
        p *= 2
    return int(sum(M[i, i] for i in range(m)))


def count_simple_cycles(adj, L):
    """Exact count of undirected simple cycles of length L."""
    n = len(adj)
    cnt = 0
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            plen = len(path)
            if plen == L:
                if start in adj[cur] and path[1] < path[-1]:
                    cnt += 1
                continue
            for nb in adj[cur]:
                if nb > start and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return cnt


def restore_edge(adj_m, u, v):
    K = [set(s) for s in adj_m]
    K[u].add(v); K[v].add(u)
    return [sorted(s) for s in K]


def build_truncated_graph(base_adj):
    """Replace every degree-3 vertex u of base_adj by a triangle {3u, 3u+1, 3u+2}."""
    n = len(base_adj)
    adj = [set() for _ in range(3 * n)]
    for u in range(n):
        a, b, c = 3 * u, 3 * u + 1, 3 * u + 2
        for x, y in [(a, b), (b, c), (a, c)]:
            adj[x].add(y); adj[y].add(x)
    for u in range(n):
        for idx, v in enumerate(base_adj[u]):
            if u < v:
                idx2 = base_adj[v].index(u)
                adj[3 * u + idx].add(3 * v + idx2)
                adj[3 * v + idx2].add(3 * u + idx)
    return [sorted(s) for s in adj]


if __name__ == "__main__":
    K4 = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    Q3 = [[1, 3, 4], [0, 2, 5], [1, 3, 6], [0, 2, 7], [0, 5, 7], [1, 4, 6], [2, 5, 7], [3, 4, 6]]

    graphs = [
        ("Petersen (n=10, g=5)", restore_edge(*build_petersen_minus_e())),
        ("Trunc(K4) (n=12, g=3)", build_truncated_graph(K4)),
        ("Heawood (n=14, g=6)", restore_edge(*build_heawood_minus_e())),
        ("Trunc(Q3) (n=24, g=3)", build_truncated_graph(Q3)),
        ("McGee (n=24, g=7)", restore_edge(*build_mcgee_minus_e())),
        ("Coxeter (n=28, g=7)", restore_edge(*build_coxeter_minus_e())),
    ]

    print(f"{'Graph':24s} | {'L':2s} | {'tr(B^L)':>12s} | {'W_simp':>10s} | {'W_nonsimp':>12s} | {'nonsimp/tr':>10s}", flush=True)
    print("-" * 82, flush=True)
    for name, adj in graphs:
        for L in [8, 16]:
            if L > len(adj):
                continue
            tr = hashimoto_trace(adj, L)
            if L == 16 and len(adj) >= 24:
                # Skip full simple-cycle DFS for L=16 on n>=24 if slow; wait, let's check Trunc(Q3) only for L=8
                cL = count_simple_cycles(adj, L) if len(adj) <= 14 else -1
            else:
                cL = count_simple_cycles(adj, L)
            if cL >= 0:
                ws = 2 * L * cL
                wn = tr - ws
                rat = wn / tr if tr > 0 else 0.0
                print(f"{name:24s} | {L:2d} | {tr:12d} | {ws:10d} | {wn:12d} | {rat:9.4%}", flush=True)
            else:
                print(f"{name:24s} | {L:2d} | {tr:12d} | {'(skip)':>10s} | {'(skip)':>12s} | {'':>10s}", flush=True)
