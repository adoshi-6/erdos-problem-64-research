#!/usr/bin/env python3
"""
Test monotone +2 single-bridge climbing on:
1. Tutte-Coxeter (30 vertices, girth 8, bipartite) - e
2. Generalized Petersen GP(11, 2) (22 vertices) - e
3. M14 (n=14, C4-free with hole at 7) - inspect WHY P_5 is stuck!
"""
from collections import deque
from test_reconfig_backtrack import single_bridge_detours, find_shortest_path, test_graph


def build_tutte_coxeter_minus_e():
    """Tutte-Coxeter (Levi graph of Cremona-Richmond / generalized quadrangle W(2), n=30, girth 8).
    Standard LCF notation: [-13, -9, 7, -7, 9, 13]^5"""
    lcf = [-13, -9, 7, -7, 9, 13] * 5
    n = 30
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n); adj[(i + 1) % n].add(i)
        j = (i + lcf[i]) % n
        adj[i].add(j); adj[j].add(i)
    adj[0].remove(1); adj[1].remove(0)
    return [sorted(s) for s in adj], 0, 1


def build_gp(m, k):
    """Generalized Petersen graph GP(m, k) on 2m vertices minus spoke (0, m)."""
    n = 2 * m
    adj = [set() for _ in range(n)]
    for i in range(m):
        adj[i].add((i + 1) % m); adj[(i + 1) % m].add(i)
        adj[m + i].add(m + (i + k) % m); adj[m + (i + k) % m].add(m + i)
        adj[i].add(m + i); adj[m + i].add(i)
    adj[0].remove(m); adj[m].remove(0)
    return [sorted(s) for s in adj], 0, m


def build_petersen_minus_e():
    return build_gp(5, 2)


if __name__ == "__main__":
    for name, (adj, u, v) in [
        ("Petersen - e (n=10)", build_petersen_minus_e()),
        ("GP(11, 3) - e (n=22)", build_gp(11, 3)),
        ("Tutte-Coxeter - e (n=30, girth 8)", build_tutte_coxeter_minus_e()),
    ]:
        test_graph(name, adj, u, v)
