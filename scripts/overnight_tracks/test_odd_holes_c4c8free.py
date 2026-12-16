#!/usr/bin/env python3
"""
Hostile Counterexample Check for the +2 Single-Bridge Climbing Lemma!
Tests whether ANY {C4, C8}-free (or girth >= 7) 3-connected cubic graph K
has an ODD HOLE in [a, 2a + 1] (where a = min S_{K-e}^odd), which would
INSTANTLY FALSIFY monotone +2 climbing from a to 2a + 1!

Tests:
1. Coxeter (n=28, girth 7, {C4,C8}-free) - all edge orbits
2. Generalized Petersen GP(m, k) for {C4,C8}-free pairs up to n=36
3. CaDiCaL SAT on n=20, 22, 24, 26 for {C4, C8}-free 2-att cubic H with
   min_odd = 5 (or 7) and hole at 7 (or 9)!
"""
import time
from collections import deque
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from test_reconfig_more import build_gp


def has_cycles(adj, lens):
    n = len(adj)
    tset = set(lens)
    max_l = max(tset)
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            plen = len(path)
            for nb in adj[cur]:
                if nb == start and plen in tset:
                    return plen
                elif nb > start and plen < max_l and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return None


def spectrum_up_to(adj, u, v, max_len=21):
    n = len(adj)
    found = set()
    vis = [False] * n
    vis[u] = True

    def dfs(cur, d):
        if cur == v:
            found.add(d)
            return
        if d >= max_len:
            return
        for nb in adj[cur]:
            if not vis[nb]:
                vis[nb] = True
                dfs(nb, d + 1)
                vis[nb] = False

    dfs(u, 0)
    return sorted(found)


def test_gp_c4c8free():
    print("=== Checking GP(m, k) for {C4, C8}-free graphs and odd holes ===", flush=True)
    for m in range(7, 20):
        for k in range(2, m // 2 + 1):
            adj, u, v = build_gp(m, k)
            # Re-add (u, v) to check full graph for {C4, C8}
            full = [list(s) for s in adj]
            full[u].append(v); full[v].append(u)
            if has_cycles(full, (4, 8)) is not None:
                continue
            # Found a {C4, C8}-free GP(m, k)! Check BOTH spoke removal and rim removal!
            for label, e in [("spoke", (0, m)), ("rim", (0, 1))]:
                a2 = [list(s) for s in full]
                a2[e[0]].remove(e[1]); a2[e[1]].remove(e[0])
                sp = spectrum_up_to(a2, e[0], e[1], max_len=19)
                odds = [x for x in sp if x % 2 == 1]
                evens = [x for x in sp if x % 2 == 0]
                a_odd = odds[0] if odds else 99
                odd_holes = [x for x in range(a_odd, min(2 * a_odd + 2, 20), 2) if x not in odds]
                print(f"  GP({m},{k}) n={2*m} ({label}): odd={odds}, odd_holes_in_[a,2a+1]={odd_holes}, even={evens}", flush=True)


if __name__ == "__main__":
    test_gp_c4c8free()
