#!/usr/bin/env python3
"""
Backtracking test for Shape 1 (Overlapping Reconfiguration + Discrete IVT):
On Heawood - e (n=14, girth 6, bipartite), McGee - e (n=24, girth 7),
Coxeter - e (n=28, girth 7, non-Hamiltonian), and Tutte-Coxeter - e (n=30, girth 8, bipartite):

Tests whether for EVERY odd length l in [min_odd, max_odd - 2]:
  (A) Does EVERY path P of length l have a single-bridge +2 detour?
  (B) Does AT LEAST ONE path P of length l (reachable from P_min by single-bridge +2/+0 moves)
      have a single-bridge +2 detour?
  (C) What is the exact bridge span (j - i) and detour length |Q| of the +2 moves?
"""
import random
from collections import deque


def build_heawood_minus_e():
    adj = [set() for _ in range(14)]
    for i in range(14):
        adj[i].add((i + 1) % 14); adj[(i + 1) % 14].add(i)
    for i in range(0, 14, 2):
        j = (i + 5) % 14
        adj[i].add(j); adj[j].add(i)
    adj[0].remove(1); adj[1].remove(0)
    return [sorted(s) for s in adj], 0, 1


def build_mcgee_minus_e():
    # McGee graph (n=24, girth 7): 24-cycle + chords:
    # i%3==0: +12; i%3==1: +7; i%3==2: -7
    adj = [set() for _ in range(24)]
    for i in range(24):
        adj[i].add((i + 1) % 24); adj[(i + 1) % 24].add(i)
    for i in range(24):
        if i % 3 == 0:
            j = (i + 12) % 24
        elif i % 3 == 1:
            j = (i + 7) % 24
        else:
            j = (i - 7) % 24
        adj[i].add(j); adj[j].add(i)
    adj[0].remove(1); adj[1].remove(0)
    return [sorted(s) for s in adj], 0, 1


def build_coxeter_minus_e():
    adj = [set() for _ in range(28)]
    for i in range(7):
        a, b, c, d = i, 7 + i, 14 + i, 21 + i
        adj[d].update([a, b, c])
        adj[a].add(d); adj[b].add(d); adj[c].add(d)
        a2 = (i + 1) % 7
        adj[a].add(a2); adj[a2].add(a)
        b2 = 7 + (i + 2) % 7
        adj[b].add(b2); adj[b2].add(b)
        c2 = 14 + (i + 3) % 7
        adj[c].add(c2); adj[c2].add(c)
    adj[0].remove(21); adj[21].remove(0)
    return [sorted(s) for s in adj], 0, 21


def single_bridge_detours(adj, P, target_deltas=(2,)):
    """Find all single-bridge detours off path P achieving delta in target_deltas.
    Returns list of (new_P, delta, span, qlen)."""
    n = len(adj)
    L = len(P) - 1
    P_set = set(P)
    pos = {x: i for i, x in enumerate(P)}
    rem = [x for x in range(n) if x not in P_set]
    vis = set()
    results = []
    td = set(target_deltas)

    # Components of H - V(P)
    for r in rem:
        if r in vis:
            continue
        comp = []
        q = deque([r])
        vis.add(r)
        atts = set()
        while q:
            x = q.popleft()
            comp.append(x)
            for y in adj[x]:
                if y in P_set:
                    atts.add(pos[y])
                elif y not in vis:
                    vis.add(y)
                    q.append(y)
        atts = sorted(atts)
        comp_set = set(comp)
        # For each pair of attachments (i, j) with i < j, search paths of length (j - i) + delta
        for idx1 in range(len(atts)):
            for idx2 in range(idx1 + 1, len(atts)):
                i, j = atts[idx1], atts[idx2]
                span = j - i
                needed_lens = {span + d for d in td if span + d >= 2}
                if not needed_lens:
                    continue
                max_need = max(needed_lens)
                vi, vj = P[i], P[j]
                stack = [(vi, [vi], {vi})]
                while stack:
                    cur, qpath, seen = stack.pop()
                    d = len(qpath) - 1
                    if d >= max_need:
                        continue
                    for nb in adj[cur]:
                        if nb == vj and (d + 1) in needed_lens:
                            new_P = P[:i] + qpath + [vj] + P[j+1:]
                            results.append((new_P, (d + 1) - span, span, d + 1))
                            if len(results) >= 15:
                                return results
                        elif nb in comp_set and nb not in seen:
                            stack.append((nb, qpath + [nb], seen | {nb}))
    return results


def find_shortest_path(adj, u, v, parity=None):
    """BFS for shortest u-v path (or DFS for shortest path of given parity)."""
    n = len(adj)
    # Use iterative deepening DFS for exact shortest path of given parity
    for target in range(1, n):
        if parity is not None and target % 2 != parity:
            continue
        vis = [False] * n
        vis[u] = True
        path = [u]
        def dfs(cur, d):
            if d == target:
                return cur == v
            for nb in adj[cur]:
                if not vis[nb]:
                    vis[nb] = True
                    path.append(nb)
                    if dfs(nb, d + 1):
                        return True
                    path.pop()
                    vis[nb] = False
            return False
        if dfs(u, 0):
            return list(path)
    return None


def test_graph(name, adj, u, v):
    print(f"\n=== {name} (n={len(adj)}) ===", flush=True)
    for par_name, par in [("ODD", 1), ("EVEN", 0)]:
        P0 = find_shortest_path(adj, u, v, parity=par)
        if P0 is None:
            print(f"  {par_name}: no paths of this parity", flush=True)
            continue
        # BFS in reconfiguration graph using ONLY single-bridge +2 moves!
        reached = {len(P0) - 1: P0}
        queue = deque([P0])
        visited_paths = {tuple(P0)}
        step_info = {}
        while queue and len(visited_paths) < 400:
            P = queue.popleft()
            L = len(P) - 1
            detours = single_bridge_detours(adj, P, target_deltas=(2,))
            for (new_P, delta, span, qlen) in detours:
                tP = tuple(new_P)
                if tP not in visited_paths:
                    visited_paths.add(tP)
                    new_L = len(new_P) - 1
                    if new_L not in reached:
                        reached[new_L] = new_P
                        step_info[new_L] = (span, qlen)
                    queue.append(new_P)
        lens = sorted(reached.keys())
        print(f"  {par_name} (+2 single-bridge ONLY from L0={len(P0)-1}): reached {lens}", flush=True)
        if step_info:
            print(f"    (span, |Q|) per +2 step: {[(k, step_info[k]) for k in sorted(step_info)]}", flush=True)


if __name__ == "__main__":
    for name, builder in [
        ("Heawood - e", build_heawood_minus_e),
        ("McGee - e", build_mcgee_minus_e),
        ("Coxeter - e", build_coxeter_minus_e),
    ]:
        adj, u, v = builder()
        test_graph(name, adj, u, v)
