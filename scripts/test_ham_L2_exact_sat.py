#!/usr/bin/env python3
"""
Exact SAT + lazy blocking test:
Can a C4-free perfect matching M on P* = (0, 1, ..., n-1)
avoid ALL u-v simple paths of length L-2 = n-3 (with u=0, v=n-1)?
Also check the minimum number of chords needed to achieve L-2 across models!
"""
import sys
from pysat.solvers import Cadical195

def find_uv_path_len(n, adj, u, v, target_len):
    """Find a u-v simple path of exact length target_len in adj, returning list of vertices or None."""
    # Backtracking with remaining-distance/size pruning
    path = [u]
    vis = 1 << u
    def dfs(curr, length):
        if length == target_len - 1:
            if v in adj[curr]:
                return path + [v]
            return None
        rem = target_len - length
        # Quick check: enough unvisited vertices?
        for w in adj[curr]:
            if w != v and not (vis & (1 << w)):
                path.append(w)
                res = dfs_inner(w, vis | (1 << w), length + 1)
                path.pop()
                if res is not None:
                    return res
        return None

    def dfs_inner(curr, vis_mask, length):
        if length == target_len - 1:
            if v in adj[curr]:
                return list(path) + [v]
            return None
        for w in adj[curr]:
            if w != v and not (vis_mask & (1 << w)):
                path.append(w)
                res = dfs_inner(w, vis_mask | (1 << w), length + 1)
                path.pop()
                if res is not None:
                    return res
        return None

    return dfs_inner(u, vis, 0)

def test_exact_L2(n, max_iters=20000):
    pairs = []
    idx = {}
    for i in range(n):
        for j in range(i + 2, n):
            if j - i == 3:
                continue
            if i == 0 and j == n - 1:
                continue
            idx[(i, j)] = len(pairs) + 1
            pairs.append((i, j))

    s = Cadical195()
    for v in range(n):
        inc = [idx[(min(v, u), max(v, u))] for u in range(n) if (min(v, u), max(v, u)) in idx]
        s.add_clause(inc)
        for a in range(len(inc)):
            for b in range(a + 1, len(inc)):
                s.add_clause([-inc[a], -inc[b]])

    # C4-free
    for (i, j), v1 in idx.items():
        if (i + 1, j + 1) in idx:
            s.add_clause([-v1, -idx[(i + 1, j + 1)]])
        if (i + 1, j - 1) in idx:
            s.add_clause([-v1, -idx[(i + 1, j - 1)]])

    # Pre-block 2-chord L-2 paths to speed up
    sp2 = [idx[(i, i + 2)] for i in range(n - 2) if (i, i + 2) in idx]
    for a in range(len(sp2)):
        for b in range(a + 1, len(sp2)):
            s.add_clause([-sp2[a], -sp2[b]])
    for (a, c), v1 in idx.items():
        for d1 in (1, 2, 3):
            d2 = 4 - d1
            b = a + d1
            d = c + d2
            if b < c and d < n and (b, d) in idx:
                s.add_clause([-v1, -idx[(b, d)]])

    target = n - 3
    max_chords_needed = 0
    iters = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (max_chords_blocked={max_chords_needed})"
        m = set(x for x in s.get_model() if x > 0)
        chords = [pairs[x - 1] for x in m]
        adj = [[] for _ in range(n)]
        for i in range(n - 1):
            adj[i].append(i + 1); adj[i + 1].append(i)
        for a, b in chords:
            adj[a].append(b); adj[b].append(a)
        p = find_uv_path_len(n, adj, 0, n - 1, target)
        if p is None:
            s.delete()
            return True, f"SAT! chords={chords}"
        # Block the chords used by p
        used_chords = []
        for i in range(len(p) - 1):
            a, b = min(p[i], p[i + 1]), max(p[i], p[i + 1])
            if b - a > 1:
                used_chords.append(idx[(a, b)])
        if len(used_chords) > max_chords_needed:
            max_chords_needed = len(used_chords)
        s.add_clause([-x for x in used_chords])
    s.delete()
    return None, f"TIMEOUT at {iters} iters (max_chords_blocked={max_chords_needed})"

if __name__ == "__main__":
    for n in [12, 14, 16, 18]:
        res, info = test_exact_L2(n, max_iters=5000)
        print(f"n={n:2d}: {info}", flush=True)
