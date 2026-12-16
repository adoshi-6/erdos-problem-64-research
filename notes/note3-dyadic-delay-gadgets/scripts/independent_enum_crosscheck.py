#!/usr/bin/env python3
"""
Independent pure-Python backtracking enumerator (zero SAT, zero lex-leader clauses,
zero sequential counters) cross-checking small k-attachment cubic gadgets:
  - 2-attachment: n = 4, 6, 8 (must find 0 connected {C4, C8}-free gadgets)
  - 3-attachment: n = 5, 7, 9 (must find 0 at n = 5, >= 1 at n = 7 [H7/H7'], 0 at n = 9)
"""

from __future__ import annotations

import time
from collections import deque


def is_connected(adj: list[list[int]], n: int) -> bool:
    seen = [False] * n
    seen[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for w in adj[u]:
            if not seen[w]:
                seen[w] = True
                cnt += 1
                q.append(w)
    return cnt == n


def has_c4(adj: list[list[int]], n: int) -> bool:
    for u in range(n):
        nu = set(adj[u])
        for v in range(u + 1, n):
            common = 0
            for w in adj[v]:
                if w in nu:
                    common += 1
                    if common >= 2:
                        return True
    return False


def has_c8(adj: list[list[int]], n: int) -> bool:
    if n < 8:
        return False
    for s in range(n):
        vis = [False] * n
        vis[s] = True

        def dfs(u: int, depth: int) -> bool:
            if depth == 8:
                return s in adj[u]
            for w in adj[u]:
                if w > s and not vis[w]:
                    vis[w] = True
                    if dfs(w, depth + 1):
                        return True
                    vis[w] = False
            return False

        if dfs(s, 1):
            return True
    return False


def enumerate_gadgets(n: int, k_att: int) -> tuple[int, int]:
    """
    Exhaustively generates all connected simple graphs on {0..n-1} with
    deg(0..k_att-1) == 2, deg(k_att..n-1) == 3, and no C4.
    Returns (c4_free_count, c4_c8_free_count).
    Uses vertex-by-vertex neighbor selection with early C4 pruning (no symmetry breaking).
    """
    target_deg = [2 if i < k_att else 3 for i in range(n)]
    adj: list[list[int]] = [[] for _ in range(n)]
    c4_free = 0
    c4_c8_free = 0

    def creates_c4(u: int, v: int) -> bool:
        # Adding edge (u, v) creates a C4 iff u and v have a common path of length 2,
        # i.e., some neighbor of u is adjacent to some neighbor of v.
        for a in adj[u]:
            for b in adj[v]:
                if a != b and b in adj[a]:
                    return True
        return False

    def backtrack(v: int):
        nonlocal c4_free, c4_c8_free
        if v == n:
            if is_connected(adj, n):
                c4_free += 1
                if not has_c8(adj, n):
                    c4_c8_free += 1
            return

        need = target_deg[v] - len(adj[v])
        if need < 0:
            return
        if need == 0:
            backtrack(v + 1)
            return

        cands = [w for w in range(v + 1, n) if len(adj[w]) < target_deg[w]]
        if len(cands) < need:
            return

        def pick(idx: int, rem: int):
            if rem == 0:
                backtrack(v + 1)
                return
            if len(cands) - idx < rem:
                return
            for i in range(idx, len(cands) - rem + 1):
                w = cands[i]
                if not creates_c4(v, w):
                    adj[v].append(w)
                    adj[w].append(v)
                    pick(i + 1, rem - 1)
                    adj[v].pop()
                    adj[w].pop()

        pick(0, need)

    backtrack(0)
    return c4_free, c4_c8_free


def main():
    t0 = time.time()
    checks = [
        (2, 4, 0),
        (2, 6, 0),
        (2, 8, 0),
        (3, 5, 0),
        (3, 7, None),  # positive control: > 0 (H7 and H7')
        (3, 9, 0),
    ]
    for k_att, n, exp in checks:
        ts = time.time()
        c4f, c48f = enumerate_gadgets(n, k_att)
        dt = time.time() - ts
        if exp is None:
            assert c48f > 0, f"Expected SAT at {k_att}-att n={n}, got 0"
        else:
            assert c48f == exp, f"Mismatch at {k_att}-att n={n}: got {c48f}, expected {exp}"
        print(f"ENUM_PASS {k_att}-att n={n}: labeled_C4free={c4f:6d}, labeled_C4C8free={c48f:5d} ({dt:.2f}s)")
    print(f"\nALL INDEPENDENT ENUMERATION CROSS-CHECKS PASSED ({time.time() - t0:.2f}s).")


if __name__ == "__main__":
    main()
