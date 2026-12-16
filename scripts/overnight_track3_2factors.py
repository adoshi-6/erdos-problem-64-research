#!/usr/bin/env python3
"""
Overnight Track 3:
Perfect Matchings & 2-Factor Cycle-Length Partitions!
Enumerate all perfect matchings M of a 3-connected C4-free cubic graph G.
For each M:
  - Its complement F = G \ M is a 2-factor (disjoint union of simple cycles partitioning n).
  - Check how many 2-factors avoid ALL powers of 2!
  - Check whether the symmetric difference M1 xor M2 of TWO perfect matchings
    (a union of alternating even cycles!) ALWAYS contains a power-of-2 cycle for some pair (M1, M2)!
"""
from collections import deque
from overnight_track1_b4prime import build_blanusa1, build_flower, build_mcgee

def all_perfect_matchings(n, adj, limit=5000):
    matchings = []
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    def dfs(used_mask, chosen):
        if len(matchings) >= limit:
            return
        if used_mask == (1 << n) - 1:
            matchings.append(frozenset(chosen))
            return
        # Pick lowest unused vertex
        rem = ((1 << n) - 1) ^ used_mask
        u = (rem & -rem).bit_length() - 1
        for v in adj[u]:
            if not (used_mask & (1 << v)):
                e = (u, v) if u < v else (v, u)
                dfs(used_mask | (1 << u) | (1 << v), chosen + [e])
    dfs(0, [])
    return matchings

def cycle_lengths_of_2factor(n, adj, M):
    vis = [False] * n
    lens = []
    for s in range(n):
        if vis[s]: continue
        cnt = 0
        u = s
        prev = -1
        while True:
            vis[u] = True
            cnt += 1
            nxt = None
            for w in adj[u]:
                e = (u, w) if u < w else (w, u)
                if e not in M and w != prev:
                    nxt = w; break
            if nxt is None or nxt == s:
                break
            prev, u = u, nxt
        lens.append(cnt)
    return tuple(sorted(lens))

def xor_cycle_lengths(M1, M2):
    xor = M1 ^ M2
    if not xor: return ()
    adj = {}
    for a, b in xor:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    vis = set()
    lens = []
    for s in adj:
        if s in vis: continue
        cnt = 0
        q = deque([s]); vis.add(s)
        while q:
            u = q.popleft(); cnt += 1
            for w in adj[u]:
                if w not in vis: vis.add(w); q.append(w)
        lens.append(cnt)
    return tuple(sorted(lens))

def analyze_2factors(name, n, adj):
    ms = all_perfect_matchings(n, adj, limit=2000)
    parts = set()
    pow2_free_2f = 0
    for M in ms:
        p = cycle_lengths_of_2factor(n, adj, M)
        parts.add(p)
        if not any(x >= 4 and (x & (x - 1)) == 0 for x in p):
            pow2_free_2f += 1
    # Check M1 xor M2
    xor_lens = set()
    cap = min(len(ms), 200)
    for i in range(cap):
        for j in range(i + 1, cap):
            for L in xor_cycle_lengths(ms[i], ms[j]):
                xor_lens.add(L)
    xor_pow2 = [x for x in sorted(xor_lens) if x >= 4 and (x & (x - 1)) == 0]
    print(f"[Track 3] {name:14s} (n={n:2d}): #PM={len(ms):4d}, pow2_free_2factors={pow2_free_2f:4d}/{len(ms)}, distinct_parts={len(parts)}, M1^M2_pow2={xor_pow2}, M1^M2_lens={sorted(xor_lens)}", flush=True)

if __name__ == "__main__":
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    adj_p = [[] for _ in range(10)]
    for a, b in pet_edges: adj_p[a].append(b); adj_p[b].append(a)
    analyze_2factors("Petersen", 10, adj_p)
    for name, fn in [("Blanusa-1", build_blanusa1), ("Flower J_5", lambda: build_flower(5)), ("McGee", build_mcgee)]:
        n, adj = fn()
        analyze_2factors(name, n, adj)
