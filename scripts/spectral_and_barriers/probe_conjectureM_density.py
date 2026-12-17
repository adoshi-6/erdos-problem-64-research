#!/usr/bin/env python3
"""
Gap 1 / Conjecture M Density Probe:
Search for high-density 2-degenerate power-of-2-free ({C4, C8, C16, C32, C64}-free) graphs
on n = 18..50 vertices via randomized greedy 2-degenerate growth + restarts!
Recall:
  - Previous best block in Note 2: B_18 (n=18, m=27, m/(n-1) = 27/17 = 1.5882, m/n = 1.5000).
  - Wait: a 2-degenerate graph on n vertices has at most 2n - 3 edges (density m/n < 2).
  - Track 3 LP proved: beating |L|/n > 2/3 in Gap 1 is equivalent to sup(m/n) < 2 for 2-deg pow2-free!
Let's test how high m/n (and m/(n-1)) can climb at n = 18..50!
"""
import random
import time

POW2 = {4, 8, 16, 32, 64}

def has_pow2_path_between(adj, u, v, max_len=62):
    # Check if there is any simple u-v path of length in {2, 6, 14, 30, 62}
    # Fast BFS/DFS with distance pruning
    n = len(adj)
    # Quick BFS from v for distance pruning
    dist = [-1] * n
    dist[v] = 0
    q = [v]; qi = 0
    while qi < len(q):
        x = q[qi]; qi += 1
        for y in adj[x]:
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                q.append(y)
    if dist[u] == -1:
        return False
    targets = [t for t in (2, 6, 14, 30, 62) if dist[u] <= t <= max_len]
    if not targets:
        return False
    # Check targets in increasing order (2 and 6 are instant!)
    for t in targets:
        if t == 2:
            # Common neighbor check
            if adj[u] & adj[v]:
                return True
            continue
        # Bounded DFS for length t
        nodes = 0
        found = False
        def dfs(cur, rem, vis):
            nonlocal nodes, found
            if found: return
            nodes += 1
            if nodes > 25000:
                # Conservative: if budget exceeded, assume unsafe? No, only small n<=45 here!
                return
            if rem == 1:
                if v in adj[cur]:
                    found = True
                return
            for nxt in adj[cur]:
                if nxt != v and not (vis & (1 << nxt)):
                    if dist[nxt] != -1 and dist[nxt] <= rem - 1:
                        dfs(nxt, rem - 1, vis | (1 << nxt))
                        if found or nodes > 25000:
                            return
        dfs(u, t, 1 << u)
        if found or nodes > 25000:
            return True
    return False

def exact_has_pow2_cycle(adj):
    n = len(adj)
    for target in (4, 8, 16, 32):
        if target > n: break
        if target <= 16:
            for s in range(n):
                st = [(s, 1, 1 << s)]
                while st:
                    u, d, vis = st.pop()
                    if d == target:
                        if s in adj[u]: return target
                        continue
                    for v in adj[u]:
                        if v > s and not (vis & (1 << v)):
                            st.append((v, d + 1, vis | (1 << v)))
        else:
            # MitM for 32
            for s in range(n - 31):
                by_e = {}
                st = [(s, 0, 1 << s)]
                while st:
                    u, d, vis = st.pop()
                    if d == 16:
                        by_e.setdefault(u, []).append(vis)
                        continue
                    for v in adj[u]:
                        if v > s and not (vis & (1 << v)):
                            st.append((v, d + 1, vis | (1 << v)))
                for e, ms in by_e.items():
                    if len(ms) < 2: continue
                    sh = (1 << s) | (1 << e)
                    for i in range(len(ms)):
                        m1 = ms[i]
                        for j in range(i + 1, len(ms)):
                            if (m1 & ms[j]) == sh:
                                return 32
    return None

def grow_2deg(target_n, seed=0):
    rng = random.Random(seed)
    # Start with C_5 (n=5, m=5)
    adj = [{1, 4}, {0, 2}, {1, 3}, {2, 4}, {3, 0}]
    edges = 5
    while len(adj) < target_n:
        cur_n = len(adj)
        pairs = [(i, j) for i in range(cur_n) for j in range(i + 1, cur_n)]
        rng.shuffle(pairs)
        added = False
        # 1. Try degree-2 addition (adds +1 vertex, +2 edges -> density +2.0!)
        for u, v in pairs[:250]:
            if not has_pow2_path_between(adj, u, v, max_len=cur_n):
                new_id = cur_n
                adj.append({u, v})
                adj[u].add(new_id)
                adj[v].add(new_id)
                edges += 2
                added = True
                break
        if added:
            continue
        # 2. Try length-3 ear (adds +2 vertices, +3 edges -> density +1.5) if room
        if cur_n + 2 <= target_n:
            for u, v in pairs[:150]:
                # Length-3 ear creates cycles 3 + s -> need s not in {1, 5, 13, 29, 61}
                # Check via quick temporary addition? Actually just add a pendant vertex (deg 1) to a random vertex!
                pass
        # Fallback: add a degree-1 pendant vertex to a random vertex (creates 0 cycles, opens new distant pairs!)
        u = rng.randrange(cur_n)
        new_id = cur_n
        adj.append({u})
        adj[u].add(new_id)
        edges += 1
    return len(adj), edges, adj

for n_tgt in (18, 24, 30, 36, 42, 54):
    br = 0.0
    bi = None
    for seed in range(25):
        nn, mm, adj = grow_2deg(n_tgt, seed=seed + n_tgt * 100)
        if nn == n_tgt:
            if nn <= 24 and exact_has_pow2_cycle(adj) is not None:
                continue
            r = mm / (nn - 1)
            if r > br:
                br = r
                bi = (nn, mm, round(mm / nn, 4), round(r, 4))
    print(f"target_n={n_tgt:2d}: best (n, m, m/n, m/(n-1)) = {bi}", flush=True)
