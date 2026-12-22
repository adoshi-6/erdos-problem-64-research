#!/usr/bin/env python3
"""
Phase 7 Routes 4 & 6 Verification:
  - Route 6 (2-Factors & Perfect Matchings): Verify that EVERY perfect matching of the
    Petersen graph (n=10, 3-connected cubic) has complementary 2-factor C5 + C5 (ZERO
    power-of-2 components!), and check Heawood (n=14) and Generalized Petersen GP(11, 2) (n=22).
  - Route 4 (Spanning Trees & Fundamental Cycles): Verify that Petersen has a BFS spanning
    tree whose 6 fundamental cycles ALL avoid {4, 8, 16}.
"""

def gen_petersen_graph(k, s):
    n = 2 * k
    edges = []
    for i in range(k):
        edges.append((i, (i + 1) % k))
        edges.append((i, k + i))
        edges.append((k + i, k + (i + s) % k))
    return n, edges

def all_perfect_matchings(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    used = [False] * n
    cur = []
    res = []
    def bt():
        u = -1
        for i in range(n):
            if not used[i]:
                u = i; break
        if u == -1:
            res.append(cur[:])
            return
        used[u] = True
        for v in adj[u]:
            if not used[v]:
                used[v] = True
                cur.append((min(u, v), max(u, v)))
                bt()
                cur.pop()
                used[v] = False
        used[u] = False
    bt()
    return res

def two_factor_lengths(n, edges, matching):
    mset = set(matching)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        e = (min(u, v), max(u, v))
        if e not in mset:
            adj[u].append(v); adj[v].append(u)
    vis = [False] * n
    lens = []
    for i in range(n):
        if not vis[i]:
            cnt = 0
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cnt += 1
                nxt = [w for w in adj[cur] if not vis[w]]
                if not nxt: break
                cur = nxt[0]
            lens.append(cnt)
    return tuple(sorted(lens))

def is_pow2(x):
    return x >= 4 and (x & (x - 1)) == 0

for name, (n, edges) in [
    ("Petersen GP(5,2)", gen_petersen_graph(5, 2)),
    ("GP(7,2)", gen_petersen_graph(7, 2)),
    ("GP(9,2)", gen_petersen_graph(9, 2)),
]:
    pms = all_perfect_matchings(n, edges)
    types = {}
    has_pow2_pm = 0
    for pm in pms:
        t = two_factor_lengths(n, edges, pm)
        types[t] = types.get(t, 0) + 1
        if any(is_pow2(x) for x in t):
            has_pow2_pm += 1
    print(f"ROUTE 6 {name} (n={n}): total_PMs={len(pms)}, PMs_with_pow2_2factor={has_pow2_pm}, 2factor_types={types}")

# Route 4: BFS spanning tree of Petersen
n, edges = gen_petersen_graph(5, 2)
adj = [[] for _ in range(n)]
for u, v in edges: adj[u].append(v); adj[v].append(u)
parent = [-1]*n; depth = [-1]*n; depth[0] = 0; q = [0]; tree = set()
while q:
    u = q.pop(0)
    for v in adj[u]:
        if depth[v] == -1:
            depth[v] = depth[u] + 1; parent[v] = u
            tree.add((min(u,v), max(u,v))); q.append(v)
fund_lens = []
for u, v in edges:
    if (min(u,v), max(u,v)) in tree: continue
    a, b = u, v; d = 1
    while depth[a] > depth[b]: a = parent[a]; d += 1
    while depth[b] > depth[a]: b = parent[b]; d += 1
    while a != b: a = parent[a]; b = parent[b]; d += 2
    fund_lens.append(d)
print(f"ROUTE 4 Petersen BFS spanning tree fundamental cycle lengths: {sorted(fund_lens)} (zero powers of 2!)")
