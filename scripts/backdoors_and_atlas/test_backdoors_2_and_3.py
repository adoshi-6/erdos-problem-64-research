#!/usr/bin/env python3
"""
Hostile stress-test of Backdoor 2 (Spanning-Tree Metric: dist_T(u,v) = 2^k - 1)
and Backdoor 3 (Branching DFS / Tremaux Tree Ancestor-Height: depth(u) - depth(v) = 2^k - 1).

Tests:
  1. BFS trees (from every root r, and randomized neighbor orderings)
  2. Branching DFS trees (from every root r, and 200 randomized DFS traversals)
     -> Checks BOTH whether ANY back-edge has depth(u)-depth(v) = 2^k - 1
     -> AND whether a DFS tree can avoid ALL 2^k - 1 back-edges!
  3. Random spanning trees (200 random Kruskal spanning trees)
Across:
  Petersen (10), Heawood (14), M14_outlier (14), Blanusa-1 (18),
  Flower J_5 (20), McGee (24), Coxeter (28), Flower J_7 (28),
  and genuine {C4, C8, C16}-free Frobenius Cayley graph F(19, 6) (n=114)!
"""
import random
from collections import deque
from overnight_track1_b4prime import build_blanusa1, build_flower, build_mcgee, build_coxeter

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j); adj[j].append(i)
    return n, adj

def build_f19_6():
    # Genuine {C4, C8, C16}-free Frobenius cubic Cayley graph F(19, 6), n=114
    p, d = 19, 6
    # Primitive 6th root mod 19: 8^1=8, 8^2=7, 8^3=18=-1, 8^6=1
    r = 8
    r_pows = [pow(r, y, p) for y in range(d)]
    n = p * d
    def mul(g1, g2): return ((g1[0] + r_pows[g1[1]] * g2[0]) % p, (g1[1] + g2[1]) % d)
    a = (1, 3)
    b = (1, 1)
    binv = ((-r_pows[5] * 1) % p, 5)
    idx = {(x, y): x * d + y for x in range(p) for y in range(d)}
    adj = [[] for _ in range(n)]
    for x in range(p):
        for y in range(d):
            u = idx[(x, y)]
            for g in (a, b, binv):
                adj[u].append(idx[mul((x, y), g)])
    return n, adj

def is_pow2(L):
    return L >= 4 and (L & (L - 1)) == 0

def tree_hits_pow2(n, adj, parent, depth):
    """Check if any non-tree edge (u, v) gives fundamental cycle length dist_T(u, v) + 1 = 2^k."""
    for u in range(n):
        for v in adj[u]:
            if u < v and parent[u] != v and parent[v] != u:
                # Compute LCA distance
                a, b = u, v
                dist = 0
                while depth[a] > depth[b]: a = parent[a]; dist += 1
                while depth[b] > depth[a]: b = parent[b]; dist += 1
                while a != b: a = parent[a]; b = parent[b]; dist += 2
                if is_pow2(dist + 1):
                    return True, dist + 1
    return False, None

def test_graph_trees(name, n, adj, trials=200):
    rng = random.Random(42)

    # 1. BFS trees (trials random roots + neighbor shuffles)
    bfs_hits = 0
    for t in range(trials):
        root = t % n
        parent = [-1] * n
        depth = [-1] * n
        depth[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            nbs = list(adj[u])
            rng.shuffle(nbs)
            for w in nbs:
                if depth[w] == -1:
                    depth[w] = depth[u] + 1
                    parent[w] = u
                    q.append(w)
        ok, _ = tree_hits_pow2(n, adj, parent, depth)
        if ok: bfs_hits += 1

    # 2. Branching DFS (Tremaux) trees (Backdoor 3!)
    dfs_hits = 0
    dfs_branch_hits = 0
    dfs_branch_total = 0
    for t in range(trials):
        root = t % n
        parent = [-1] * n
        depth = [-1] * n
        children_cnt = [0] * n
        # Iterative DFS
        vis = [False] * n
        stack = [(root, -1, 0)]
        while stack:
            u, p, d = stack.pop()
            if vis[u]: continue
            vis[u] = True
            parent[u] = p
            depth[u] = d
            if p != -1: children_cnt[p] += 1
            nbs = list(adj[u])
            rng.shuffle(nbs)
            for w in nbs:
                if not vis[w]:
                    stack.append((w, u, d + 1))
        ok, _ = tree_hits_pow2(n, adj, parent, depth)
        if ok: dfs_hits += 1
        # Check strictly branching DFS trees (at least 3 leaves)
        leaves = sum(1 for i in range(n) if i != root and children_cnt[i] == 0)
        if leaves >= 3:
            dfs_branch_total += 1
            if ok: dfs_branch_hits += 1

    # 3. Random Kruskal spanning trees
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    rand_hits = 0
    for t in range(trials):
        rng.shuffle(edges)
        uf = list(range(n))
        def find(x):
            while uf[x] != x: uf[x] = uf[uf[x]]; x = uf[x]
            return x
        tadj = [[] for _ in range(n)]
        for u, v in edges:
            ru, rv = find(u), find(v)
            if ru != rv:
                uf[ru] = rv
                tadj[u].append(v); tadj[v].append(u)
        # Root at 0
        parent = [-1] * n; depth = [-1] * n
        depth[0] = 0; q = deque([0])
        while q:
            u = q.popleft()
            for w in tadj[u]:
                if depth[w] == -1:
                    depth[w] = depth[u] + 1; parent[w] = u; q.append(w)
        ok, _ = tree_hits_pow2(n, adj, parent, depth)
        if ok: rand_hits += 1

    print(f"{name:16s} (n={n:3d}): BFS={bfs_hits:3d}/{trials}, DFS={dfs_hits:3d}/{trials} (branching={dfs_branch_hits}/{dfs_branch_total}), RandTree={rand_hits:3d}/{trials}", flush=True)

if __name__ == "__main__":
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    adj_p = [[] for _ in range(10)]
    for a, b in pet_edges: adj_p[a].append(b); adj_p[b].append(a)
    test_graph_trees("Petersen", 10, adj_p)

    adj_h = [[] for _ in range(14)]
    for i in range(14):
        for j in [(i+1)%14, (i+(5 if i%2==0 else -5))%14]:
            if j not in adj_h[i]: adj_h[i].append(j); adj_h[j].append(i)
    test_graph_trees("Heawood", 14, adj_h)

    n, adj = parse_g6("M?AAD?WoR_AoJ?Ag?")
    test_graph_trees("M14_outlier", n, adj)

    for name, fn in [
        ("Blanusa-1", build_blanusa1),
        ("Flower J_5", lambda: build_flower(5)),
        ("McGee", build_mcgee),
        ("Coxeter", build_coxeter),
        ("Flower J_7", lambda: build_flower(7)),
        ("F(19,6) C16free", build_f19_6),
    ]:
        n, adj = fn()
        test_graph_trees(name, n, adj, trials=200)
