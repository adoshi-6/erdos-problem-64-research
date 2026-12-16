#!/usr/bin/env python3
"""
Experiment 1 & 2 (Path-Reconfiguration Census):
For 3-connected C4-free cubic graphs H = K - uv (n = 10, 12, 14, 16):
Build the exact u-v simple path state graph under:
  - Rerouting R_k: P -> P' if |E(P) xor E(P')| <= k (a single cycle XOR or multi-cycle XOR of symmetric difference <= k edges)
  - Single-cycle XOR C_k: P -> P' if E(P) xor E(P') is a single simple cycle of length <= k!
Measure:
  1. For each k = 4, 6, 8, 10, 12: does the connected component of a longest path P* cover ALL odd lengths in [L/2, L]?
  2. What is the MINIMUM k needed across all graphs?
  3. On Petersen - e (n=10) and M14 outlier (n=14), what disconnects P* from missing odd lengths?
"""
import sys
from collections import deque

def all_uv_paths(n, adj, u, v):
    """Return list of (length, edge_bitmask) for all simple u-v paths in G - uv."""
    # Map edges of G - uv to bit indices
    e_idx = {}
    edges = []
    for i in range(n):
        for j in adj[i]:
            if i < j and not ((i == u and j == v) or (i == v and j == u)):
                e_idx[(i, j)] = len(edges)
                edges.append((i, j))
    adj_h = [[w for w in adj[i] if not ((i == u and w == v) or (i == v and w == u))] for i in range(n)]
    paths = []
    def dfs(curr, vis, length, emask):
        if curr == v:
            paths.append((length, emask))
            return
        for w in adj_h[curr]:
            if not (vis & (1 << w)):
                a, b = (curr, w) if curr < w else (w, curr)
                dfs(w, vis | (1 << w), length + 1, emask | (1 << e_idx[(a, b)]))
    dfs(u, 1 << u, 0, 0)
    return paths, edges

def is_single_cycle(emask, edges):
    """Check if edge bitmask forms a single connected 2-regular cycle."""
    deg = {}
    adj = {}
    m = emask
    cnt = 0
    while m:
        lsb = m & -m
        idx = lsb.bit_length() - 1
        a, b = edges[idx]
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
        cnt += 1
        m ^= lsb
    if cnt == 0 or any(d != 2 for d in deg.values()):
        return False
    # Check connected
    start = next(iter(deg))
    vis = {start}
    q = deque([start])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in vis:
                vis.add(y); q.append(y)
    return len(vis) == len(deg)

def analyze_reconfig(name, n, adj, u, v):
    paths, edges = all_uv_paths(n, adj, u, v)
    L = max(p[0] for p in paths)
    spec = sorted(set(p[0] for p in paths))
    target_odds = [x for x in range((L + 1) // 2, L + 1) if x % 2 == 1]
    # Note: closed interval [L/2, L] -> ceil(L/2) = (L+1)//2
    # Start from ALL longest paths P*
    longest_idxs = [i for i, (l, _) in enumerate(paths) if l == L]
    print(f"\n=== {name} (n={n}, e=({u},{v}), #paths={len(paths)}, L={L}, target_odds={target_odds}) ===")
    print(f"  Full spec={spec}, missing_from_full={[x for x in target_odds if x not in spec]}")

    for mode in ["xor_size", "single_cycle"]:
        for k in [6, 8, 10, 12]:
            vis = set(longest_idxs)
            q = deque(longest_idxs)
            while q:
                i = q.popleft()
                mi = paths[i][1]
                for j in range(len(paths)):
                    if j in vis:
                        continue
                    diff = mi ^ paths[j][1]
                    if diff.bit_count() <= k:
                        if mode == "xor_size" or is_single_cycle(diff, edges):
                            vis.add(j)
                            q.append(j)
            reach_lens = sorted(set(paths[i][0] for i in vis))
            reach_odds = [x for x in target_odds if x in reach_lens]
            miss_odds = [x for x in target_odds if x not in reach_lens]
            if miss_odds == [] or k == 12:
                print(f"  [{mode:12s} k<={k:2d}] reached {len(vis):4d}/{len(paths)} paths, miss_top_odds={miss_odds}, reach_lens={reach_lens}")
                if miss_odds == []:
                    break

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63
                idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j); adj[j].append(i)
    return n, adj

if __name__ == "__main__":
    # 1. Petersen (n=10)
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    adj_p = [[] for _ in range(10)]
    for a, b in pet_edges: adj_p[a].append(b); adj_p[b].append(a)
    analyze_reconfig("Petersen", 10, adj_p, 0, 1)

    # 2. Heawood (n=14, girth 6, bipartite)
    adj_h = [[] for _ in range(14)]
    shifts = [5, -5]
    for i in range(14):
        for j in [(i + 1) % 14, (i + shifts[i % 2]) % 14]:
            if j not in adj_h[i]:
                adj_h[i].append(j); adj_h[j].append(i)
    analyze_reconfig("Heawood", 14, adj_h, 0, 1)

    # 3. M14 outlier from Stage B (M?AAD?WoR_AoJ?Ag?, e=(3,8))
    n, adj = parse_g6("M?AAD?WoR_AoJ?Ag?")
    analyze_reconfig("M14_outlier", n, adj, 3, 8)

    # 4. Mobius-Kantor (n=16, girth 6, bipartite): GP(8, 3)
    adj_mk = [[] for _ in range(16)]
    for i in range(8):
        adj_mk[i].append((i+1)%8); adj_mk[(i+1)%8].append(i)
        adj_mk[8+i].append(8+(i+3)%8); adj_mk[8+(i+3)%8].append(8+i)
        adj_mk[i].append(8+i); adj_mk[8+i].append(i)
    analyze_reconfig("Mobius-Kantor GP(8,3)", 16, adj_mk, 0, 1)
