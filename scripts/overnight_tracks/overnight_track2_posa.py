#!/usr/bin/env python3
"""
Overnight Track 2:
Posa Rotations with Dyadic Back-Distances!
Start from a longest path P* in a 3-connected C4-free cubic graph G.
Perform full Posa rotations (fixing left endpoint u, rotating right endpoint v):
  If P = (v_0, v_1, ..., v_L) and v_L is adjacent to v_i (i < L-1),
  rotating gives P' = (v_0, ..., v_i, v_L, v_{L-1}, ..., v_{i+1}) (same length L!),
  AND closing the back-edge (v_L, v_i) produces a simple cycle of length L - i + 1!
Collect:
  - Total reachable rotated paths (up to cap)
  - Endpoint set E_rot and |E_rot| / n
  - Full set of cycle lengths C_rot = {L - i + 1} achieved by closing back-edges!
  - Check whether C_rot ALWAYS hits a power of 2, AND whether Posa's bound |N(E)| < 2|E| is tight!
"""
from collections import deque
from overnight_track1_b4prime import build_blanusa1, build_flower, build_mcgee, build_coxeter

def find_longest_path_greedy_dfs(n, adj, max_nodes=20000):
    best = []
    cnt = 0
    # Start from vertex 0
    def dfs(u, vis, path):
        nonlocal best, cnt
        cnt += 1
        if len(path) > len(best):
            best = list(path)
            if len(best) == n:
                return True
        if cnt > max_nodes:
            return False
        for w in adj[u]:
            if not (vis & (1 << w)):
                if dfs(w, vis | (1 << w), path + [w]):
                    return True
        return False
    dfs(0, 1, [0])
    return best

def run_posa_rotations(name, n, adj, max_paths=5000):
    P0 = tuple(find_longest_path_greedy_dfs(n, adj))
    L = len(P0) - 1
    seen = {P0}
    q = deque([P0])
    endpoints = {P0[-1]}
    cyc_lens = set()
    adj_set = [set(a) for a in adj]

    while q and len(seen) < max_paths:
        P = q.popleft()
        end = P[-1]
        pos = {v: i for i, v in enumerate(P)}
        for nb in adj[end]:
            if nb in pos:
                i = pos[nb]
                if i < L - 1:
                    # Back-edge closes a cycle of length L - i + 1
                    cyc_lens.add(L - i + 1)
                    # Posa rotation
                    P_new = P[:i+1] + P[:i:-1]
                    if P_new not in seen:
                        seen.add(P_new)
                        endpoints.add(P_new[-1])
                        q.append(P_new)
    pows = [x for x in sorted(cyc_lens) if x >= 4 and (x & (x - 1)) == 0]
    print(f"[Track 2] {name:14s} (n={n:2d}, L={L:2d}): rot_paths={len(seen):4d}, |E_rot|={len(endpoints):2d}/{n}, pow2_in_C_rot={pows}, C_rot={sorted(cyc_lens)}", flush=True)

if __name__ == "__main__":
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    adj_p = [[] for _ in range(10)]
    for a, b in pet_edges: adj_p[a].append(b); adj_p[b].append(a)
    run_posa_rotations("Petersen", 10, adj_p)
    for name, fn in [("Blanusa-1", build_blanusa1), ("Flower J_5", lambda: build_flower(5)),
                     ("McGee", build_mcgee), ("Coxeter", build_coxeter)]:
        n, adj = fn()
        run_posa_rotations(name, n, adj)
