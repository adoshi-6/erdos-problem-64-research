#!/usr/bin/env python3
"""
Step 3 (Point 2 — Near-Extremal Atlas):
Build an atlas of near-extremal {C4, C8}-free and {C4, C8, C16}-free cubic graphs:
1. Check Frobenius F(p, 6) for p = 13 (n=78!), 19 (n=114), 31 (n=186):
   verify which are {C4, C8, C16}-free, and count exact C_16 / C_32 per edge orbit!
2. Also check McGee (n=24) and Coxeter (n=28) exact C_8 and C_16 counts per edge orbit!
"""

def build_frob(p, d, r, cx=1, s=1):
    r_pows = [pow(r, y, p) for y in range(d)]
    half = d // 2
    assert r_pows[half] == p - 1
    n = p * d
    def mul(g1, g2): return ((g1[0] + r_pows[g1[1]] * g2[0]) % p, (g1[1] + g2[1]) % d)
    a = (1, half)
    b = (cx, s)
    binv = ((-r_pows[(d - s) % d] * cx) % p, (d - s) % d)
    idx = {(x, y): x * d + y for x in range(p) for y in range(d)}
    adj = [[] for _ in range(n)]
    for x in range(p):
        for y in range(d):
            u = idx[(x, y)]
            for g in (a, b, binv):
                adj[u].append(idx[mul((x, y), g)])
    return n, adj, idx[a], idx[b]

def count_cycles_through_edge(n, adj, u, v, target):
    """Exact count of simple cycles of length `target` containing edge (u, v)."""
    # Find all simple paths of length target - 1 from u to v avoiding edge (u, v)
    cnt = 0
    # Use iterative/recursive DFS with distance pruning from v
    from collections import deque
    dist = [-1] * n
    dist[v] = 0
    q = deque([v])
    while q:
        x = q.popleft()
        for w in adj[x]:
            if (x == v and w == u) or (x == u and w == v): continue
            if dist[w] == -1:
                dist[w] = dist[x] + 1
                q.append(w)

    def dfs(curr, vis, rem):
        nonlocal cnt
        if rem == 1:
            if v in adj[curr] and curr != u:
                cnt += 1
            return
        if dist[curr] == -1 or dist[curr] > rem:
            return
        for w in adj[curr]:
            if w != v and not (vis & (1 << w)):
                if dist[w] != -1 and dist[w] <= rem - 1:
                    dfs(w, vis | (1 << w), rem - 1)
    dfs(u, 1 << u, target - 1)
    return cnt

if __name__ == "__main__":
    print("=== Near-Extremal Edge-Cycle Atlas ===", flush=True)
    # 1. McGee (n=24) & Coxeter (n=28)
    from overnight_track1_b4prime import build_mcgee, build_coxeter
    n, adj = build_mcgee()
    for e in [(0, 1), (0, 12), (1, 8)]:
        c8 = count_cycles_through_edge(n, adj, e[0], e[1], 8)
        c16 = count_cycles_through_edge(n, adj, e[0], e[1], 16)
        print(f"  McGee (n=24) edge {e}: #C_8={c8}, #C_16={c16}", flush=True)

    n, adj = build_coxeter()
    for e in [(0, 1), (0, 21)]:
        c8 = count_cycles_through_edge(n, adj, e[0], e[1], 8)
        c16 = count_cycles_through_edge(n, adj, e[0], e[1], 16)
        print(f"  Coxeter (n=28) edge {e}: #C_8={c8}, #C_16={c16}", flush=True)

    # 2. Frobenius F(13, 6) (n=78) and F(19, 6) (n=114)
    # Primitive 6th root mod 13: 4^1=4, 4^2=3, 4^3=12=-1!
    for p, r in [(13, 4), (19, 8)]:
        n, adj, va, vb = build_frob(p, 6, r, cx=1, s=1)
        c4_a = count_cycles_through_edge(n, adj, 0, va, 4)
        c8_a = count_cycles_through_edge(n, adj, 0, va, 8)
        c16_a = count_cycles_through_edge(n, adj, 0, va, 16)
        c4_b = count_cycles_through_edge(n, adj, 0, vb, 4)
        c8_b = count_cycles_through_edge(n, adj, 0, vb, 8)
        c16_b = count_cycles_through_edge(n, adj, 0, vb, 16)
        print(f"  F({p}, 6) (n={n}): a-edge C4/C8/C16=({c4_a},{c8_a},{c16_a}), b-edge C4/C8/C16=({c4_b},{c8_b},{c16_b})", flush=True)
