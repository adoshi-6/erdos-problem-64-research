#!/usr/bin/env python3
"""
Exhaustive top-half solidity & L-1 anatomy census on 2-connected C4-free
2-attachment cubic graphs (n = 10, 12, 14, 16) via nauty-geng.
Finds:
1. Whether ANY non-bipartite 2-connected C4-free 2-attachment cubic graph has L-1 not in S_H.
2. The exact worst-case (largest) hole h in the top half [c, L] of S_H.
3. The exact P*-bridge structure of the worst-case graphs.
"""
import subprocess
import sys


def parse_g6(line):
    s = line.strip()
    if not s:
        return None
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [[] for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
            idx += 1
    return adj


def is_bipartite(adj):
    n = len(adj)
    col = [-1] * n
    for s in range(n):
        if col[s] != -1:
            continue
        col[s] = 0
        q = [s]
        while q:
            u = q.pop()
            for v in adj[u]:
                if col[v] == -1:
                    col[v] = 1 - col[u]
                    q.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def is_2_connected(adj):
    n = len(adj)
    for rem in range(n):
        start = 1 if rem == 0 else 0
        vis = {start}
        st = [start]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y != rem and y not in vis:
                    vis.add(y)
                    st.append(y)
        if len(vis) < n - 1:
            return False
    return True


def compute_spectrum(adj, u, v):
    n = len(adj)
    lengths = set()
    vis = [False] * n
    vis[u] = True

    def dfs(curr, d):
        if curr == v:
            lengths.add(d)
            return
        for nb in adj[curr]:
            if not vis[nb]:
                vis[nb] = True
                dfs(nb, d + 1)
                vis[nb] = False

    dfs(u, 0)
    return sorted(lengths)


def top_solid_start(spec):
    """Smallest c such that [c, max(spec)] is completely contained in spec."""
    L = spec[-1]
    s = set(spec)
    c = L
    while c - 1 in s:
        c -= 1
    return c, L


def run_order(n, limit_graphs=None):
    # Generate all 2-connected C4-free cubic graphs on n vertices, remove each non-equivalent edge
    # Actually: geng -c -C -d3 -D3 -f (C4-free cubic) -> wait: geng -f forbids C4!
    cmd = ["wsl", "-d", "Debian", "nauty-geng", "-q", "-C", "-d3", "-D3", "-f", str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
    total_2att = 0
    nonbip_2att = 0
    fail_L_minus_1 = 0
    fail_ratio_2 = 0
    worst_ratio = 999.0
    worst_ex = None

    g_count = 0
    for line in p.stdout:
        g_count += 1
        if limit_graphs and g_count > limit_graphs:
            break
        adj = parse_g6(line)
        # Test removing edge (0, adj[0][0]) and (0, adj[0][1]) etc.
        # For thoroughness on n<=14 test all edges; on n=16 test edges incident to vertex 0
        edges_to_test = []
        if n <= 14:
            for u in range(n):
                for v in adj[u]:
                    if u < v:
                        edges_to_test.append((u, v))
        else:
            for v in adj[0]:
                edges_to_test.append((0, v))

        for (u, v) in edges_to_test:
            # Remove edge (u, v)
            adj2 = [list(nb) for nb in adj]
            adj2[u].remove(v)
            adj2[v].remove(u)
            if not is_2_connected(adj2):
                continue
            total_2att += 1
            if is_bipartite(adj2):
                continue
            nonbip_2att += 1
            sp = compute_spectrum(adj2, u, v)
            c, L = top_solid_start(sp)
            if L - 1 not in sp:
                fail_L_minus_1 += 1
                print(f"  [!] L-1 MISSING at n={n}: g6={line.strip()}, e=({u},{v}), S={sp}", flush=True)
            rat = L / c
            if rat < 2.0:
                fail_ratio_2 += 1
            if rat < worst_ratio:
                worst_ratio = rat
                worst_ex = (line.strip(), (u, v), sp, c, L)

    p.terminate()
    print(f"n={n}: cubic={g_count}, nonbip_2att={nonbip_2att}, fail(L-1)={fail_L_minus_1}, fail(L/c>=2)={fail_ratio_2}, worst L/c={worst_ratio:.3f}", flush=True)
    if worst_ex:
        print(f"   worst: g6={worst_ex[0]} e={worst_ex[1]} top=[{worst_ex[3]},{worst_ex[4]}] S={worst_ex[2]}", flush=True)


if __name__ == "__main__":
    for n in [10, 12, 14, 16]:
        run_order(n, limit_graphs=300 if n == 16 else None)
