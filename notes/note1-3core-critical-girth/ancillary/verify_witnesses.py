"""
Standalone zero-dependency verifier for the four ancillary graph6 witnesses
accompanying "Girth-Dependent Lower Bounds on Degree-3 Vertices in
3-Core-Critical Graphs":
  - witness_g5_n264.g6      : g=5 exact sharpness witness (h=72, |L|=192, slack=0)
  - witness_bip_g6_n432.g6  : bipartite g=6 exact sharpness witness (h=112, |L|=320, slack=0)
  - witness_pg23_n78.g6     : g=3 Eulerian-triangle barrier on Levi(PG(2,3)) (h=26, |L|=52, excess=0)
  - witness_gq33_n240.g6    : g=3 Eulerian-triangle barrier on Levi(GQ(3,3)) (h=80, |L|=160, excess=0)

Verifies from raw graph6 bytes:
  1. Exact n, m, h, |L|, delta', and Theorem 1 slack = (g+1)|L| - (g-1)(4h + delta').
  2. Exact 3-core criticality (every single edge deletion empties the 3-core).
  3. Exact girth and bipartiteness.
  4. Exact C4 count (= 0) and exact C8 count (= 0) via meet-in-the-middle 4-paths.
  5. Explicit verified power-of-2 simple cycles (confirming none is an Erdos-Gyarfas counterexample).
"""

import json
import random
import time
from collections import defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent


def parse_graph6(s: str):
    """Pure-Python RFC/McKay graph6 parser -> adjacency dict {0..n-1: set}."""
    b = [ord(c) - 63 for c in s.strip()]
    idx = 0
    if b[0] <= 62:
        n = b[0]
        idx = 1
    elif b[1] <= 62:
        n = (b[1] << 12) | (b[2] << 6) | b[3]
        idx = 4
    else:
        n = (b[2] << 30) | (b[3] << 24) | (b[4] << 18) | (b[5] << 12) | (b[6] << 6) | b[7]
        idx = 8
    bits = []
    for v in b[idx:]:
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((v >> shift) & 1)
    adj = {i: set() for i in range(n)}
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return adj


def count_noncritical_edges(adj) -> int:
    n = len(adj)
    base_deg = [len(adj[i]) for i in range(n)]
    if any(d < 3 for d in base_deg):
        return 999999
    noncrit = 0
    for u in range(n):
        for v in adj[u]:
            if v <= u:
                continue
            if base_deg[u] >= 4 and base_deg[v] >= 4:
                noncrit += 1
                continue
            deg = list(base_deg)
            deg[u] -= 1
            deg[v] -= 1
            alive = [True] * n
            q = deque()
            if deg[u] < 3:
                alive[u] = False
                q.append(u)
            if deg[v] < 3:
                alive[v] = False
                q.append(v)
            rem = n - len(q)
            while q:
                cur = q.popleft()
                for nb in adj[cur]:
                    if (cur == u and nb == v) or (cur == v and nb == u):
                        continue
                    if alive[nb]:
                        deg[nb] -= 1
                        if deg[nb] < 3:
                            alive[nb] = False
                            rem -= 1
                            q.append(nb)
            if rem > 0:
                noncrit += 1
    return noncrit


def exact_girth(adj) -> int:
    best = 10**9
    for s in adj:
        dist = {s: 0}
        parent = {s: None}
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 >= best:
                break
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best


def is_bipartite(adj) -> bool:
    color = {}
    for s in adj:
        if s in color:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def count_c4_exact(adj) -> int:
    n = len(adj)
    total = 0
    for u in range(n):
        nu = adj[u]
        for v in range(u + 1, n):
            c = len(nu & adj[v])
            if c >= 2:
                total += c * (c - 1) // 2
    return total // 2


def count_c8_exact(adj) -> int:
    n = len(adj)
    bits = [1 << i for i in range(n)]
    total = 0
    for u in range(n):
        buckets = defaultdict(list)
        for a in adj[u]:
            ba = bits[a]
            for b in adj[a]:
                if b == u:
                    continue
                bab = ba | bits[b]
                for c in adj[b]:
                    if c == u or c == a:
                        continue
                    babc = bab | bits[c]
                    for v in adj[c]:
                        if v > u and v != a and v != b:
                            buckets[v].append(babc)
        for masks in buckets.values():
            m = len(masks)
            if m >= 2:
                for i in range(m):
                    mi = masks[i]
                    for j in range(i + 1, m):
                        if (mi & masks[j]) == 0:
                            total += 1
    assert total % 4 == 0
    return total // 4


def verify_simple_cycle(adj, cyc, target_len: int) -> bool:
    if len(cyc) != target_len or len(set(cyc)) != target_len:
        return False
    for i in range(target_len):
        if cyc[(i + 1) % target_len] not in adj[cyc[i]]:
            return False
    return True


def find_cycle_len(adj, target_len: int, seed: int = 1, max_steps: int = 150000):
    n = len(adj)
    if target_len > n:
        return None
    rng = random.Random(seed)
    starts = list(range(n))
    rng.shuffle(starts)
    steps = 0
    for start in starts[:min(n, 40)]:
        dist = {start: 0}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    q.append(v)
        nbrs = {u: list(adj[u]) for u in adj}
        for u in nbrs:
            rng.shuffle(nbrs[u])
        path = [start]
        visited = {start}
        stack = [(start, 0)]
        while stack:
            steps += 1
            if steps > max_steps:
                return None
            u, idx = stack[-1]
            if len(path) == target_len:
                if start in adj[u]:
                    assert verify_simple_cycle(adj, path, target_len)
                    return list(path)
                stack.pop()
                visited.remove(path.pop())
                continue
            if idx >= len(nbrs[u]):
                stack.pop()
                visited.remove(path.pop())
                continue
            v = nbrs[u][idx]
            stack[-1] = (u, idx + 1)
            if v in visited:
                continue
            rem = target_len - len(path)
            if dist.get(v, 10**9) > rem:
                continue
            visited.add(v)
            path.append(v)
            stack.append((v, 0))
    return None


def main():
    t0 = time.time()
    specs = [
        ("witness_g5_n264.g6", 264, 5, False, 72, 192),
        ("witness_bip_g6_n432.g6", 432, 6, True, 112, 320),
        ("witness_pg23_n78.g6", 78, 3, False, 26, 52),
        ("witness_gq33_n240.g6", 240, 3, False, 80, 160),
    ]
    report = {}
    for fname, exp_n, exp_g, exp_bip, exp_h, exp_L in specs:
        g6 = (HERE / fname).read_text(encoding="ascii").strip()
        adj = parse_graph6(g6)
        n = len(adj)
        degs = [len(adj[i]) for i in range(n)]
        m = sum(degs) // 2
        h = sum(1 for d in degs if d >= 4)
        L = sum(1 for d in degs if d == 3)
        delta_prime = sum(d - 4 for d in degs if d >= 4)
        g = exact_girth(adj)
        bip = is_bipartite(adj)
        nc = count_noncritical_edges(adj)
        c4 = count_c4_exact(adj)
        c8 = count_c8_exact(adj)
        slack = (g + 1) * L - (g - 1) * (4 * h + delta_prime)
        assert n == exp_n and g == exp_g and bip == exp_bip
        assert h == exp_h and L == exp_L and delta_prime == 0
        assert nc == 0 and c4 == 0 and c8 == 0 and slack == 0

        found_pow2 = []
        for k in [16, 32, 64, 128, 256]:
            if k <= n and find_cycle_len(adj, k, seed=100 + k) is not None:
                found_pow2.append(k)

        rec = {
            "n": n, "m": m, "h": h, "L": L, "delta_prime": delta_prime,
            "girth": g, "bipartite": bip, "noncritical_edges": nc,
            "C4_exact": c4, "C8_exact": c8, "theorem1_slack": slack,
            "verified_pow2_cycles_found": found_pow2,
        }
        report[fname] = rec
        print(f"PASS {fname:24s}: n={n:3d}, m={m:3d}, h={h:3d}, |L|={L:3d}, g={g}, bip={str(bip):5s}, nc={nc}, C4={c4}, C8={c8}, slack={slack}, pow2={found_pow2}")

    dt = round(time.time() - t0, 2)
    print(f"\nALL 4 ANCILLARY WITNESSES VERIFIED ({dt}s).")
    (HERE / "witness_verification_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
