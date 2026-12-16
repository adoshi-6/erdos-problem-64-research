"""
Fuzzing audit: make_critical() fuzzing, witness perturbations,
local search, and power-of-2 cycle audit on the sharp witnesses.

Pure Python stdlib (zero external dependencies).
Tests Theorem 1:
    (g + 1) * |L| >= (g - 1) * (4 * h + delta')
using EXACT girth g of each 100% 3-core-critical output graph (verified by
deleting every single edge and confirming the 3-core becomes empty).
"""

import json
import random
import time
from collections import Counter, defaultdict, deque
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


# ---------- Core 3-core-criticality & exact graph helpers ----------

def three_core_after_edge_del(adj, u, v):
    """Returns remaining alive vertex set of 3-core(G - uv), or empty set if 3-core dies."""
    if len(adj[u]) >= 4 and len(adj[v]) >= 4:
        return set(adj.keys())
    deg = {x: len(nbs) for x, nbs in adj.items()}
    deg[u] -= 1
    deg[v] -= 1
    alive = set(adj.keys())
    q = deque()
    if deg[u] < 3:
        alive.remove(u)
        q.append(u)
    if deg[v] < 3 and v in alive:
        alive.remove(v)
        q.append(v)
    while q:
        cur = q.popleft()
        for nb in adj[cur]:
            if (cur == u and nb == v) or (cur == v and nb == u):
                continue
            if nb in alive:
                deg[nb] -= 1
                if deg[nb] < 3:
                    alive.remove(nb)
                    q.append(nb)
    return alive


def induce_adj(adj, keep, drop_edge=None):
    out = {x: set() for x in keep}
    u0, v0 = drop_edge if drop_edge is not None else (-1, -1)
    for x in keep:
        for nb in adj[x]:
            if nb in keep and not ((x == u0 and nb == v0) or (x == v0 and nb == u0)):
                out[x].add(nb)
    return out


def three_core_adj(adj):
    deg = {x: len(nbs) for x, nbs in adj.items()}
    alive = set(adj.keys())
    q = deque([x for x, d in deg.items() if d < 3])
    for x in q:
        alive.remove(x)
    while q:
        cur = q.popleft()
        for nb in adj[cur]:
            if nb in alive:
                deg[nb] -= 1
                if deg[nb] < 3:
                    alive.remove(nb)
                    q.append(nb)
    return induce_adj(adj, alive) if alive else {}


def make_critical(adj, rng, bias_mode="uniform"):
    """
    True 3-core-critical reduction: repeatedly deletes any edge e whose
    removal leaves a nonempty 3-core(G - e), replacing G with 3-core(G - e),
    until every edge deletion empties the 3-core.
    """
    adj = three_core_adj(adj)
    if not adj:
        return None
    while True:
        # Fast-path: remove any H-H edges first (guaranteed deletable, preserves delta >= 3)
        hh = [(u, v) for u, nbs in adj.items() if len(nbs) >= 4 for v in nbs if v > u and len(adj[v]) >= 4]
        if hh:
            u, v = rng.choice(hh)
            adj[u].remove(v)
            adj[v].remove(u)
            continue

        edges = [(u, v) for u, nbs in adj.items() for v in nbs if v > u]
        if bias_mode == "uniform":
            rng.shuffle(edges)
        elif bias_mode == "keep_hubs":
            ll = [e for e in edges if len(adj[e[0]]) == 3 and len(adj[e[1]]) == 3]
            hl = [e for e in edges if len(adj[e[0]]) >= 4 or len(adj[e[1]]) >= 4]
            rng.shuffle(ll)
            rng.shuffle(hl)
            edges = ll + hl
        elif bias_mode == "keep_high_delta":
            rng.shuffle(edges)
            edges.sort(key=lambda e: max(len(adj[e[0]]), len(adj[e[1]])))

        deleted = False
        for u, v in edges:
            core = three_core_after_edge_del(adj, u, v)
            if core:
                adj = induce_adj(adj, core, drop_edge=(u, v))
                deleted = True
                break
        if not deleted:
            return adj


def assert_is_critical(adj):
    """Independent assertion that G has delta >= 3 and EVERY edge deletion empties the 3-core."""
    assert adj and all(len(nbs) >= 3 for nbs in adj.values()), "delta < 3!"
    for u, nbs in adj.items():
        for v in nbs:
            if v > u:
                core = three_core_after_edge_del(adj, u, v)
                assert not core, f"Non-critical edge ({u}, {v}) left 3-core of size {len(core)}!"


def adj_girth(adj):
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


def bfs_dists(adj, s):
    dist = {s: 0}
    q = deque([s])
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for v in adj[u]:
            if v not in dist:
                dist[v] = du
                q.append(v)
    return dist


def is_bipartite_adj(adj):
    color = {}
    for start in adj:
        if start in color:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def count_c4_exact_adj(adj):
    nodes = sorted(adj.keys())
    idx = {u: i for i, u in enumerate(nodes)}
    adj_list = [{idx[v] for v in adj[u]} for u in nodes]
    n = len(nodes)
    total = 0
    for u in range(n):
        nu = adj_list[u]
        for v in range(u + 1, n):
            c = len(nu & adj_list[v])
            if c >= 2:
                total += c * (c - 1) // 2
    return total // 2


def count_c8_exact_adj(adj):
    nodes = sorted(adj.keys())
    idx = {u: i for i, u in enumerate(nodes)}
    adj_list = [{idx[v] for v in adj[u]} for u in nodes]
    n = len(nodes)
    bits = [1 << i for i in range(n)]
    total = 0
    for u in range(n):
        buckets = defaultdict(list)
        for a in adj_list[u]:
            ba = bits[a]
            for b in adj_list[a]:
                if b == u:
                    continue
                bab = ba | bits[b]
                for c in adj_list[b]:
                    if c == u or c == a:
                        continue
                    babc = bab | bits[c]
                    for v in adj_list[c]:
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


def eval_theorem1(adj, verify_critical=True):
    if verify_critical:
        assert_is_critical(adj)
    g = adj_girth(adj)
    n = len(adj)
    degs = [len(nbs) for nbs in adj.values()]
    m = sum(degs) // 2
    h = sum(1 for d in degs if d >= 4)
    L = sum(1 for d in degs if d == 3)
    delta_prime = sum(d - 4 for d in degs if d >= 4)
    assert h + L == n
    assert n >= g, f"n={n} < g={g}"
    slack = (g + 1) * L - (g - 1) * (4 * h + delta_prime)
    assert slack >= 0, f"THEOREM 1 VIOLATION! n={n}, g={g}, h={h}, L={L}, delta'={delta_prime}, slack={slack}"
    edge_slack = (2 * n - g + 1) - m
    assert edge_slack >= 0, f"EDGE REMARK VIOLATION! n={n}, g={g}, m={m}, bound={2*n-g+1}"
    return {
        "n": n,
        "m": m,
        "g": g,
        "h": h,
        "L": L,
        "delta_prime": delta_prime,
        "slack": slack,
        "edge_slack": edge_slack,
        "L_over_h": (L / h) if h > 0 else None,
        "bipartite": is_bipartite_adj(adj),
    }


# ---------- Exact sharp witness constructions ----------

def add_e(adj, u, v):
    adj[u].add(v)
    adj[v].add(u)


def build_sharp_g5_witness_adj(k=24, seed=7):
    rng = random.Random(seed)
    m = 2 * k
    h = 3 * k
    for _attempt in range(30):
        adj = {i: set() for i in range(h + 4 * m)}
        next_id = h
        stubs_L = []
        for i in range(m):
            x1, y1, y2, x2 = next_id, next_id + 1, next_id + 2, next_id + 3
            next_id += 4
            add_e(adj, x1, y1); add_e(adj, y1, y2); add_e(adj, y2, x2)
            add_e(adj, x1, i); add_e(adj, x2, i)
            add_e(adj, y1, (i + 1) % m)
            stubs_L.extend([x1, y2, x2])
        open_H = list(range(m)) + [w for w in range(m, h) for _ in range(4)]
        rng.shuffle(stubs_L)
        ok = True
        rem_H = list(open_H)
        for u_l in stubs_L:
            dists = bfs_dists(adj, u_l)
            cands = [idx for idx, hv in enumerate(rem_H) if hv not in adj[u_l]]
            if not cands:
                ok = False
                break
            best_idx = max(cands, key=lambda idx: (dists.get(rem_H[idx], 999), rng.random()))
            hv = rem_H.pop(best_idx)
            add_e(adj, u_l, hv)
        if not ok:
            continue
        if adj_girth(adj) == 5 and count_c4_exact_adj(adj) == 0 and count_c8_exact_adj(adj) == 0:
            try:
                assert_is_critical(adj)
                return adj
            except AssertionError:
                continue
    return None


def build_sharp_bipartite_g6_witness_adj(k=16, seed=11):
    assert k % 2 == 0
    rng = random.Random(seed)
    m_half = 2 * k
    h_half = (7 * k) // 2
    h = 2 * h_half
    for _attempt in range(30):
        adj = {i: set() for i in range(h + 10 * m_half)}
        next_id = h
        stubs_L_in_A = []
        stubs_L_in_B = []
        for i in range(m_half):
            x1, y1, y2, y3, x2 = range(next_id, next_id + 5)
            next_id += 5
            add_e(adj, x1, y1); add_e(adj, y1, y2); add_e(adj, y2, y3); add_e(adj, y3, x2)
            add_e(adj, x1, i); add_e(adj, x2, i)
            add_e(adj, y1, h_half + i)
            stubs_L_in_B.extend([x1, y2, x2])
            stubs_L_in_A.append(y3)

            x1, y1, y2, y3, x2 = range(next_id, next_id + 5)
            next_id += 5
            add_e(adj, x1, y1); add_e(adj, y1, y2); add_e(adj, y2, y3); add_e(adj, y3, x2)
            add_e(adj, x1, h_half + i); add_e(adj, x2, h_half + i)
            add_e(adj, y1, (i + 1) % m_half)
            stubs_L_in_A.extend([x1, y2, x2])
            stubs_L_in_B.append(y3)

        open_HA = list(range(m_half)) + [w for w in range(m_half, h_half) for _ in range(4)]
        open_HB = list(range(h_half, h_half + m_half)) + [w for w in range(h_half + m_half, h) for _ in range(4)]
        rng.shuffle(stubs_L_in_B)
        rng.shuffle(stubs_L_in_A)
        ok = True
        for stubs_L, open_H in [(stubs_L_in_B, list(open_HA)), (stubs_L_in_A, list(open_HB))]:
            rem_H = list(open_H)
            for u_l in stubs_L:
                dists = bfs_dists(adj, u_l)
                cands = [idx for idx, hv in enumerate(rem_H) if hv not in adj[u_l]]
                if not cands:
                    ok = False
                    break
                best_idx = max(cands, key=lambda idx: (dists.get(rem_H[idx], 999), rng.random()))
                hv = rem_H.pop(best_idx)
                add_e(adj, u_l, hv)
            if not ok:
                break
        if not ok:
            continue
        if is_bipartite_adj(adj) and adj_girth(adj) == 6 and count_c4_exact_adj(adj) == 0 and count_c8_exact_adj(adj) == 0:
            try:
                assert_is_critical(adj)
                return adj
            except AssertionError:
                continue
    return None


# ---------- High-girth, hub-biased graph generators ----------

def build_pg2q_levi_adj(q):
    pts, seen = [], set()
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if a == b == c == 0:
                    continue
                for x in (a, b, c):
                    if x != 0:
                        inv = pow(x, q - 2, q)
                        v = ((a * inv) % q, (b * inv) % q, (c * inv) % q)
                        break
                if v not in seen:
                    seen.add(v)
                    pts.append(v)
    m = len(pts)
    adj = {i: set() for i in range(2 * m)}
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0:
                add_e(adj, i, m + j)
    return adj


def build_gq33_levi_adj():
    def norm(v):
        for x in v:
            if x != 0:
                inv = 1 if x == 1 else 2
                return tuple((c * inv) % 3 for c in v)
        return None
    def symp(u, v):
        return (u[0] * v[1] - u[1] * v[0] + u[2] * v[3] - u[3] * v[2]) % 3
    pts = sorted({norm((a, b, c, d)) for a in range(3) for b in range(3) for c in range(3) for d in range(3) if (a, b, c, d) != (0, 0, 0, 0)})
    lines_set = set()
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if symp(pts[i], pts[j]) == 0:
                line = frozenset(norm(tuple((a * pts[i][k] + b * pts[j][k]) % 3 for k in range(4))) for a in range(3) for b in range(3) if (a, b) != (0, 0))
                lines_set.add(line)
    lines = sorted(lines_set, key=lambda s: sorted(s))
    pt_idx = {p: i for i, p in enumerate(pts)}
    adj = {i: set() for i in range(80)}
    for j, line in enumerate(lines):
        for p in line:
            add_e(adj, pt_idx[p], 40 + j)
    return adj


def gen_bipartite_g6_start(n_half, rng, hub_frac=0.35, hub_deg=5):
    U = list(range(n_half))
    V = list(range(n_half, 2 * n_half))
    adj = {i: set() for i in range(2 * n_half)}
    target = {x: (rng.randint(4, hub_deg) if rng.random() < hub_frac else 3) for x in range(2 * n_half)}
    for _round in range(hub_deg + 2):
        u_order = [u for u in U if len(adj[u]) < target[u]]
        rng.shuffle(u_order)
        for u in u_order:
            if len(adj[u]) >= target[u]:
                continue
            forb = set(adj[u])
            for v1 in adj[u]:
                for u2 in adj[v1]:
                    forb.update(adj[u2])
            cands = [v for v in V if v not in forb and len(adj[v]) < target[v]]
            if not cands:
                cands = [v for v in V if v not in forb]
            if cands:
                add_e(adj, u, rng.choice(cands))
    return adj


def gen_girth5_start(n, rng, hub_frac=0.35, hub_deg=5):
    adj = {i: set() for i in range(n)}
    target = {x: (rng.randint(4, hub_deg) if rng.random() < hub_frac else 3) for x in range(n)}
    nodes = list(range(n))
    for _round in range(hub_deg + 2):
        rng.shuffle(nodes)
        for u in nodes:
            if len(adj[u]) >= target[u]:
                continue
            d1 = adj[u]
            d2 = set()
            for x in d1:
                d2.update(adj[x])
            d3 = set()
            for x in d2:
                d3.update(adj[x])
            forb = {u} | d1 | d2 | d3
            cands = [v for v in nodes if v not in forb and len(adj[v]) < target[v]]
            if not cands:
                cands = [v for v in nodes if v not in forb]
            if cands:
                add_e(adj, u, rng.choice(cands))
    return adj


def gen_general_start(n, rng, tri_free=False, hub_frac=0.4, hub_deg=6):
    adj = {i: set() for i in range(n)}
    target = {x: (rng.randint(4, hub_deg) if rng.random() < hub_frac else 3) for x in range(n)}
    nodes = list(range(n))
    for _round in range(hub_deg + 2):
        rng.shuffle(nodes)
        for u in nodes:
            if len(adj[u]) >= target[u]:
                continue
            forb = {u} | adj[u]
            if tri_free:
                for x in adj[u]:
                    forb.update(adj[x])
            cands = [v for v in nodes if v not in forb and len(adj[v]) < target[v]]
            if not cands:
                cands = [v for v in nodes if v not in forb]
            if cands:
                add_e(adj, u, rng.choice(cands))
    return adj


def shortest_dist_capped(adj, s, t, cap):
    if s == t:
        return 0
    dist = {s: 0}
    q = deque([s])
    while q:
        u = q.popleft()
        du = dist[u]
        if du >= cap:
            continue
        for v in adj[u]:
            if v == t:
                return du + 1
            if v not in dist:
                dist[v] = du + 1
                q.append(v)
    return cap + 1


def perturb_witness(base_adj, target_girth, keep_bipartite, rng, n_add=4, bias_mode="keep_hubs"):
    adj = {u: set(nbs) for u, nbs in base_adj.items()}
    nodes = list(adj.keys())
    color = None
    if keep_bipartite:
        color = {}
        for s in nodes:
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
    added = 0
    for _ in range(n_add * 25):
        if added >= n_add:
            break
        u = rng.choice(nodes)
        v = rng.choice(nodes)
        if u == v or v in adj[u]:
            continue
        if keep_bipartite and color[u] == color[v]:
            continue
        if shortest_dist_capped(adj, u, v, target_girth - 2) >= target_girth - 1:
            add_e(adj, u, v)
            added += 1
    if added == 0:
        return None
    return make_critical(adj, rng, bias_mode=bias_mode)


def find_cycle_exact_len_dfs(adj, length, seed=42, max_steps=150000):
    rng = random.Random(seed)
    nodes = list(adj.keys())
    rng.shuffle(nodes)
    steps = 0
    for start in nodes:
        if steps >= max_steps:
            break
        dist = bfs_dists(adj, start)
        nbs_map = {u: list(adj[u]) for u in adj}
        for lst in nbs_map.values():
            rng.shuffle(lst)
        visited = {start}
        path = [start]
        stack = [(start, 0)]
        local_steps = 0
        local_limit = max(2500, max_steps // max(1, min(len(nodes), 60)))
        while stack and local_steps < local_limit:
            u, idx = stack[-1]
            rem = length - len(path)
            if rem == 0:
                if start in adj[u]:
                    assert len(path) == length and len(set(path)) == length
                    for i in range(length):
                        assert path[(i + 1) % length] in adj[path[i]]
                    return list(path)
                stack.pop()
                visited.remove(path.pop())
                continue
            nbs = nbs_map[u]
            if idx >= len(nbs):
                stack.pop()
                if len(path) > 1:
                    visited.remove(path.pop())
                else:
                    break
                continue
            stack[-1] = (u, idx + 1)
            v = nbs[idx]
            local_steps += 1
            steps += 1
            if v in visited:
                continue
            if dist.get(v, 10**9) > rem:
                continue
            visited.add(v)
            path.append(v)
            stack.append((v, 0))
    return None


def summarize_records(name, recs):
    noncubic = [r for r in recs if r["h"] > 0]
    g_counts = Counter(r["g"] for r in recs)
    h_vals = [r["h"] for r in recs]
    dp_vals = [r["delta_prime"] for r in noncubic]
    slacks_all = [r["slack"] for r in recs]
    slacks_nc = [r["slack"] for r in noncubic]
    ratios_nc = [r["L_over_h"] for r in noncubic]
    return {
        "family": name,
        "count_total": len(recs),
        "count_noncubic_h_gt_0": len(noncubic),
        "count_delta_prime_gt_0": sum(1 for d in dp_vals if d > 0),
        "violations": sum(1 for r in recs if r["slack"] < 0),
        "n_range": [min(r["n"] for r in recs), max(r["n"] for r in recs)] if recs else None,
        "girth_distribution": dict(sorted(g_counts.items())),
        "h_distribution": {
            "min": min(h_vals) if h_vals else None,
            "median": sorted(h_vals)[len(h_vals) // 2] if h_vals else None,
            "max": max(h_vals) if h_vals else None,
            "mean": round(sum(h_vals) / len(h_vals), 2) if h_vals else None,
        },
        "delta_prime_max": max(dp_vals) if dp_vals else 0,
        "slack_noncubic": {
            "min": min(slacks_nc) if slacks_nc else None,
            "p10": sorted(slacks_nc)[len(slacks_nc) // 10] if slacks_nc else None,
            "median": sorted(slacks_nc)[len(slacks_nc) // 2] if slacks_nc else None,
            "max": max(slacks_nc) if slacks_nc else None,
            "exact_zero_count": sum(1 for s in slacks_nc if s == 0),
            "le_12_count": sum(1 for s in slacks_nc if s <= 12),
        },
        "min_L_over_h_noncubic": round(min(ratios_nc), 5) if ratios_nc else None,
        "min_slack_all": min(slacks_all) if slacks_all else None,
        "edge_bound_violations": sum(1 for r in recs if r["edge_slack"] < 0),
        "min_edge_slack": min(r["edge_slack"] for r in recs) if recs else None,
    }


def main():
    t0 = time.time()
    rng = random.Random(20261203)
    results = {}

    # 1. Family A: Bipartite g >= 6 (2,200 instances across PG(2,q), GQ(3,3), and random hub-biased starts)
    print("=== Family A: Bipartite g >= 6 ===", flush=True)
    recs_bip = []
    pg_bases = {q: build_pg2q_levi_adj(q) for q in (3, 5, 7)}
    gq_base = build_gq33_levi_adj()
    for base_name, base_adj, reps in [("PG23", pg_bases[3], 150), ("PG25", pg_bases[5], 150), ("PG27", pg_bases[7], 150), ("GQ33", gq_base, 150)]:
        for i in range(reps):
            mode = ("uniform", "keep_hubs", "keep_high_delta")[i % 3]
            g_crit = make_critical(base_adj, rng, bias_mode=mode)
            if g_crit:
                rec = eval_theorem1(g_crit, verify_critical=True)
                assert rec["bipartite"] and rec["g"] >= 6
                recs_bip.append(rec)

    for i in range(1600):
        n_half = rng.choice([14, 18, 22, 26, 32, 40, 50, 60, 70])
        hub_frac = rng.choice([0.25, 0.35, 0.45, 0.55])
        hub_deg = rng.choice([4, 5, 6])
        start = gen_bipartite_g6_start(n_half, rng, hub_frac=hub_frac, hub_deg=hub_deg)
        mode = "keep_hubs" if (i % 3 != 0) else "uniform"
        g_crit = make_critical(start, rng, bias_mode=mode)
        if g_crit:
            rec = eval_theorem1(g_crit, verify_critical=True)
            assert rec["bipartite"] and rec["g"] >= 6
            recs_bip.append(rec)

    sum_bip = summarize_records("Bipartite g >= 6 (PG/GQ + Random Hub-Biased)", recs_bip)
    results["family_A_bipartite_g6"] = sum_bip
    print(json.dumps(sum_bip, indent=2), flush=True)

    # 2. Family B: Triangle-free g >= 5 (1,250 instances, n up to 140)
    print("\n=== Family B: Triangle-free g >= 5 ===", flush=True)
    recs_g5 = []
    for i in range(1250):
        n = rng.choice([24, 32, 42, 54, 70, 90, 110, 140])
        hub_frac = rng.choice([0.25, 0.35, 0.45, 0.55])
        hub_deg = rng.choice([4, 5, 6])
        start = gen_girth5_start(n, rng, hub_frac=hub_frac, hub_deg=hub_deg)
        mode = "keep_hubs" if (i % 3 != 0) else "uniform"
        g_crit = make_critical(start, rng, bias_mode=mode)
        if g_crit:
            rec = eval_theorem1(g_crit, verify_critical=True)
            assert rec["g"] >= 5
            recs_g5.append(rec)

    sum_g5 = summarize_records("Triangle-free g >= 5 (Random Hub-Biased)", recs_g5)
    results["family_B_girth5"] = sum_g5
    print(json.dumps(sum_g5, indent=2), flush=True)

    # 3. Family C: General g >= 3 & Triangle-free g >= 4 (650 instances)
    print("\n=== Family C: General g >= 3 & Triangle-free g >= 4 ===", flush=True)
    recs_gen = []
    for i in range(650):
        n = rng.choice([16, 24, 36, 50, 70, 96])
        tri_free = (i % 2 == 0)
        start = gen_general_start(n, rng, tri_free=tri_free, hub_frac=rng.choice([0.3, 0.45]), hub_deg=rng.choice([4, 5, 6]))
        mode = "keep_hubs" if (i % 3 != 0) else "uniform"
        g_crit = make_critical(start, rng, bias_mode=mode)
        if g_crit:
            rec = eval_theorem1(g_crit, verify_critical=True)
            if tri_free:
                assert rec["g"] >= 4
            recs_gen.append(rec)

    sum_gen = summarize_records("General g >= 3 & Tri-free g >= 4", recs_gen)
    results["family_C_general_and_g4"] = sum_gen
    print(json.dumps(sum_gen, indent=2), flush=True)

    # 4. Family D: Targeted Witness Perturbations & Adversarial Local Search
    print("\n=== Family D: Targeted Perturbations & Local Search on Sharp Witnesses ===", flush=True)
    adj5_264 = build_sharp_g5_witness_adj(k=24, seed=7)
    adj6_432 = build_sharp_bipartite_g6_witness_adj(k=16, seed=11)
    assert adj5_264 is not None and adj6_432 is not None

    base5_eval = eval_theorem1(adj5_264, verify_critical=True)
    base6_eval = eval_theorem1(adj6_432, verify_critical=True)
    assert base5_eval["slack"] == 0 and base5_eval["n"] == 264 and base5_eval["g"] == 5
    assert base6_eval["slack"] == 0 and base6_eval["n"] == 432 and base6_eval["g"] == 6 and base6_eval["bipartite"]
    print(f"  Base n=264 witness verified: {base5_eval}", flush=True)
    print(f"  Base n=432 witness verified: {base6_eval}", flush=True)

    adj5_132 = build_sharp_g5_witness_adj(k=12, seed=7) or adj5_264
    adj6_216 = build_sharp_bipartite_g6_witness_adj(k=8, seed=11) or adj6_432

    recs_pert5 = []
    for i in range(120):
        base = adj5_264 if i < 60 else adj5_132
        n_add = rng.choice([1, 2, 3, 5, 8, 12])
        mode = ("keep_hubs", "keep_high_delta", "uniform")[i % 3]
        g_crit = perturb_witness(base, target_girth=5, keep_bipartite=False, rng=rng, n_add=n_add, bias_mode=mode)
        if g_crit:
            recs_pert5.append(eval_theorem1(g_crit, verify_critical=True))

    recs_pert6 = []
    for i in range(120):
        base = adj6_432 if i < 60 else adj6_216
        n_add = rng.choice([1, 2, 3, 5, 8, 12])
        mode = ("keep_hubs", "keep_high_delta", "uniform")[i % 3]
        g_crit = perturb_witness(base, target_girth=6, keep_bipartite=True, rng=rng, n_add=n_add, bias_mode=mode)
        if g_crit:
            rec = eval_theorem1(g_crit, verify_critical=True)
            assert rec["bipartite"] and rec["g"] >= 6
            recs_pert6.append(rec)

    recs_ls = []
    for trial in range(12):
        is_bip = (trial % 2 == 0)
        if is_bip:
            cur = make_critical(gen_bipartite_g6_start(45, rng, hub_frac=0.45, hub_deg=5), rng, bias_mode="keep_hubs")
            tg = 6
        else:
            cur = make_critical(gen_girth5_start(90, rng, hub_frac=0.45, hub_deg=5), rng, bias_mode="keep_hubs")
            tg = 5
        if not cur:
            continue
        cur_ev = eval_theorem1(cur, verify_critical=True)
        recs_ls.append(cur_ev)
        best_score = (cur_ev["slack"], cur_ev["L_over_h"] if cur_ev["L_over_h"] is not None else 999.0)
        for _step in range(25):
            cand = perturb_witness(cur, target_girth=tg, keep_bipartite=is_bip, rng=rng, n_add=rng.choice([2, 3, 5]), bias_mode="keep_hubs")
            if not cand or len(cand) < 20:
                continue
            ev = eval_theorem1(cand, verify_critical=True)
            recs_ls.append(ev)
            score = (ev["slack"], ev["L_over_h"] if ev["L_over_h"] is not None else 999.0)
            if ev["h"] > 0 and score <= best_score:
                cur, cur_ev, best_score = cand, ev, score

    sum_pert5 = summarize_records("Perturbations of g=5 Sharp Witnesses (n=264, 132)", recs_pert5)
    sum_pert6 = summarize_records("Perturbations of Bipartite g=6 Sharp Witnesses (n=432, 216)", recs_pert6)
    sum_ls = summarize_records("Adversarial Local Search (g>=5 & Bipartite g>=6)", recs_ls)
    results["family_D_perturb_g5"] = sum_pert5
    results["family_D_perturb_bip_g6"] = sum_pert6
    results["family_D_local_search"] = sum_ls
    print(json.dumps(sum_pert5, indent=2), flush=True)
    print(json.dumps(sum_pert6, indent=2), flush=True)
    print(json.dumps(sum_ls, indent=2), flush=True)

    # 5. Power-of-2 Cycle Audit on n=264 (g=5) and n=432 (bipartite g=6) Sharp Witnesses
    print("\n=== Power-of-2 Cycle Audit on Sharp Witnesses (n=264 & n=432) ===", flush=True)
    pow2_report = {}
    for label, adj in [("sharp_g5_n264", adj5_264), ("sharp_bip_g6_n432", adj6_432)]:
        entry = {
            "n": len(adj),
            "girth": adj_girth(adj),
            "C4_exact": count_c4_exact_adj(adj),
            "C8_exact": count_c8_exact_adj(adj),
            "higher_pow2_witnesses": {},
        }
        for L_cyc in [16, 32, 64, 128, 256]:
            if L_cyc > len(adj):
                continue
            cyc = find_cycle_exact_len_dfs(adj, L_cyc, seed=100 + L_cyc, max_steps=150000)
            entry["higher_pow2_witnesses"][f"C{L_cyc}"] = {
                "found": cyc is not None,
                "witness_len": len(cyc) if cyc is not None else None,
            }
        pow2_report[label] = entry
        print(f"  {label}: {json.dumps(entry)}", flush=True)
    results["sharp_witness_pow2_cycles"] = pow2_report

    all_recs = recs_bip + recs_g5 + recs_gen + recs_pert5 + recs_pert6 + recs_ls
    total_summary = summarize_records("ALL FAMILIES COMBINED", all_recs)
    results["overall"] = total_summary
    results["elapsed_sec"] = round(time.time() - t0, 2)

    out_path = OUT_DIR / "fuzz_audit_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\n=== OVERALL ({results['elapsed_sec']}s) ===", flush=True)
    print(json.dumps(total_summary, indent=2), flush=True)
    print(f"Saved: {out_path}", flush=True)


if __name__ == "__main__":
    main()
