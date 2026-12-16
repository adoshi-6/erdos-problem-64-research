#!/usr/bin/env python3
"""
Stage B Experiments (B1, B2, B3, B4):
B1: Validate top-end solidity across ALL 2-connected C4-free 2-attachment cubic graphs
    H = K - e at n = 10, 12, 14, 16, split by:
      - 3-connected K vs 2-connected-only K (lambda(K) = 2)
      - non-bipartite H vs bipartite H
B2: Measure Delta = b - 2a = (max S_H + 1) - 2*(min S_H + 1) = max S_H - 2*min S_H - 1.
    Record exact smallest counterexamples to Delta >= 1 and Delta >= 0 (and check C8).
B3: Measure upper-half odd-length density:
      rho_top_odd = |{s in S_H : s odd, s > L/2}| / |{s in Z : s odd, L/2 < s <= L}|
    Save all outliers (< 1.0).
B4: Plug ONLY B1-B3 validated constraints into Z3 and find the smallest remaining model.
"""
import subprocess
import z3
from test_top_half_anatomy import parse_g6, is_2_connected, is_bipartite, compute_spectrum


def is_3_edge_connected(adj):
    """For a cubic graph, 3-connected <=> 3-edge-connected (no 2-edge-cut)."""
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    # Remove each pair of edges? Fast check: remove 1 edge, check if any bridge remains!
    # Even faster for n <= 16: check bridges in G - e via DFS
    for (eu, ev) in edges:
        # Check if G - (eu, ev) has a bridge (Tarjan's algorithm)
        disc = [-1] * n
        low = [0] * n
        timer = [0]
        has_bridge = [False]

        def dfs(u, p):
            disc[u] = low[u] = timer[0]
            timer[0] += 1
            for v in adj[u]:
                if (u == eu and v == ev) or (u == ev and v == eu):
                    continue
                if v == p:
                    continue
                if disc[v] != -1:
                    if disc[v] < low[u]:
                        low[u] = disc[v]
                else:
                    dfs(v, u)
                    if low[v] < low[u]:
                        low[u] = low[v]
                    if low[v] > disc[u]:
                        has_bridge[0] = True

        dfs(0, -1)
        if has_bridge[0] or any(d == -1 for d in disc):
            return False
    return True


def has_c8(adj):
    n = len(adj)
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            if len(path) == 8:
                if start in adj[cur]:
                    return True
                continue
            for nb in adj[cur]:
                if nb > start and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return False


def run_stage_b1_b2_b3():
    stats = {}  # key: (n, conn_label, bip_label)
    delta_outliers = []
    density_outliers = []
    top3_outliers = []

    for n, lim in [(10, None), (12, None), (14, None), (16, 269)]:
        cmd = ["wsl", "-d", "Debian", "nauty-geng", "-q", "-C", "-d3", "-D3", "-f", str(n)]
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
        g_cnt = 0
        for line in p.stdout:
            g_cnt += 1
            if lim and g_cnt > lim:
                break
            g6 = line.strip()
            adj = parse_g6(g6)
            conn = "3-conn" if is_3_edge_connected(adj) else "2-conn"
            edges = [(0, v) for v in adj[0]] if n >= 16 else [(u, v) for u in range(n) for v in adj[u] if u < v]
            for u, v in edges:
                a2 = [list(nb) for nb in adj]
                a2[u].remove(v); a2[v].remove(u)
                if not is_2_connected(a2):
                    continue
                bip = "bip" if is_bipartite(a2) else "nonbip"
                sp = compute_spectrum(a2, u, v)
                s = set(sp)
                a_s, L_s = sp[0], sp[-1]
                a_A, b_A = a_s + 1, L_s + 1
                delta = b_A - 2 * a_A  # = L_s - 2*a_s - 1

                # B1: top-3 solidity (nonbip: {L-2, L-1, L}; bip: {L-4, L-2, L})
                if bip == "nonbip":
                    top3_ok = ({L_s - 2, L_s - 1, L_s} <= s)
                else:
                    top3_ok = ({L_s - 4, L_s - 2, L_s} <= s)

                # B3: upper-half odd density: odd s with L/2 < s <= L
                odd_slots = [x for x in range(L_s // 2 + 1, L_s + 1) if x % 2 == 1]
                odd_hits = [x for x in odd_slots if x in s]
                rho_top_odd = len(odd_hits) / len(odd_slots) if odd_slots else 1.0

                key = (n, conn, bip)
                st = stats.setdefault(key, {
                    "tot": 0, "fail_top3": 0, "min_delta": 999,
                    "delta_lt_0": 0, "delta_eq_0": 0, "min_rho": 2.0, "rho_lt_1": 0
                })
                st["tot"] += 1
                if not top3_ok:
                    st["fail_top3"] += 1
                    if len(top3_outliers) < 8:
                        top3_outliers.append((n, conn, bip, g6, (u, v), sp))
                if delta < st["min_delta"]:
                    st["min_delta"] = delta
                if delta < 0:
                    st["delta_lt_0"] += 1
                    if len(delta_outliers) < 8:
                        delta_outliers.append((n, conn, bip, delta, has_c8(a2), g6, (u, v), sp))
                elif delta == 0:
                    st["delta_eq_0"] += 1
                if rho_top_odd < st["min_rho"]:
                    st["min_rho"] = rho_top_odd
                if rho_top_odd < 1.0:
                    st["rho_lt_1"] += 1
                    if len(density_outliers) < 8:
                        density_outliers.append((n, conn, bip, rho_top_odd, g6, (u, v), sp))
        p.terminate()

    print("=== B1 / B2 / B3 SUMMARY TABLE ===")
    print(f"{'n':>2s} | {'conn':6s} | {'bip':6s} | {'tot':>4s} | {'fail_top3':>9s} | {'min_Delta':>9s} | {'D<0':>4s} | {'D=0':>4s} | {'min_rho_odd':>11s} | {'rho<1':>5s}")
    print("-" * 86)
    for key in sorted(stats):
        n, conn, bip = key
        st = stats[key]
        print(f"{n:2d} | {conn:6s} | {bip:6s} | {st['tot']:4d} | {st['fail_top3']:9d} | {st['min_delta']:9d} | {st['delta_lt_0']:4d} | {st['delta_eq_0']:4d} | {st['min_rho']:11.3f} | {st['rho_lt_1']:5d}")

    print("\n=== B1 TOP-3 OUTLIERS (first 8) ===")
    for x in top3_outliers:
        print(f"  n={x[0]} {x[1]} {x[2]} g6={x[3]} e={x[4]} S={x[5]}")

    print("\n=== B2 DELTA < 0 OUTLIERS (first 8) ===")
    for x in delta_outliers:
        print(f"  n={x[0]} {x[1]} {x[2]} Delta={x[3]} has_C8={x[4]} g6={x[5]} e={x[6]} S={x[7]}")

    print("\n=== B3 UPPER-HALF ODD DENSITY < 1.0 OUTLIERS (first 8) ===")
    for x in density_outliers:
        print(f"  n={x[0]} {x[1]} {x[2]} rho={x[3]:.3f} g6={x[4]} e={x[5]} S={x[6]}")


def run_b4_z3():
    """B4: Test in Z3: top-3 solidity + max gap <= 2 + dual parity + upper-half odd density > 0.75
    + Delta >= 0 (b_i >= 2a_i) vs Delta >= 1 (b_i >= 2a_i + 1)."""
    print("\n=== B4: Z3 Test with ONLY B1-B3 Validated Constraints ===")
    POW2 = {4, 8, 16, 32, 64}
    for label, delta_min, require_top_odd_solid in [
        ("top3 + Delta>=0", 0, False),
        ("top3 + Delta>=1", 1, False),
        ("top3 + Delta>=0 + top_half_odd_100%", 0, True),
        ("top3 + Delta>=1 + top_half_odd_100%", 1, True),
    ]:
        sat_cnt, unsat_cnt = 0, 0
        ex = None
        for a1 in range(4, 10):
            for b1 in [2 * a1 + delta_min, 2 * a1 + delta_min + 1]:
                for a2 in range(a1, 14):
                    for b2 in [2 * a2 + delta_min, 2 * a2 + delta_min + 1]:
                        s = z3.Solver()
                        x1 = {v: z3.Bool(f"a1_{v}") for v in range(a1, b1 + 1)}
                        x2 = {v: z3.Bool(f"a2_{v}") for v in range(a2, b2 + 1)}
                        s.add(x1[a1], x1[b1], x1[b1 - 1], x1[b1 - 2])
                        s.add(x2[a2], x2[b2], x2[b2 - 1], x2[b2 - 2])
                        for v in range(a1, b1): s.add(z3.Or(x1[v], x1[v + 1]))
                        for v in range(a2, b2): s.add(z3.Or(x2[v], x2[v + 1]))
                        if require_top_odd_solid:
                            # In A = S + 1, odd s > L/2 corresponds to EVEN v in A with v > (b+1)/2
                            for v in range((b1 + 1) // 2 + 1, b1 + 1):
                                if v % 2 == 0: s.add(x1[v])
                            for v in range((b2 + 1) // 2 + 1, b2 + 1):
                                if v % 2 == 0: s.add(x2[v])
                        p1 = [x1[p] for p in POW2 if a1 <= p <= b1]
                        p2 = [x2[p] for p in POW2 if a2 <= p <= b2]
                        if not p1 or not p2: continue
                        s.add(z3.Or(p1), z3.Or(p2))
                        for u in range(a1, b1 + 1):
                            for p in POW2:
                                v = p - u
                                if a2 <= v <= b2:
                                    s.add(z3.Not(z3.And(x1[u], x2[v])))
                        if s.check() == z3.sat:
                            sat_cnt += 1
                            if ex is None:
                                m = s.model()
                                ex = ([v for v in range(a1, b1 + 1) if z3.is_true(m[x1[v]])],
                                      [v for v in range(a2, b2 + 1) if z3.is_true(m[x2[v]])])
                        else:
                            unsat_cnt += 1
        print(f"  {label:38s}: UNSAT={unsat_cnt:3d}, SAT={sat_cnt:3d} {f'ex={ex}' if ex else ''}", flush=True)


if __name__ == "__main__":
    run_stage_b1_b2_b3()
    run_b4_z3()
