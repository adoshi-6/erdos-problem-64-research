#!/usr/bin/env python3
"""
Stage A Experiment:
1. Test graph-realizability of Z3 countermodel S1 = A1 - 1 = {3, 5, 6, 8}
   (max=8, avoids 4 and 7) via CaDiCaL SAT on n = 10, 12, 14.
2. Census of real 3-connected non-bipartite C4-free cubic graphs K (H = K - uv)
   at n = 10, 12, 14, 16: check which structural invariants hold 100% of the time:
   - I1: L - 1 in S_H
   - I2: L - 2 in S_H
   - I3: {L-2, L-1, L} subset S_H
   - I4: No simultaneous bottom hole (a+1 missing) and top hole (L-1 missing)
   - I5: Max internal gap inside [a, L]
   - I6: Density |S_H| / (L - a + 1)
3. Plug any 100%-holding invariants back into Z3 to see if they kill Obstruction 2!
"""
import subprocess
import time
import z3
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from test_top_half_anatomy import parse_g6, is_2_connected, is_bipartite, compute_spectrum


def sat_realize_S1(n, timeout=8.0):
    """Can ANY 2-connected C4-free 2-attachment cubic graph H on n vertices have
    min S_H = 3, max S_H = 8, and avoid 4 and 7 (matching A1 = {4, 6, 7, 9})?"""
    t0 = time.time()
    evar = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 1, n):
            evar[(i, j)] = nxt
            nxt += 1

    def ev(i, j):
        return evar[(i, j)] if i < j else evar[(j, i)]

    clauses = [[-ev(0, 1)]]
    # Symmetry: N(0) = {2, 3}
    clauses.append([ev(0, 2)])
    clauses.append([ev(0, 3)])
    for j in range(4, n):
        clauses.append([-ev(0, j)])

    # Degree 2 for 1, degree 3 for 2..n-1
    lits1 = [ev(1, j) for j in range(n) if j != 1]
    enc = CardEnc.equals(lits=lits1, bound=2, top_id=nxt - 1, encoding=EncType.seqcounter)
    clauses.extend(enc.clauses); nxt = max(nxt, enc.nv + 1)
    for u in range(2, n):
        lits = [ev(u, j) for j in range(n) if j != u]
        enc = CardEnc.equals(lits=lits, bound=3, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses); nxt = max(nxt, enc.nv + 1)

    # Forbid C4
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    clauses.append([-ev(a, b), -ev(b, c), -ev(c, d), -ev(d, a)])
                    clauses.append([-ev(a, b), -ev(b, d), -ev(d, c), -ev(c, a)])
                    clauses.append([-ev(a, c), -ev(c, b), -ev(b, d), -ev(d, a)])

    # Forbid length-2 u-v path (since min S_1 = 3)
    clauses.append([-ev(1, 2)])
    clauses.append([-ev(1, 3)])
    # Require a length-3 u-v path: 0-2-4-1 (symmetry!)
    clauses.append([ev(2, 4)])
    clauses.append([ev(4, 1)])

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    while time.time() - t0 < timeout:
        if not solver.solve():
            solver.delete()
            return "UNSAT", iters
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        edges = []
        for (i, j), v in evar.items():
            if v in model:
                adj[i].append(j); adj[j].append(i)
                edges.append((i, j))
        # Find any u-v path of length in {4, 7} or >= 9!
        bad_p = None
        vis = [False] * n
        vis[0] = True
        path = [0]
        def dfs(cur, d):
            nonlocal bad_p
            if bad_p is not None:
                return
            if cur == 1:
                if d in (4, 7) or d >= 9:
                    bad_p = list(path)
                return
            if d >= 9:
                return
            for nb in adj[cur]:
                if not vis[nb]:
                    vis[nb] = True
                    path.append(nb)
                    dfs(nb, d + 1)
                    path.pop()
                    vis[nb] = False
        dfs(0, 0)
        if bad_p is not None:
            solver.add_clause([-ev(bad_p[k], bad_p[k + 1]) for k in range(len(bad_p) - 1)])
            continue
        if not is_2_connected(adj):
            solver.add_clause([-ev(i, j) for (i, j) in edges])
            continue
        solver.delete()
        return f"SAT (S={compute_spectrum(adj, 0, 1)})", iters
    solver.delete()
    return "TIMEOUT", iters


def census_invariants():
    print("\n=== PART 2: Real-Graph Invariants on 3-connected non-bipartite C4-free cubic H = K - e ===", flush=True)
    for n, lim in [(10, None), (12, None), (14, None), (16, 269)]:
        cmd = ["wsl", "-d", "Debian", "nauty-geng", "-q", "-C", "-d3", "-D3", "-f", str(n)]
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
        tot = 0
        fail_L1 = 0
        fail_L2 = 0
        fail_top3 = 0
        max_gap_seen = 0
        min_dens = 2.0
        g_cnt = 0
        for line in p.stdout:
            g_cnt += 1
            if lim and g_cnt > lim:
                break
            adj = parse_g6(line)
            edges = [(0, v) for v in adj[0]] if n >= 16 else [(u, v) for u in range(n) for v in adj[u] if u < v]
            for u, v in edges:
                a2 = [list(nb) for nb in adj]
                a2[u].remove(v); a2[v].remove(u)
                if not is_2_connected(a2) or is_bipartite(a2):
                    continue
                tot += 1
                sp = compute_spectrum(a2, u, v)
                a, L = sp[0], sp[-1]
                s = set(sp)
                if (L - 1) not in s: fail_L1 += 1
                if (L - 2) not in s: fail_L2 += 1
                if not ({L - 2, L - 1, L} <= s): fail_top3 += 1
                gaps = [sp[i + 1] - sp[i] for i in range(len(sp) - 1)]
                if gaps and max(gaps) > max_gap_seen:
                    max_gap_seen = max(gaps)
                dens = len(sp) / (L - a + 1)
                if dens < min_dens:
                    min_dens = dens
        p.terminate()
        print(f"  n={n:2d} (tot={tot:4d}): fail(L-1)={fail_L1}, fail(L-2)={fail_L2}, fail(top3)={fail_top3}, max_gap={max_gap_seen}, min_dens={min_dens:.3f}", flush=True)


def z3_test_with_top2_solidity():
    """Check if forcing {b_i - 1, b_i} subset A_i (i.e. L - 1 in S_H!) PLUS max gap <= 2,
    dual-parity, and b_i >= 2*a_i kills Obstruction 2 in Z3!"""
    print("\n=== PART 3: Z3 Test of Obstruction 2 WITH L-1 in S_H (no top-1 hole) ===", flush=True)
    POW2 = {4, 8, 16, 32, 64}
    sat_cnt = 0
    unsat_cnt = 0
    ex = None
    for a1 in range(4, 10):
        for b1 in [2 * a1, 2 * a1 + 1]:
            for a2 in range(a1, 14):
                for b2 in [2 * a2, 2 * a2 + 1]:
                    s = z3.Solver()
                    x1 = {v: z3.Bool(f"a1_{v}") for v in range(a1, b1 + 1)}
                    x2 = {v: z3.Bool(f"a2_{v}") for v in range(a2, b2 + 1)}
                    s.add(x1[a1], x1[b1], x1[b1 - 1])  # L-1 in S_H1!
                    s.add(x2[a2], x2[b2], x2[b2 - 1])  # L-1 in S_H2!
                    # Max gap <= 2
                    for v in range(a1, b1): s.add(z3.Or(x1[v], x1[v + 1]))
                    for v in range(a2, b2): s.add(z3.Or(x2[v], x2[v + 1]))
                    # Dual-parity (contains a pow2 and a pow2+1)
                    p1 = [x1[p] for p in POW2 if a1 <= p <= b1]
                    p2 = [x2[p] for p in POW2 if a2 <= p <= b2]
                    if not p1 or not p2: continue
                    s.add(z3.Or(p1), z3.Or(p2))
                    # Forbid A1 + A2 hitting POW2
                    for u in range(a1, b1 + 1):
                        for p in POW2:
                            v = p - u
                            if a2 <= v <= b2:
                                s.add(z3.Not(z3.And(x1[u], x2[v])))
                    if s.check() == z3.sat:
                        sat_cnt += 1
                        if ex is None:
                            m = s.model()
                            A1 = [v for v in range(a1, b1 + 1) if z3.is_true(m[x1[v]])]
                            A2 = [v for v in range(a2, b2 + 1) if z3.is_true(m[x2[v]])]
                            ex = (A1, A2)
                    else:
                        unsat_cnt += 1
    print(f"  With L-1 in S_H: UNSAT={unsat_cnt}, SAT={sat_cnt}", flush=True)
    if ex:
        print(f"  Surviving SAT example: A1={ex[0]}, A2={ex[1]}", flush=True)


if __name__ == "__main__":
    print("=== PART 1: Graph-Realizability of Z3 countermodel S1 = {3, 5, 6, 8} (A1 = {4, 6, 7, 9}) ===", flush=True)
    for n in [10, 12, 14]:
        st, it = sat_realize_S1(n, timeout=6.0)
        print(f"  n={n}: {st} (iters={it})", flush=True)
    census_invariants()
    z3_test_with_top2_solidity()
