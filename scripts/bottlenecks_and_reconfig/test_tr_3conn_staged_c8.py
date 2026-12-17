import time
import sys
import threading
from pysat.solvers import Glucose42 as SolverCls
from pysat.card import CardEnc, EncType

def solve_with_hard_timeout(solver, remaining):
    if remaining <= 0.05:
        return None
    solver.clear_interrupt()
    timer = threading.Timer(remaining, solver.interrupt)
    timer.start()
    try:
        res = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        solver.clear_interrupt()
    return res

def find_c8(n, adj):
    for s in range(n):
        stack = [(s, [s], 1 << s)]
        while stack:
            u, path, vis = stack.pop()
            if len(path) == 8:
                if s in adj[u]:
                    return path
                continue
            for v in adj[u]:
                if v > s and not (vis & (1 << v)):
                    stack.append((v, path + [v], vis | (1 << v)))
    return None

def find_2cut_in_K(n, adj, u_term, v_term):
    # Check 3-connectivity of K = H + (u_term, v_term)
    # First check connectivity / 1-cuts, then 2-cuts
    def bfs(forbid):
        start = 0
        while start in forbid:
            start += 1
        vis = {start}
        q = [start]
        while q:
            x = q.pop()
            for y in adj[x]:
                if y not in forbid and y not in vis:
                    vis.add(y); q.append(y)
            if x == u_term and v_term not in forbid and v_term not in vis:
                vis.add(v_term); q.append(v_term)
            if x == v_term and u_term not in forbid and u_term not in vis:
                vis.add(u_term); q.append(u_term)
        return vis

    vis = bfs(set())
    if len(vis) < n:
        return (vis, set(range(n)) - vis)
    for a in range(n):
        vis = bfs({a})
        if len(vis) < n - 1:
            return (vis, set(range(n)) - vis - {a})
    for a in range(n):
        for b in range(a + 1, n):
            vis = bfs({a, b})
            if len(vis) < n - 2:
                return (vis, set(range(n)) - vis - {a, b})
    return None

def check_bipartite(n, adj):
    col = [-1] * n
    for s in range(n):
        if col[s] != -1: continue
        col[s] = 0; q = [s]
        while q:
            u = q.pop()
            for v in adj[u]:
                if col[v] == -1: col[v] = 1 - col[u]; q.append(v)
                elif col[v] == col[u]: return None
    return ([i for i in range(n) if col[i] == 0], [i for i in range(n) if col[i] == 1])

def find_uv_path_of_len(n, adj, u, v, target_len):
    dist = [-1] * n; dist[v] = 0; q = [v]; qi = 0
    while qi < len(q):
        x = q[qi]; qi += 1
        for y in adj[x]:
            if dist[y] == -1: dist[y] = dist[x] + 1; q.append(y)
    if dist[u] == -1 or dist[u] > target_len: return None
    path = [u]; vis = 1 << u
    def dfs(cur, rem):
        nonlocal vis
        if rem == 1:
            if v in adj[cur]: path.append(v); return True
            return False
        for nxt in adj[cur]:
            if nxt != v and not (vis & (1 << nxt)):
                d = dist[nxt]
                if d != -1 and d <= rem - 1:
                    vis |= (1 << nxt); path.append(nxt)
                    if dfs(nxt, rem - 1): return True
                    path.pop(); vis &= ~(1 << nxt)
        return False
    return path if dfs(u, target_len) else None

def full_spectrum(n, adj, u, v):
    spec = set()
    def dfs(cur, length, vis):
        for nxt in adj[cur]:
            if nxt == v: spec.add(length + 1)
            elif not (vis & (1 << nxt)): dfs(nxt, length + 1, vis | (1 << nxt))
    dfs(u, 0, 1 << u)
    return spec

def solve_3conn_staged_tr(n, L, miss_x, time_limit=120.0):
    t0 = time.time()
    e_var = {}
    nxt_v = 1
    for i in range(n):
        for j in range(i + 1, n):
            if i == 0 and j == L: continue
            e_var[(i, j)] = nxt_v; nxt_v += 1

    def ev(a, b):
        return e_var[(a, b)] if a < b else e_var[(b, a)]

    def valid_chord(a, b):
        if a == b: return False
        if abs(a - b) == 1 and max(a, b) <= L: return False
        if min(a, b) == 0 and max(a, b) == L: return False
        return True

    solver = SolverCls()
    # 1. Fix P0: 0-1-...-L
    for i in range(L):
        solver.add_clause([ev(i, i + 1)])

    # 2. Exact degrees
    top_id = nxt_v - 1
    for i in range(n):
        inc = [ev(i, j) for j in range(n) if j != i and not ((i == 0 and j == L) or (i == L and j == 0))]
        deg_req = 2 if (i == 0 or i == L) else 3
        cnf = CardEnc.equals(lits=inc, bound=deg_req, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses: solver.add_clause(cl)

    # 3. Eager C4-free
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                        edges_c = [(cyc[0], cyc[1]), (cyc[1], cyc[2]), (cyc[2], cyc[3]), (cyc[3], cyc[0])]
                        if any((min(x, y) == 0 and max(x, y) == L) for x, y in edges_c): continue
                        solver.add_clause([-ev(x, y) for x, y in edges_c])

    # 4. STAGED EAGER C8 ON P0 (1-chord, 2-chord, and 3-chord C8's)
    staged_c8 = 0
    # 4a. 1-chord C8: (i, i+7)
    for i in range(L - 6):
        if valid_chord(i, i + 7):
            solver.add_clause([-ev(i, i + 7)])
            staged_c8 += 1
    # 4b. 2-chord C8: two disjoint path segments [i1, j1], [i2, j2] with (j1-i1)+(j2-i2) = 6
    for i1 in range(L + 1):
        for len1 in range(0, 7):
            j1 = i1 + len1
            if j1 > L: break
            len2 = 6 - len1
            for i2 in range(j1 + 1, L + 1 - len2):
                j2 = i2 + len2
                # Closing 1: (i1, i2) and (j1, j2)
                if valid_chord(i1, i2) and valid_chord(j1, j2):
                    if not (i1 == j1 and i2 == j2):
                        solver.add_clause([-ev(i1, i2), -ev(j1, j2)])
                        staged_c8 += 1
                # Closing 2: (i1, j2) and (j1, i2)
                if valid_chord(i1, j2) and valid_chord(j1, i2):
                    if len1 > 0 and len2 > 0:
                        solver.add_clause([-ev(i1, j2), -ev(j1, i2)])
                        staged_c8 += 1
    # 4c. 3-chord C8: three disjoint path segments with total length 5
    # Enumerate segments [a1,b1], [a2,b2], [a3,b3] with b1<a2, b2<a3, sum len = 5
    segs_by_len = {l: [(i, i + l) for i in range(L + 1 - l)] for l in range(6)}
    for l1 in range(6):
        for l2 in range(6 - l1):
            l3 = 5 - l1 - l2
            for a1, b1 in segs_by_len[l1]:
                for a2, b2 in segs_by_len[l2]:
                    if a2 <= b1: continue
                    for a3, b3 in segs_by_len[l3]:
                        if a3 <= b2: continue
                        # Orientations of seg 2 and seg 3: (u2,v2) in {(a2,b2),(b2,a2)}, (u3,v3) in {(a3,b3),(b3,a3)}
                        o2 = [(a2, b2)] if l2 == 0 else [(a2, b2), (b2, a2)]
                        o3 = [(a3, b3)] if l3 == 0 else [(a3, b3), (b3, a3)]
                        for u2, v2 in o2:
                            if not valid_chord(b1, u2): continue
                            for u3, v3 in o3:
                                if valid_chord(v2, u3) and valid_chord(v3, a1):
                                    solver.add_clause([-ev(b1, u2), -ev(v2, u3), -ev(v3, a1)])
                                    staged_c8 += 1

    iters = 0; c8b = 0; pb = 0; cutb = 0
    while time.time() - t0 < time_limit:
        iters += 1
        sat_res = solve_with_hard_timeout(solver, time_limit - (time.time() - t0))
        if sat_res is None:
            solver.delete()
            return ("TIMEOUT", time.time() - t0, staged_c8, iters, c8b, pb, cutb, None)
        if not sat_res:
            solver.delete()
            return ("UNSAT", time.time() - t0, staged_c8, iters, c8b, pb, cutb, None)
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        for (i, j), vid in e_var.items():
            if vid in model:
                adj[i].append(j); adj[j].append(i)

        # Residual C8 check
        c8 = find_c8(n, adj)
        if c8 is not None:
            c8b += 1
            solver.add_clause([-ev(c8[i], c8[(i + 1) % 8]) for i in range(8)])
            continue

        # 3-connectivity of K = H + uv
        cut = find_2cut_in_K(n, adj, 0, L)
        if cut is not None:
            cutb += 1
            S1, S2 = cut
            solver.add_clause([ev(x, y) for x in S1 for y in S2 if not (min(x, y) == 0 and max(x, y) == L)])
            continue

        # Non-bipartite
        bip = check_bipartite(n, adj)
        if bip is not None:
            A, B = bip
            cl = []
            for grp in (A, B):
                for i1 in range(len(grp)):
                    for i2 in range(i1 + 1, len(grp)):
                        x, y = grp[i1], grp[i2]
                        if not (min(x, y) == 0 and max(x, y) == L): cl.append(ev(x, y))
            solver.add_clause(cl)
            continue

        # Target missing length
        p = find_uv_path_of_len(n, adj, 0, L, miss_x)
        if p is not None:
            pb += 1
            solver.add_clause([-ev(p[i], p[i + 1]) for i in range(len(p) - 1)])
            continue

        spec = full_spectrum(n, adj, 0, L)
        par = miss_x % 2
        vals = [x for x in spec if x % 2 == par]
        Lp = max(vals); ap = Lp
        while (ap - 2) in spec: ap -= 2
        sl = Lp - 2 * ap
        if sl <= 0:
            edges = [(i, j) for (i, j), vid in e_var.items() if vid in model]
            solver.delete()
            return ("SAT_TR_VIOL", time.time() - t0, staged_c8, iters, c8b, pb, cutb, (Lp, ap, sl, sorted(spec), edges))
        else:
            pl = find_uv_path_of_len(n, adj, 0, L, Lp)
            if pl is not None:
                pb += 1
                solver.add_clause([-ev(pl[i], pl[i + 1]) for i in range(len(pl) - 1)])
                continue
            solver.delete()
            return ("SAT_NO_VIOL", time.time() - t0, staged_c8, iters, c8b, pb, cutb, (Lp, ap, sl, sorted(spec), []))

    solver.delete()
    return ("TIMEOUT", time.time() - t0, staged_c8, iters, c8b, pb, cutb, None)

print("=== STEP 4: STAGED-C8 3-CONNECTED NON-BIPARTITE CORE TR FALSIFIER ===")
tests = [
    (24, 23, 11, 45.0),
    (26, 25, 11, 60.0),
    (28, 27, 13, 60.0),
    (28, 25, 11, 60.0),
    (30, 29, 13, 60.0),
]
for n, L, mx, tl in tests:
    res, dt, sc8, it, c8b, pb, cutb, data = solve_3conn_staged_tr(n, L, mx, tl)
    if res.startswith("SAT"):
        Lp, ap, sl, spec, edges = data
        print(f"  n={n} L={L} miss={mx} -> {res} in {dt:.2f}s (staged_c8={sc8}, iters={it}, res_c8={c8b}, p={pb}, cut={cutb}) | Lp={Lp} ap={ap} slack={sl} spec={spec}")
        print(f"    WITNESS EDGES: {edges}")
    else:
        print(f"  n={n} L={L} miss={mx} -> {res:7s} in {dt:.2f}s (staged_c8={sc8}, iters={it}, res_c8={c8b}, p={pb}, cut={cutb})")
    sys.stdout.flush()
