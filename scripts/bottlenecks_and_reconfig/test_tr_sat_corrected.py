import time
import sys
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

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

def find_cut_or_disc(n, adj):
    def bfs(skip=-1):
        start = 1 if skip == 0 else 0
        vis = {start}
        q = [start]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v != skip and v not in vis:
                    vis.add(v)
                    q.append(v)
        return vis
    vis = bfs(-1)
    if len(vis) < n:
        return ('disc', vis, set(range(n)) - vis)
    for skip in range(n):
        vis = bfs(skip)
        if len(vis) < n - 1:
            return ('cut', skip, vis, set(range(n)) - vis - {skip})
    return None

def check_bipartite(n, adj):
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
                    return None
    A = [i for i in range(n) if col[i] == 0]
    B = [i for i in range(n) if col[i] == 1]
    return (A, B)

def find_uv_path_of_len(n, adj, u, v, target_len):
    dist = [-1] * n
    dist[v] = 0
    q = [v]
    qi = 0
    while qi < len(q):
        x = q[qi]; qi += 1
        for y in adj[x]:
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                q.append(y)
    if dist[u] == -1 or dist[u] > target_len:
        return None
    path = [u]
    vis = 1 << u
    def dfs(cur, rem):
        nonlocal vis
        if rem == 1:
            if v in adj[cur]:
                path.append(v)
                return True
            return False
        for nxt in adj[cur]:
            if nxt != v and not (vis & (1 << nxt)):
                d = dist[nxt]
                if d != -1 and d <= rem - 1:
                    vis |= (1 << nxt)
                    path.append(nxt)
                    if dfs(nxt, rem - 1):
                        return True
                    path.pop()
                    vis &= ~(1 << nxt)
        return False
    return path if dfs(u, target_len) else None

def full_spectrum(n, adj, u, v):
    spec = set()
    def dfs(cur, length, vis):
        for nxt in adj[cur]:
            if nxt == v:
                spec.add(length + 1)
            elif not (vis & (1 << nxt)):
                dfs(nxt, length + 1, vis | (1 << nxt))
    dfs(u, 0, 1 << u)
    return spec

def solve_tr_violator(n, L, miss_x, time_limit=120.0):
    t0 = time.time()
    e_var = {}
    nxt_v = 1
    for i in range(n):
        for j in range(i + 1, n):
            if i == 0 and j == L:
                continue
            e_var[(i, j)] = nxt_v
            nxt_v += 1

    def ev(a, b):
        return e_var[(a, b)] if a < b else e_var[(b, a)]

    solver = Cadical195()
    for i in range(L):
        solver.add_clause([ev(i, i + 1)])

    top_id = nxt_v - 1
    for i in range(n):
        inc = [ev(i, j) for j in range(n) if j != i and not ((i == 0 and j == L) or (i == L and j == 0))]
        deg_req = 2 if (i == 0 or i == L) else 3
        cnf = CardEnc.equals(lits=inc, bound=deg_req, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses:
            solver.add_clause(cl)

    # Eager C4-free via auxiliary common-neighbor variables? No, at n<=30 C(30,4)*3=82,215 clauses — fast!
    # Even faster: at most 1 common neighbor per pair (a, b) via pairwise encoding (only C(n,2)*C(n-2,2)/2? Same!)
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                        edges_c = [(cyc[0], cyc[1]), (cyc[1], cyc[2]), (cyc[2], cyc[3]), (cyc[3], cyc[0])]
                        if any((min(x, y) == 0 and max(x, y) == L) for x, y in edges_c):
                            continue
                        solver.add_clause([-ev(x, y) for x, y in edges_c])

    iters = 0
    c8b = 0
    pb = 0
    while time.time() - t0 < time_limit:
        iters += 1
        if not solver.solve():
            solver.delete()
            return ("UNSAT", time.time() - t0, iters, c8b, pb, None)
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        for (i, j), v_id in e_var.items():
            if v_id in model:
                adj[i].append(j)
                adj[j].append(i)

        cut = find_cut_or_disc(n, adj)
        if cut is not None:
            if cut[0] == 'disc':
                _, A, B = cut
            else:
                _, _, A, B = cut
            solver.add_clause([ev(a, b) for a in A for b in B if not (min(a, b) == 0 and max(a, b) == L)])
            continue

        c8 = find_c8(n, adj)
        if c8 is not None:
            c8b += 1
            solver.add_clause([-ev(c8[i], c8[(i + 1) % 8]) for i in range(8)])
            continue

        bip = check_bipartite(n, adj)
        if bip is not None:
            A, B = bip
            cl = []
            for grp in (A, B):
                for idx1 in range(len(grp)):
                    for idx2 in range(idx1 + 1, len(grp)):
                        x, y = grp[idx1], grp[idx2]
                        if not (min(x, y) == 0 and max(x, y) == L):
                            cl.append(ev(x, y))
            solver.add_clause(cl)
            continue

        p = find_uv_path_of_len(n, adj, 0, L, miss_x)
        if p is not None:
            pb += 1
            solver.add_clause([-ev(p[i], p[i + 1]) for i in range(len(p) - 1)])
            continue

        # Found candidate! Check exact per-parity TR slack for parity(miss_x)
        spec = full_spectrum(n, adj, 0, L)
        par = miss_x % 2
        vals = [x for x in spec if x % 2 == par]
        Lp = max(vals)
        ap = Lp
        while (ap - 2) in spec:
            ap -= 2
        slack = Lp - 2 * ap
        if slack <= 0:
            solver.delete()
            edges_out = [(i, j) for (i, j), v_id in e_var.items() if v_id in model]
            return ("SAT_TR_VIOL", time.time() - t0, iters, c8b, pb, (Lp, ap, slack, sorted(spec), edges_out))
        else:
            # L_actual grew larger than L, making slack > 0; block that longer path!
            p_long = find_uv_path_of_len(n, adj, 0, L, Lp)
            if p_long is not None:
                pb += 1
                solver.add_clause([-ev(p_long[i], p_long[i + 1]) for i in range(len(p_long) - 1)])
                continue
            solver.delete()
            return ("SAT_NO_VIOL", time.time() - t0, iters, c8b, pb, (Lp, ap, slack, sorted(spec), []))

    solver.delete()
    return ("TIMEOUT", time.time() - t0, iters, c8b, pb, None)

# Exact corrected TR threshold: miss_x >= (L - 4)/2 so L - 2*(miss_x + 2) <= 0
tests = [
    (26, 25, 11, 120.0),  # L=25, a>=13, slack <= -1
    (28, 27, 13, 120.0),  # L=27, a>=15, slack <= -3
    (28, 25, 11, 120.0),  # L=25 (non-Ham), a>=13, slack <= -1
    (28, 24, 10, 120.0),  # L=24 (non-Ham), a>=12, slack <= 0
    (30, 29, 13, 120.0),  # L=29, a>=15, slack <= -1
    (30, 26, 12, 120.0),  # L=26 (non-Ham), a>=14, slack <= -2
]

for n, L, mx, tl in tests:
    res, dt, iters, c8b, pb, data = solve_tr_violator(n, L, mx, tl)
    if res.startswith("SAT"):
        Lp, ap, sl, spec, edges = data
        print(f"n={n:2d} L_fix={L:2d} miss={mx:2d} -> {res} in {dt:6.2f}s (iters={iters}, c8={c8b}, p={pb}) | Lp={Lp} ap={ap} slack={sl} spec={spec}")
        print(f"   WITNESS EDGES: {edges}")
        sys.stdout.flush()
    else:
        print(f"n={n:2d} L_fix={L:2d} miss={mx:2d} -> {res:7s} in {dt:6.2f}s (iters={iters}, c8={c8b}, p={pb})")
        sys.stdout.flush()
