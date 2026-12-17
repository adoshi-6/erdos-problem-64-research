import time
import sys
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

def find_c8(n, adj):
    # Find any 8-cycle via DFS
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
    # Check connectivity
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
    # Fast DFS with remaining-distance pruning
    # Precompute BFS distance to v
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

    if dfs(u, target_len):
        return path
    return None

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

def solve_wc_instance(n, L, miss_x, time_limit=20.0):
    t0 = time.time()
    # Vertices 0..n-1. Fixed path P0: 0 - 1 - 2 - ... - L. Terminals u=0, v=L.
    # Edge variables: e_var[(i, j)] for 0 <= i < j < n, excluding (0, L)
    e_var = {}
    rev_var = {}
    nxt_v = 1
    for i in range(n):
        for j in range(i + 1, n):
            if i == 0 and j == L:
                continue
            e_var[(i, j)] = nxt_v
            rev_var[nxt_v] = (i, j)
            nxt_v += 1

    def ev(a, b):
        return e_var[(a, b)] if a < b else e_var[(b, a)]

    solver = Cadical195()

    # 1. Fix P0: 0-1-2-...-L
    for i in range(L):
        solver.add_clause([ev(i, i + 1)])

    # 2. Exact degree constraints: deg(0)=2, deg(L)=2, deg(other)=3
    top_id = nxt_v - 1
    for i in range(n):
        inc = [ev(i, j) for j in range(n) if j != i and not ((i == 0 and j == L) or (i == L and j == 0))]
        deg_req = 2 if (i == 0 or i == L) else 3
        cnf = CardEnc.equals(lits=inc, bound=deg_req, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses:
            solver.add_clause(cl)

    # 3. Eager C4-free: for every pair (a, b), at most 1 common neighbor
    # Use auxiliary variables c_{a,b,w} <-> (e(a,w) & e(b,w))? Even simpler: directly forbid 4-cycles
    # Actually at n<=28, direct 4-cycle clauses: for every 0<=a<b<n and c<d (disjoint from a,b) -> too many (~600k)?
    # Let's count: C(26,4)*3 = 44,850 clauses! Tiny and instant!
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    # 3 possible 4-cycles: (a,b,c,d), (a,b,d,c), (a,c,b,d)
                    for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                        edges_c = [(cyc[0], cyc[1]), (cyc[1], cyc[2]), (cyc[2], cyc[3]), (cyc[3], cyc[0])]
                        if any((min(x, y) == 0 and max(x, y) == L) for x, y in edges_c):
                            continue
                        solver.add_clause([-ev(x, y) for x, y in edges_c])

    iters = 0
    c8_blocks = 0
    path_blocks = 0
    cut_blocks = 0
    bip_blocks = 0

    while time.time() - t0 < time_limit:
        iters += 1
        if not solver.solve():
            solver.delete()
            return ("UNSAT", time.time() - t0, iters, c8_blocks, path_blocks, None)
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        for (i, j), v_id in e_var.items():
            if v_id in model:
                adj[i].append(j)
                adj[j].append(i)

        # Check 2-connectivity
        cut = find_cut_or_disc(n, adj)
        if cut is not None:
            cut_blocks += 1
            if cut[0] == 'disc':
                _, A, B = cut
                cl = [ev(a, b) for a in A for b in B if not (min(a, b) == 0 and max(a, b) == L)]
                solver.add_clause(cl)
            else:
                _, skip, A, B = cut
                cl = [ev(a, b) for a in A for b in B if not (min(a, b) == 0 and max(a, b) == L)]
                solver.add_clause(cl)
            continue

        # Check C8
        c8 = find_c8(n, adj)
        if c8 is not None:
            c8_blocks += 1
            cl = [-ev(c8[i], c8[(i + 1) % 8]) for i in range(8)]
            solver.add_clause(cl)
            continue

        # Check non-bipartite
        bip = check_bipartite(n, adj)
        if bip is not None:
            bip_blocks += 1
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

        # Check target missing path length miss_x
        p = find_uv_path_of_len(n, adj, 0, L, miss_x)
        if p is not None:
            path_blocks += 1
            cl = [-ev(p[i], p[i + 1]) for i in range(len(p) - 1)]
            solver.add_clause(cl)
            continue

        # FOUND A VALID COUNTEREXAMPLE TO "miss_x in S_H"!
        # Compute full spectrum (if n<=28, fast enough? Let's bound or compute exact)
        spec = full_spectrum(n, adj, 0, L)
        L_actual = max(spec)
        cstar = miss_x / L_actual if (miss_x % 2 == L_actual % 2) else -1.0
        # If L_actual has different parity from miss_x, block the longer path of length L_actual!
        if L_actual % 2 != miss_x % 2:
            p_long = find_uv_path_of_len(n, adj, 0, L, L_actual)
            if p_long is not None:
                path_blocks += 1
                solver.add_clause([-ev(p_long[i], p_long[i + 1]) for i in range(len(p_long) - 1)])
                continue
        solver.delete()
        edges_out = [(i, j) for (i, j), v_id in e_var.items() if v_id in model]
        return ("SAT", time.time() - t0, iters, c8_blocks, path_blocks, (L_actual, sorted(spec), edges_out))

    solver.delete()
    return ("TIMEOUT", time.time() - t0, iters, c8_blocks, path_blocks, None)

tests = [
    # (n, L, miss_x, time_limit)
    (22, 21, 11, 20.0),
    (22, 21, 9,  20.0),
    (22, 21, 7,  20.0),
    (22, 19, 9,  20.0),
    (22, 19, 7,  20.0),
    (24, 23, 13, 20.0),
    (24, 23, 11, 20.0),
    (24, 23, 9,  20.0),
    (24, 21, 11, 20.0),
    (24, 21, 9,  20.0),
    (24, 20, 10, 20.0),
    (24, 20, 8,  20.0),
    (26, 25, 13, 20.0),
    (26, 25, 11, 20.0),
    (26, 25, 9,  20.0),
    (26, 22, 10, 20.0),
    (26, 22, 8,  20.0),
]

for n, L, mx, tl in tests:
    res, dt, iters, c8b, pb, data = solve_wc_instance(n, L, mx, tl)
    if res == "SAT":
        L_act, spec, edges = data
        print(f"n={n:2d} L_fix={L:2d} miss={mx:2d} -> SAT in {dt:5.2f}s (iters={iters}, c8={c8b}, p={pb}) | L_act={L_act} c*={mx/L_act:.4f} spec={spec}")
        print(f"   WITNESS EDGES: {edges}")
        sys.stdout.flush()
    else:
        print(f"n={n:2d} L_fix={L:2d} miss={mx:2d} -> {res:7s} in {dt:5.2f}s (iters={iters}, c8={c8b}, p={pb})")
        sys.stdout.flush()
