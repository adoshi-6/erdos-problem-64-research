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

def find_cut_or_disc(n, adj):
    def bfs(skip=-1):
        start = 1 if skip == 0 else 0
        vis = {start}
        q = [start]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v != skip and v not in vis:
                    vis.add(v); q.append(v)
        return vis
    vis = bfs(-1)
    if len(vis) < n:
        return ('disc', vis, set(range(n)) - vis)
    for skip in range(n):
        vis = bfs(skip)
        if len(vis) < n - 1:
            return ('cut', skip, vis, set(range(n)) - vis - {skip})
    return None

# ======================================================================
# STEP 1: Close dist=3 bipartite {C4, C8}-free 2-att gadget hole at n=26, 28
# ======================================================================
def solve_bip_dist3(n, time_limit=90.0):
    t0 = time.time()
    # Bipartition: A = even (0,2,...,n-2), B = odd (1,3,...,n-1)
    # Terminals: u = 0 (in A), v = 3 (in B), no edge (0, 3)
    # Forced dist(0, 3) = 3 path: 0 - 1 - 2 - 3
    # Symmetry breaking around 0-1-2-3:
    #   deg(0)=2 -> N(0) = {1, 5}
    #   deg(3)=2 -> N(3) = {2, 4} (4 != 0 since no edge (0,3))
    #   deg(1)=3 -> N(1) = {0, 2, 6} (6 != 4 else 1-4-3-2-1 is C4!)
    #   deg(2)=3 -> N(2) = {1, 3, 7} (7 != 5 else 0-5-2-1-0 is C4!)
    A = list(range(0, n, 2))
    B = list(range(1, n, 2))
    e_var = {}
    nxt = 1
    for a in A:
        for b in B:
            if a == 0 and b == 3:
                continue
            e_var[(a, b)] = nxt
            nxt += 1

    def ev(a, b):
        if a % 2 == 1:
            a, b = b, a
        return e_var[(a, b)]

    solver = SolverCls()
    # Fix local dist=3 tree
    forced = [(0, 1), (1, 2), (2, 3), (0, 5), (3, 4), (1, 6), (2, 7)]
    for x, y in forced:
        solver.add_clause([ev(x, y)])

    # Exact degrees
    top_id = nxt - 1
    for a in A:
        inc = [ev(a, b) for b in B if not (a == 0 and b == 3)]
        deg = 2 if a == 0 else 3
        cnf = CardEnc.equals(lits=inc, bound=deg, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses: solver.add_clause(cl)
    for b in B:
        inc = [ev(a, b) for a in A if not (a == 0 and b == 3)]
        deg = 2 if b == 3 else 3
        cnf = CardEnc.equals(lits=inc, bound=deg, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses: solver.add_clause(cl)

    # Eager C4-free: for every pair (a1<a2 in A) and (b1<b2 in B), forbid 4-cycle
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            a1, a2 = A[i], A[j]
            for k in range(len(B)):
                for l in range(k + 1, len(B)):
                    b1, b2 = B[k], B[l]
                    if (a1 == 0 and (b1 == 3 or b2 == 3)) or (a2 == 0 and (b1 == 3 or b2 == 3)):
                        continue
                    solver.add_clause([-ev(a1, b1), -ev(a1, b2), -ev(a2, b1), -ev(a2, b2)])

    iters = 0
    c8b = 0
    while time.time() - t0 < time_limit:
        iters += 1
        sat_res = solve_with_hard_timeout(solver, time_limit - (time.time() - t0))
        if sat_res is None:
            solver.delete()
            return ("TIMEOUT", time.time() - t0, iters, c8b, None)
        if not sat_res:
            solver.delete()
            return ("UNSAT", time.time() - t0, iters, c8b, None)
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        for (a, b), vid in e_var.items():
            if vid in model:
                adj[a].append(b); adj[b].append(a)
        cut = find_cut_or_disc(n, adj)
        if cut is not None:
            S1 = cut[1] if cut[0] == 'disc' else cut[2]
            S2 = cut[2] if cut[0] == 'disc' else cut[3]
            cl = []
            for x in S1:
                for y in S2:
                    if (x % 2) != (y % 2) and not (min(x, y) == 0 and max(x, y) == 3):
                        cl.append(ev(x, y))
            solver.add_clause(cl)
            continue
        c8 = find_c8(n, adj)
        if c8 is not None:
            c8b += 1
            solver.add_clause([-ev(c8[i], c8[(i + 1) % 8]) for i in range(8)])
            continue
        edges = [(a, b) for (a, b), vid in e_var.items() if vid in model]
        solver.delete()
        return ("SAT", time.time() - t0, iters, c8b, edges)
    solver.delete()
    return ("TIMEOUT", time.time() - t0, iters, c8b, None)

print("=== STEP 1: BIPARTITE dist(u,v)=3 {C4,C8}-FREE 2-ATT GADGETS AT n=26, 28 ===")
for n in (26, 28):
    res, dt, it, c8b, edges = solve_bip_dist3(n, time_limit=30.0)
    print(f"  n={n} dist=3 -> {res} in {dt:.2f}s (iters={it}, c8={c8b})")
    if edges:
        print(f"    WITNESS EDGES ({len(edges)}): {edges}")
    sys.stdout.flush()

# ======================================================================
# STEP 2: Tutte 12-cage (n=126, girth 12) odd u-v path spectrum check
# ======================================================================
print("\n=== STEP 2: TUTTE 12-CAGE (n=126, GIRTH 12) SPECTRUM PROBE ===")
lcf = [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17] * 7
n126 = 126
adj126 = [set() for _ in range(n126)]
for i in range(n126):
    adj126[i].add((i + 1) % n126)
    adj126[(i + 1) % n126].add(i)
    j = (i + lcf[i]) % n126
    adj126[i].add(j)
    adj126[j].add(i)

degs126 = set(len(adj126[i]) for i in range(n126))
# Verify girth via BFS
girth126 = 999
for s in range(n126):
    dist = [-1] * n126
    par = [-1] * n126
    dist[s] = 0
    q = [s]; qi = 0
    while qi < len(q):
        u = q[qi]; qi += 1
        for v in adj126[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1; par[v] = u; q.append(v)
            elif par[u] != v:
                girth126 = min(girth126, dist[u] + dist[v] + 1)
print(f"  Tutte 12-cage verified: n={n126}, degs={degs126}, girth={girth126}")

# Remove edge (0, 1) and test odd lengths in [11, 13, ..., 125] via randomized DFS + Posa-style search
adj_me = [list(adj126[i]) for i in range(n126)]
adj_me[0].remove(1); adj_me[1].remove(0)

# Fast randomized DFS + targeted meet-in-the-middle / backtracking for each odd length in [11..125]
import random
random.seed(42)
found_lens = set()
# Precompute BFS distance to 1 in G - (0,1)
d1 = [-1] * n126; d1[1] = 0; q = [1]; qi = 0
while qi < len(q):
    u = q[qi]; qi += 1
    for v in adj_me[u]:
        if d1[v] == -1: d1[v] = d1[u] + 1; q.append(v)
print(f"  dist_{{G-e}}(0, 1) = {d1[0]}")

# For each target odd length L_t in [11..125], run bounded randomized DFS
def search_tutte_len(Lt):
    for attempt in range(40):
        steps = 0
        vis = [False] * n126
        vis[0] = True
        def rec(u, depth):
            nonlocal steps
            steps += 1
            if steps > 15000:
                return False
            rem = Lt - depth
            if rem == 1:
                return 1 in adj_me[u]
            nbrs = [v for v in adj_me[u] if v != 1 and not vis[v] and d1[v] <= rem - 1]
            random.shuffle(nbrs)
            for v in nbrs:
                vis[v] = True
                if rec(v, depth + 1):
                    return True
                vis[v] = False
                if steps > 15000:
                    return False
            return False
        if rec(0, 0):
            return True
    return False

missing = []
for Lt in range(11, 126, 2):
    if search_tutte_len(Lt):
        found_lens.add(Lt)
    else:
        missing.append(Lt)

print(f"  Odd lengths in [11..125] found: {len(found_lens)} / 58")
print(f"  Unfound odd lengths (if any): {missing}")
sys.stdout.flush()

# ======================================================================
# STEP 3: Smallest girth-6 {C4, C8}-free bipartite cubic graph (n >= 30)
# ======================================================================
def solve_girth6_c8free_bip(n, time_limit=60.0):
    t0 = time.time()
    A = list(range(0, n, 2))
    B = list(range(1, n, 2))
    e_var = {}
    nxt = 1
    for a in A:
        for b in B:
            e_var[(a, b)] = nxt
            nxt += 1
    def ev(a, b):
        if a % 2 == 1: a, b = b, a
        return e_var[(a, b)]

    solver = SolverCls()
    # Fix a 6-cycle 0-1-2-3-4-5-0 and its 6 distinct outward neighbors 6..11 (no C4 means all 6 distinct!)
    # 0(A)-7(B), 1(B)-6(A), 2(A)-9(B), 3(B)-8(A), 4(A)-11(B), 5(B)-10(A)
    forced = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,7),(1,6),(2,9),(3,8),(4,11),(5,10)]
    for x, y in forced:
        solver.add_clause([ev(x, y)])

    top_id = nxt - 1
    for a in A:
        inc = [ev(a, b) for b in B]
        cnf = CardEnc.equals(lits=inc, bound=3, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses: solver.add_clause(cl)
    for b in B:
        inc = [ev(a, b) for a in A]
        cnf = CardEnc.equals(lits=inc, bound=3, top_id=top_id, encoding=EncType.seqcounter)
        top_id = cnf.nv
        for cl in cnf.clauses: solver.add_clause(cl)

    # Eager C4-free
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            a1, a2 = A[i], A[j]
            for k in range(len(B)):
                for l in range(k + 1, len(B)):
                    b1, b2 = B[k], B[l]
                    solver.add_clause([-ev(a1, b1), -ev(a1, b2), -ev(a2, b1), -ev(a2, b2)])

    # Forbid edges between {6,8,10} and {7,9,11} that immediately close C8 with the 6-cycle!
    # Wait: e.g. 6-1-0-7-6 is C4 (already forbidden); 6-1-2-3-4-5-0-7 -> wait: 6-1-2-9 and 6-11?
    # Let's let lazy C8 handle C8, and check connectivity
    iters = 0; c8b = 0
    while time.time() - t0 < time_limit:
        iters += 1
        sat_res = solve_with_hard_timeout(solver, time_limit - (time.time() - t0))
        if sat_res is None:
            solver.delete()
            return ("TIMEOUT", time.time() - t0, iters, c8b, None)
        if not sat_res:
            solver.delete()
            return ("UNSAT", time.time() - t0, iters, c8b, None)
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        for (a, b), vid in e_var.items():
            if vid in model:
                adj[a].append(b); adj[b].append(a)
        # Connected check
        vis = {0}; q = [0]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in vis: vis.add(v); q.append(v)
        if len(vis) < n:
            S1 = vis; S2 = set(range(n)) - vis
            solver.add_clause([ev(x, y) for x in S1 for y in S2 if (x % 2) != (y % 2)])
            continue
        c8 = find_c8(n, adj)
        if c8 is not None:
            c8b += 1
            solver.add_clause([-ev(c8[i], c8[(i + 1) % 8]) for i in range(8)])
            continue
        edges = [(a, b) for (a, b), vid in e_var.items() if vid in model]
        solver.delete()
        return ("SAT", time.time() - t0, iters, c8b, edges)
    solver.delete()
    return ("TIMEOUT", time.time() - t0, iters, c8b, None)

print("\n=== STEP 3: SMALLEST GIRTH-6 {C4, C8}-FREE BIPARTITE CUBIC GRAPH (n=30..38) ===")
for n in (30, 32, 34, 36, 38):
    res, dt, it, c8b, edges = solve_girth6_c8free_bip(n, time_limit=25.0)
    print(f"  n={n} girth-6 { '{C4,C8}' }-free bip -> {res} in {dt:.2f}s (iters={it}, c8={c8b})")
    if edges:
        print(f"    FOUND AT n={n}! edges({len(edges)}): {edges}")
        break
    sys.stdout.flush()
