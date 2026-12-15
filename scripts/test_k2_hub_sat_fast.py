import time
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def test_k2_hub_sat_fast(n, max_time=20):
    t0 = time.time()
    solver = Cadical153()
    edge_var = {}
    nxt = 1
    for u in range(n):
        for v in range(u + 1, n):
            edge_var[(u, v)] = nxt
            nxt += 1
    def E(u, v):
        return edge_var[(min(u, v), max(u, v))]

    h_var = {}
    for v in range(n):
        h_var[v] = nxt
        nxt += 1

    # Fixed roles: 0,1 = K2; 2 = h in H4; 3 = h_a in H; 4 = h_b in H; 5,6 = x,y in L
    for v in [0, 1, 5, 6]:
        solver.add_clause([-h_var[v]])
    for v in [2, 3, 4]:
        solver.add_clause([h_var[v]])

    # Minimal counterexample bound: |L| >= 2|H| + 4 => |H| <= (n - 4) // 3
    max_H = (n - 4) // 3
    # Symmetry break: among vertices 7..n-1, hubs come first (h_var[7] >= h_var[8] >= ...)
    for v in range(7, n - 1):
        solver.add_clause([-h_var[v + 1], h_var[v]])
    # Enforce |H| <= max_H
    if max_H < 3:
        return ("UNSAT(bound)", 0, 0.0, None)
    for v in range(7 + (max_H - 3), n):
        solver.add_clause([-h_var[v]])

    # Exact neighborhoods of 0, 1, 2
    req_edges = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (2, 6)}
    for u, v in req_edges:
        solver.add_clause([E(u, v)])
    for v in range(n):
        if v not in {0, 1, 2, 3}:
            solver.add_clause([-E(0, v)])
        if v not in {0, 1, 2, 4}:
            solver.add_clause([-E(1, v)])
        if v not in {0, 1, 2, 5, 6}:
            solver.add_clause([-E(2, v)])

    # H is independent
    for u in range(n):
        for v in range(u + 1, n):
            solver.add_clause([-h_var[u], -h_var[v], -E(u, v)])

    # Degree constraints
    for v in range(3, n):
        inc = [E(v, u) for u in range(n) if u != v]
        cnf_ge3 = CardEnc.atleast(lits=inc, bound=3, top_id=nxt - 1)
        nxt = max(nxt, cnf_ge3.nv + 1)
        for cl in cnf_ge3.clauses:
            solver.add_clause(cl)
        cnf_le3 = CardEnc.atmost(lits=inc, bound=3, top_id=nxt - 1)
        nxt = max(nxt, cnf_le3.nv + 1)
        for cl in cnf_le3.clauses:
            solver.add_clause([h_var[v]] + cl)
        cnf_ge4 = CardEnc.atleast(lits=inc, bound=4, top_id=nxt - 1)
        nxt = max(nxt, cnf_ge4.nv + 1)
        for cl in cnf_ge4.clauses:
            solver.add_clause([-h_var[v]] + cl)

    # Forbid all C4
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(a + 1, n):
                if c == b:
                    continue
                for d in range(c + 1, n):
                    if d == b:
                        continue
                    solver.add_clause([-E(a, c), -E(c, b), -E(b, d), -E(d, a)])

    iters = 0
    while time.time() - t0 < max_time:
        iters += 1
        if not solver.solve():
            return ("UNSAT", iters, time.time() - t0, None)
        model = set(l for l in solver.get_model() if l > 0)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        for (u, v), ev in edge_var.items():
            if ev in model:
                G.add_edge(u, v)

        # Check C8
        adj = [list(G.neighbors(u)) for u in range(n)]
        bad_c8 = []
        for start in range(n):
            stack = [(start, [start], 1 << start)]
            while stack and len(bad_c8) < 150:
                cur, path, mask = stack.pop()
                if len(path) == 8:
                    if start in adj[cur] and path[1] < path[-1]:
                        bad_c8.append(path)
                    continue
                for nb in adj[cur]:
                    if nb > start and not (mask & (1 << nb)):
                        stack.append((nb, path + [nb], mask | (1 << nb)))
            if len(bad_c8) >= 150:
                break
        if not bad_c8:
            return ("SAT", iters, time.time() - t0, G)
        for cyc in bad_c8:
            solver.add_clause([-E(cyc[i], cyc[(i + 1) % 8]) for i in range(8)])

    return ("TIMEOUT", iters, time.time() - t0, None)

for n in [14, 15, 16, 17, 18]:
    res, iters, dt, G = test_k2_hub_sat_fast(n, max_time=15)
    extra = ""
    if G is not None:
        H_nodes = [v for v in G.nodes() if G.degree(v) >= 4]
        L_nodes = [v for v in G.nodes() if G.degree(v) == 3]
        comps = sorted([len(c) for c in nx.connected_components(G.subgraph(L_nodes))])
        extra = f" | |H|={len(H_nodes)}, |L|={len(L_nodes)}, G[L]_comps={comps}, xy_edge={G.has_edge(5,6)}"
    print(f"n={n:2d} (C4,C8-free, |L|>=2|H|+4): {res:12s} in {iters:4d} iters ({dt:.2f}s){extra}")
