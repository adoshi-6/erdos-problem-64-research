import time
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc

# Designed Disproof Track: Search for a {C4, C8}-free 2-attachment cubic gadget K on n vertices
# with terminals u=0, v=1 (deg 2, non-adjacent), internal 2..n-1 (deg 3),
# min S_K >= a, and max S_K <= 2*a (which requires K to have NO u-v path of length > 2*a!).
# Recall: Theorem 2(6) requires n >= 2*a + 2.
# At n = 22, max possible a is 10 (giving 2*a = 20 < n-1 = 21 -> non-Hamiltonian deficit >= 1!).
# Wait: at a = 7, 2*a = 14 (needs NO u-v path of length >= 15, AND dist(u, v) >= 7!).
# Let's test if a {C4, C8}-free 2-attachment cubic gadget K with dist(u, v) >= a exists at n = 18, 20, 22!

def search_ring_gadget(n, a_min, max_time=15):
    """
    Search for a 2-connected {C4, C8}-free 2-attachment cubic gadget K on n vertices
    (u=0, v=1 of deg 2, 2..n-1 of deg 3, 0-1 not an edge) with dist_K(0, 1) >= a_min.
    If found, compute exact min S_K and max S_K!
    """
    t0 = time.time()
    solver = Cadical153()
    evar = {}
    nxt = 1
    for u in range(n):
        for v in range(u + 1, n):
            evar[(u, v)] = nxt
            nxt += 1
    def E(u, v):
        return evar[(min(u, v), max(u, v))]

    # 0-1 not an edge
    solver.add_clause([-E(0, 1)])
    # Fix N(0) = {2, 3} and N(1) = {4, 5} (since dist(0, 1) >= 3)
    for w in (2, 3): solver.add_clause([E(0, w)])
    for w in range(4, n): solver.add_clause([-E(0, w)])
    for w in (4, 5): solver.add_clause([E(1, w)])
    for w in range(n):
        if w not in (1, 4, 5): solver.add_clause([-E(1, w)])

    # Degrees: 2..n-1 have degree 3
    for u in range(2, n):
        inc = [E(u, v) for v in range(n) if v != u]
        cnf1 = CardEnc.atleast(lits=inc, bound=3, top_id=nxt - 1)
        nxt = max(nxt, cnf1.nv + 1)
        for cl in cnf1.clauses: solver.add_clause(cl)
        cnf2 = CardEnc.atmost(lits=inc, bound=3, top_id=nxt - 1)
        nxt = max(nxt, cnf2.nv + 1)
        for cl in cnf2.clauses: solver.add_clause(cl)

    # Forbid C4 directly
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(a + 1, n):
                if c == b: continue
                for d in range(c + 1, n):
                    if d == b: continue
                    solver.add_clause([-E(a, c), -E(c, b), -E(b, d), -E(d, a)])

    # Forbid u-v paths of length < a_min via CEGAR, plus C8 via CEGAR
    iters = 0
    while time.time() - t0 < max_time:
        iters += 1
        if not solver.solve():
            return ("UNSAT", iters, time.time() - t0, None)
        model = set(l for l in solver.get_model() if l > 0)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        for (u, v), ev in evar.items():
            if ev in model:
                G.add_edge(u, v)
        if not nx.is_biconnected(G):
            # Block cut
            bad_e = [E(u, v) for u, v in G.edges()]
            solver.add_clause([-x for x in bad_e])
            continue
        # Check shortest path 0 -> 1
        sp = nx.shortest_path(G, 0, 1)
        if len(sp) - 1 < a_min:
            solver.add_clause([-E(sp[i], sp[i+1]) for i in range(len(sp)-1)])
            continue
        # Check C8
        adj = [list(G.neighbors(u)) for u in range(n)]
        bad_c8 = []
        for s in range(n):
            st = [(s, [s], 1 << s)]
            while st and len(bad_c8) < 60:
                cur, p, mask = st.pop()
                if len(p) == 8:
                    if s in adj[cur] and p[1] < p[-1]:
                        bad_c8.append(p)
                    continue
                for nb in adj[cur]:
                    if nb > s and not (mask & (1 << nb)):
                        st.append((nb, p + [nb], mask | (1 << nb)))
            if len(bad_c8) >= 60: break
        if bad_c8:
            for cyc in bad_c8:
                solver.add_clause([-E(cyc[i], cyc[(i+1)%8]) for i in range(8)])
            continue
        # Found a {C4, C8}-free 2-attachment cubic gadget with dist(0, 1) >= a_min!
        # Check if it has a u-v path of length > 2 * a_min!
        long_p = None
        st = [(0, [0], 1)]
        steps = 0
        while st and steps < 50000:
            cur, p, mask = st.pop()
            steps += 1
            if cur == 1:
                if len(p) - 1 > 2 * a_min:
                    long_p = p
                    break
                continue
            for nb in adj[cur]:
                if not (mask & (1 << nb)):
                    st.append((nb, p + [nb], mask | (1 << nb)))
        if long_p is not None:
            # Block this long path to keep searching for max S <= 2*a_min!
            solver.add_clause([-E(long_p[i], long_p[i+1]) for i in range(len(long_p)-1)])
            continue
        return ("SAT", iters, time.time() - t0, G)
    return ("TIMEOUT", iters, time.time() - t0, None)

print("=== DESIGNED DISPROOF TRACK: {C4, C8}-FREE RING-LEMMA GADGET SEARCH (max S <= 2*min S) ===")
for n, a in [(16, 6), (18, 7), (20, 8), (22, 9), (24, 10)]:
    res, iters, dt, G = search_ring_gadget(n, a, max_time=10)
    print(f"n={n:2d}, a_min={a:2d} (require max S <= {2*a:2d}): {res:7s} in {iters:4d} iters ({dt:.2f}s)")
