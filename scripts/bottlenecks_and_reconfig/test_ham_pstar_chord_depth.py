import time
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def test_ham_pstar_chord_depth(n, max_chords=2, max_time=10):
    """
    Test if a Hamiltonian-P* 2-attachment cubic graph on n vertices can avoid:
    - ALL internal C4, C8, C16 using <= max_chords chords of P*
    - ALL Mersenne u-v paths {3, 7, 15} using <= max_chords chords of P*
    """
    t0 = time.time()
    solver = Cadical153()
    cvar = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            cvar[(i, j)] = nxt
            nxt += 1

    def C(i, j):
        a, b = (i, j) if i < j else (j, i)
        return cvar.get((a, b), None)

    for i in range(n):
        inc = [C(i, j) for j in range(n) if C(i, j) is not None]
        solver.add_clause(inc)
        cnf = CardEnc.atmost(lits=inc, bound=1, top_id=nxt - 1)
        nxt = max(nxt, cnf.nv + 1)
        for cl in cnf.clauses:
            solver.add_clause(cl)

    # Forbid C4 directly (always <= 2 chords!)
    for i in range(n - 3):
        v = C(i, i + 3)
        if v: solver.add_clause([-v])
    for i in range(n - 1):
        for j in range(i + 2, n - 1):
            v1, v2 = C(i, j), C(i + 1, j + 1)
            if v1 and v2: solver.add_clause([-v1, -v2])
            v3, v4 = C(i, j + 1), C(i + 1, j)
            if v3 and v4: solver.add_clause([-v3, -v4])

    iters = 0
    while time.time() - t0 < max_time:
        iters += 1
        if not solver.solve():
            return ("UNSAT", iters, time.time() - t0, None)
        model = set(l for l in solver.get_model() if l > 0)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        for i in range(n - 1):
            G.add_edge(i, i + 1)
        chords = []
        for (i, j), v in cvar.items():
            if v in model:
                G.add_edge(i, j)
                chords.append((i, j))
        adj = [list(G.neighbors(u)) for u in range(n)]
        chord_set = set(chords) | {(j, i) for i, j in chords}

        bad_clauses = []
        # Check Mersenne paths {3, 7, 15} with <= max_chords chords
        for ml in (3, 7, 15):
            if ml >= n: continue
            st = [(0, [0], 1, 0)]
            while st and len(bad_clauses) < 30:
                cur, p, mask, ch = st.pop()
                if len(p) - 1 == ml:
                    if cur == n - 1:
                        cl = [-C(p[i], p[i+1]) for i in range(len(p)-1) if (p[i], p[i+1]) in chord_set]
                        if cl: bad_clauses.append(cl)
                    continue
                if cur == n - 1: continue
                for nb in adj[cur]:
                    if not (mask & (1 << nb)):
                        nc = ch + (1 if (cur, nb) in chord_set else 0)
                        if nc <= max_chords:
                            st.append((nb, p + [nb], mask | (1 << nb), nc))
            if bad_clauses: break

        if not bad_clauses:
            for L in (8, 16):
                if L > n: continue
                for s in range(n):
                    st = [(s, [s], 1 << s, 0)]
                    while st and len(bad_clauses) < 40:
                        cur, p, mask, ch = st.pop()
                        if len(p) == L:
                            if s in adj[cur] and p[1] < p[-1]:
                                nc = ch + (1 if (cur, s) in chord_set else 0)
                                if nc <= max_chords:
                                    cl = [-C(p[i], p[(i+1)%L]) for i in range(L) if (p[i], p[(i+1)%L]) in chord_set]
                                    if cl: bad_clauses.append(cl)
                            continue
                        for nb in adj[cur]:
                            if nb > s and not (mask & (1 << nb)):
                                nc = ch + (1 if (cur, nb) in chord_set else 0)
                                if nc <= max_chords:
                                    st.append((nb, p + [nb], mask | (1 << nb), nc))
                    if len(bad_clauses) >= 40: break
                if bad_clauses: break

        if not bad_clauses:
            if not nx.is_biconnected(G):
                solver.add_clause([-C(i, j) for i, j in chords])
                continue
            return ("SAT", iters, time.time() - t0, chords)
        for cl in bad_clauses:
            solver.add_clause(cl)
    return ("TIMEOUT", iters, time.time() - t0, None)

for k in [2, 3]:
    print(f"=== MAX CHORDS k = {k} ===")
    for n in [14, 16, 18, 20]:
        res, iters, dt, ch = test_ham_pstar_chord_depth(n, max_chords=k, max_time=8)
        print(f"  n={n:2d} (k<={k}): {res:7s} in {iters:4d} iters ({dt:.2f}s) | {ch if ch else ''}")
