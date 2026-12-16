#!/usr/bin/env python3
"""
Candidate 1 Deep Audit:
Search via CaDiCaL SAT for a 2-connected {C4, C8}-free 4-attachment cubic graph F
(vertices 0,1,2,3 have degree 2; vertices 4..n_F-1 have degree 3)
such that G = F + h (where h connects to 0,1,2,3) is {C4, C8}-free
(i.e. F is {C4, C8}-free AND no terminal pair (u_i, u_j) has a path of length 2 or 6 in F!).
Test n_F = 12, 14, 16, 18.
If SAT at any n_F, also check if it avoids C_16 in G (path length 14 between terminals + C_16 in F)!
"""
from itertools import combinations
from pysat.solvers import Cadical195

def test_cand1_sat(n_F, forbid_c8=True, forbid_c16=False, max_iters=5000):
    # Vertices 0..n_F-1. Terminals U = {0, 1, 2, 3} (deg 2 in F). Others deg 3 in F.
    # Forbid edges between terminals? Wait: an edge (0,1) creates a triangle h-0-1-h (allowed!).
    # Only forbid two triangles at h? Even better, allow any simple edges in F!
    edges = []
    e_id = {}
    for i in range(n_F):
        for j in range(i + 1, n_F):
            e_id[(i, j)] = len(edges) + 1
            edges.append((i, j))

    def g(a, b): return e_id[(a, b)] if a < b else e_id[(b, a)]

    s = Cadical195()
    # Degree constraints
    for v in range(n_F):
        deg = 2 if v < 4 else 3
        inc = [g(v, u) for u in range(n_F) if u != v]
        # Use CardEnc for clean encoding
        from pysat.card import CardEnc
        # Actually for n_F <= 18, CardEnc is super fast
        pass

    from pysat.card import CardEnc
    top_id = len(edges)
    for v in range(n_F):
        deg = 2 if v < 4 else 3
        inc = [g(v, u) for u in range(n_F) if u != v]
        cnf = CardEnc.equals(lits=inc, bound=deg, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

    # Forbid length-2 paths between any two terminals (that's a C4 through h!)
    for u1, u2 in combinations(range(4), 2):
        for w in range(n_F):
            if w != u1 and w != u2:
                s.add_clause([-g(u1, w), -g(w, u2)])

    # Symmetry breaking: vertex 0 connects to 4, 5 (since no common neighbor with 1,2,3 and assume 0 not adjacent to 1,2,3?
    # Wait: could 0 be adjacent to 1? Allow it, just fix 0's smallest neighbor <= 4?
    # Actually: if 0 has no terminal neighbor, 0 connects to 4,5. Let's not over-constrain, just break symmetry on non-terminal labels:
    # vertex 0 has at least one neighbor in {1, 4}, and if (0,4) then... keep it simple:
    # Forbid C4 inside F (lazy or direct? Direct for n_F <= 16 is ~10000 clauses, lazy is even faster!)

    def find_forbidden_cycle_in_G(adj):
        # G has vertex n_F = h connected to 0, 1, 2, 3
        nG = n_F + 1
        adjG = [list(a) for a in adj] + [[0, 1, 2, 3]]
        for t in range(4):
            adjG[t].append(n_F)
        targets = [4]
        if forbid_c8: targets.append(8)
        if forbid_c16: targets.append(16)
        found = []
        for target in targets:
            for start in range(nG):
                def dfs(u, vis, path):
                    if len(found) >= 50: return
                    if len(path) == target:
                        if start in adjG[u]:
                            found.append(list(path))
                        return
                    for w in adjG[u]:
                        if w > start and not (vis & (1 << w)):
                            dfs(w, vis | (1 << w), path + [w])
                dfs(start, 1 << start, [start])
                if found:
                    return found
        return []

    iters = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n_F)]
        for (a, b), eid in e_id.items():
            if eid in m:
                adj[a].append(b); adj[b].append(a)
        cycs = find_forbidden_cycle_in_G(adj)
        if not cycs:
            s.delete()
            return True, f"SAT in {iters} iters! adj={adj}"
        for cyc in cycs:
            cl = []
            for i in range(len(cyc)):
                a, b = cyc[i], cyc[(i + 1) % len(cyc)]
                if a < n_F and b < n_F:
                    cl.append(-g(a, b))
            if cl:
                s.add_clause(cl)
    s.delete()
    return None, f"TIMEOUT at {iters} iters"

if __name__ == "__main__":
    for n_F in [10, 12, 14, 16]:
        ok, info = test_cand1_sat(n_F, forbid_c8=True, forbid_c16=False, max_iters=3000)
        print(f"n_F={n_F:2d} (G on {n_F+1}, {{C4,C8}}-free): {ok} -> {info[:120]}", flush=True)
