#!/usr/bin/env python3
"""
Decide whether an all-4-wide {C4, C8}-free bipartite cubic ring exists!
We test e = (6,6), (5,7), (4,8) for P = 6, 8, 10 with symmetry breaking on layer 0->1
AND direct pre-encoding of all 2-layer C8s (impossible in 4+4? Wait: a C8 CAN live inside 4+4!).
"""
from itertools import combinations, permutations
from pysat.solvers import Cadical195

def test_all4_k(P, k, max_iters=3000):
    # P even, layers of size 4, e_{2t} = 6-k, e_{2t+1} = 6+k
    layers = [[4*t + i for i in range(4)] for t in range(P)]
    n = 4 * P
    e_id = {}
    for t in range(P):
        nt = (t + 1) % P
        for u in layers[t]:
            for v in layers[nt]:
                a, b = (u, v) if u < v else (v, u)
                if (a, b) not in e_id:
                    e_id[(a, b)] = len(e_id) + 1

    def g(x, y): return e_id[(x, y)] if x < y else e_id[(y, x)]
    s = Cadical195()

    # Degree 3 for every vertex
    for v in range(n):
        inc = [eid for (a, b), eid in e_id.items() if a == v or b == v]
        m = len(inc)
        for comb in combinations(inc, m - 2): s.add_clause(list(comb))
        for comb in combinations(inc, 4): s.add_clause([-x for x in comb])

    # Fix exact edge count e_t between layers[t] and layers[t+1]
    from pysat.card import CardEnc
    top_id = len(e_id)
    for t in range(P):
        nt = (t + 1) % P
        lits = [g(u, v) for u in layers[t] for v in layers[nt]]
        et = (6 - k) if (t % 2 == 0) else (6 + k)
        cnf = CardEnc.equals(lits=lits, bound=et, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

    # Forbid C4
    for t in range(P):
        nt = (t + 1) % P
        for u1, u2 in combinations(layers[t], 2):
            for v1, v2 in combinations(layers[nt], 2):
                s.add_clause([-g(u1, v1), -g(u1, v2), -g(u2, v1), -g(u2, v2)])
    for t in range(P):
        t1, t2 = (t + 1) % P, (t + 2) % P
        for u in layers[t]:
            for w in layers[t2]:
                for v1, v2 in combinations(layers[t1], 2):
                    s.add_clause([-g(u, v1), -g(u, v2), -g(v1, w), -g(v2, w)])

    # Forbid 2-layer C8 (Hamiltonian cycle in 4+4 between L_t and L_{t+1})!
    for t in range(P):
        nt = (t + 1) % P
        A, B = layers[t], layers[nt]
        # Fix A[0] as start, enumerate cyclic orderings of A and B (3! * 4! / 2 = 72 C8s)
        for pA in permutations(A[1:]):
            ordA = (A[0],) + pA
            for pB in permutations(B):
                if pB[0] > pB[-1]: continue
                cl = []
                for i in range(4):
                    cl.append(-g(ordA[i], pB[i]))
                    cl.append(-g(pB[i], ordA[(i + 1) % 4]))
                s.add_clause(cl)

    # Symmetry breaking: vertex 0 has deg >= 1 into L_1 -> fix (0, 4) = True
    s.add_clause([g(0, 4)])

    def find_all_c8(adj, limit=100):
        res = []
        for start in range(n):
            def dfs(u, vis, path):
                if len(res) >= limit: return
                if len(path) == 8:
                    if start in adj[u]: res.append(list(path))
                    return
                for w in adj[u]:
                    if w > start and not (vis & (1 << w)):
                        dfs(w, vis | (1 << w), path + [w])
            dfs(start, 1 << start, [start])
            if len(res) >= limit: break
        return res

    iters = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters"
        m = set(x for x in s.get_model() if x > 0)
        adj = [[] for _ in range(n)]
        for (a, b), eid in e_id.items():
            if eid in m:
                adj[a].append(b); adj[b].append(a)
        cycs = find_all_c8(adj, limit=100)
        if not cycs:
            s.delete()
            return True, f"SAT {{C4,C8}}-free RING! (iters={iters})"
        for cyc in cycs:
            s.add_clause([-g(cyc[i], cyc[(i + 1) % 8]) for i in range(8)])
    s.delete()
    return None, f"TIMEOUT at {iters} iters"

if __name__ == "__main__":
    for P in [6, 8]:
        for k in [0, 1, 2, 3]:
            ok, info = test_all4_k(P, k, max_iters=1500)
            print(f"all-4 P={P:2d} k={k} (e={6-k},{6+k}): {ok} -> {info}", flush=True)
