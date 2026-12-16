#!/usr/bin/env python3
"""
Overnight Track 5:
Extend our exhaustive period-1 W=4 {C4,C8,C16}-free UNSAT proof to:
  1. Period-2 W=4 non-bipartite cubic tubes (P=18, >=3 inter-layer edges per step)
  2. Period-2 W=5 non-bipartite cubic tubes (P=18, >=3 inter-layer edges per step)
Runs on eq-server-ts with CaDiCaL + direct C4 pre-encoding.
"""
from itertools import combinations
from pysat.solvers import Cadical195
from pysat.card import CardEnc

def search_period2_tube(W, P=18, forbid_lens=(4, 8, 16), max_iters=3000):
    """
    Period-2 translation-invariant cubic tube on W * P vertices (P even).
    Two layer templates: even layers (t%2==0) and odd layers (t%2==1).
    Vars:
      - intra0[(i,j)], intra1[(i,j)]
      - inter01[(i,j)] (even -> odd), inter10[(i,j)] (odd -> even)
    """
    intra0, intra1, inter01, inter10 = {}, {}, {}, {}
    idx = 0
    for d in (intra0, intra1):
        for i in range(W):
            for j in range(i + 1, W):
                idx += 1; d[(i, j)] = idx
    for d in (inter01, inter10):
        for i in range(W):
            for j in range(W):
                idx += 1; d[(i, j)] = idx
    n_vars = idx

    s = Cadical195()
    top_id = n_vars

    # Degree 3 for every vertex in even layer and odd layer
    for i in range(W):
        lits0 = [intra0[(min(i,j), max(i,j))] for j in range(W) if j != i] \
              + [inter01[(i,j)] for j in range(W)] \
              + [inter10[(j,i)] for j in range(W)]
        cnf = CardEnc.equals(lits=lits0, bound=3, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

        lits1 = [intra1[(min(i,j), max(i,j))] for j in range(W) if j != i] \
              + [inter10[(i,j)] for j in range(W)] \
              + [inter01[(j,i)] for j in range(W)]
        cnf = CardEnc.equals(lits=lits1, bound=3, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

    # At least 3 inter-layer edges in BOTH transitions (3-edge-connected tube)
    for d in (inter01, inter10):
        cnf = CardEnc.atleast(lits=list(d.values()), bound=3, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

    # Pre-encode C4s directly
    for d in (intra0, intra1):
        for a, b, c, e in combinations(range(W), 4):
            for x1, x2, x3, x4 in [(a,b,c,e),(a,b,e,c),(a,c,b,e)]:
                s.add_clause([-d[(min(x1,x2),max(x1,x2))], -d[(min(x2,x3),max(x2,x3))],
                              -d[(min(x3,x4),max(x3,x4))], -d[(min(x4,x1),max(x4,x1))]])
    for (inA, inB, eAB) in [(intra0, intra1, inter01), (intra1, intra0, inter10)]:
        for i1, i2 in combinations(range(W), 2):
            for j1, j2 in combinations(range(W), 2):
                s.add_clause([-eAB[(i1,j1)], -eAB[(i1,j2)], -eAB[(i2,j1)], -eAB[(i2,j2)]])
                s.add_clause([-inA[(i1,i2)], -inB[(j1,j2)], -eAB[(i1,j1)], -eAB[(i2,j2)]])
                s.add_clause([-inA[(i1,i2)], -inB[(j1,j2)], -eAB[(i1,j2)], -eAB[(i2,j1)]])
    for (eAB, eBC) in [(inter01, inter10), (inter10, inter01)]:
        for i in range(W):
            for k in range(W):
                for j1, j2 in combinations(range(W), 2):
                    s.add_clause([-eAB[(i,j1)], -eAB[(i,j2)], -eBC[(j1,k)], -eBC[(j2,k)]])

    n = W * P
    def build_adj(m):
        adj = [[] for _ in range(n)]
        for t in range(P):
            nt = (t + 1) % P
            inD = intra0 if (t % 2 == 0) else intra1
            eD = inter01 if (t % 2 == 0) else inter10
            for (i, j), vid in inD.items():
                if vid in m:
                    a, b = t * W + i, t * W + j
                    adj[a].append(b); adj[b].append(a)
            for (i, j), vid in eD.items():
                if vid in m:
                    a, b = t * W + i, nt * W + j
                    adj[a].append(b); adj[b].append(a)
        return adj

    def edge_to_var(a, b):
        ta, ia = a // W, a % W
        tb, ib = b // W, b % W
        if ta == tb:
            d = intra0 if (ta % 2 == 0) else intra1
            return d[(min(ia, ib), max(ia, ib))]
        if (ta + 1) % P == tb:
            return (inter01 if ta % 2 == 0 else inter10)[(ia, ib)]
        if (tb + 1) % P == ta:
            return (inter01 if tb % 2 == 0 else inter10)[(ib, ia)]
        return None

    def is_connected(adj):
        vis = {0}; st = [0]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in vis: vis.add(w); st.append(w)
        return len(vis) == n

    def find_cycle_len(adj, target):
        # By period-2 translation invariance, start from layer 0 or layer 1 (0 .. 2W-1)
        for start in range(2 * W):
            def dfs(u, vis, path):
                if len(path) == target:
                    return path if start in adj[u] else None
                for w in adj[u]:
                    if w != start and not (vis & (1 << w)):
                        r = dfs(w, vis | (1 << w), path + [w])
                        if r is not None: return r
                return None
            r = dfs(start, 1 << start, [start])
            if r is not None: return r
        return None

    iters = 0
    found = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (found={found})"
        m = set(x for x in s.get_model() if x > 0)
        adj = build_adj(m)
        if not is_connected(adj):
            s.add_clause([-x for x in range(1, n_vars + 1) if x in m])
            continue
        bad_cyc = None
        for L in forbid_lens:
            bad_cyc = find_cycle_len(adj, L)
            if bad_cyc is not None: break
        if bad_cyc is None:
            found += 1
            c32 = find_cycle_len(adj, 32)
            print(f"  [Period-2 W={W}, P={P}] FOUND {forbid_lens}-FREE! has_C32={c32 is not None}", flush=True)
            if c32 is None:
                s.delete()
                return True, f"*** JACKPOT Period-2 W={W} {{C4,C8,C16,C32}}-FREE! ***"
            vs = {edge_to_var(c32[k], c32[(k+1)%len(c32)]) for k in range(len(c32))}
            s.add_clause([-v for v in vs if v])
            continue
        vs = {edge_to_var(bad_cyc[k], bad_cyc[(k+1)%len(bad_cyc)]) for k in range(len(bad_cyc))}
        s.add_clause([-v for v in vs if v])
    s.delete()
    return None, f"TIMEOUT at {iters} iters (found={found})"

if __name__ == "__main__":
    for W in [3, 4, 5]:
        ok, info = search_period2_tube(W, P=18, forbid_lens=(4, 8, 16), max_iters=2500)
        print(f"Period-2 W={W} (P=18, n={W*18}): {ok} -> {info}", flush=True)
