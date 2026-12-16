#!/usr/bin/env python3
"""
Test infinite-limit period-1 cubic tubes (W=4 and W=6, P=17 so NO cycle <= 16 can wrap around!)
for {C4, C8, C16}-freeness (and C32-freeness on P=33 if any {C4,C8,C16}-free tube exists!).
Pre-encodes all C4s directly so SAT explores the {C4}-free space cleanly without wasting iterations.
"""
from itertools import combinations
from pysat.solvers import Cadical195
from pysat.card import CardEnc

def search_infinite_tube(W, P=17, forbid_lens=(4, 8, 16), max_iters=5000):
    intra_id = {}
    idx = 0
    for i in range(W):
        for j in range(i + 1, W):
            idx += 1; intra_id[(i, j)] = idx
    inter_id = {}
    for i in range(W):
        for j in range(W):
            idx += 1; inter_id[(i, j)] = idx
    n_vars = idx

    s = Cadical195()
    top_id = n_vars

    # Degree 3 for every vertex i
    for i in range(W):
        lits = []
        for j in range(W):
            if j != i: lits.append(intra_id[(min(i, j), max(i, j))])
            lits.append(inter_id[(i, j)])
            lits.append(inter_id[(j, i)])
        cnf = CardEnc.equals(lits=lits, bound=3, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

    # At least 3 inter-layer edges (3-edge-connected tube)
    cnf = CardEnc.atleast(lits=list(inter_id.values()), bound=3, top_id=top_id)
    for cl in cnf.clauses: s.add_clause(cl)
    top_id = cnf.nv

    # Pre-encode all C4s directly!
    # 1. Intra-layer C4: 4 vertices in same layer
    for a, b, c, d in combinations(range(W), 4):
        for (x1, x2, x3, x4) in [(a,b,c,d), (a,b,d,c), (a,c,b,d)]:
            s.add_clause([-intra_id[(min(x1,x2),max(x1,x2))],
                          -intra_id[(min(x2,x3),max(x2,x3))],
                          -intra_id[(min(x3,x4),max(x3,x4))],
                          -intra_id[(min(x4,x1),max(x4,x1))]])
    # 2. 2-layer C4: (i1,i2) in L0, (j1,j2) in L1:
    #    (a) 4 inter edges: i1->j1, i1->j2, i2->j1, i2->j2
    for i1, i2 in combinations(range(W), 2):
        for j1, j2 in combinations(range(W), 2):
            s.add_clause([-inter_id[(i1,j1)], -inter_id[(i1,j2)], -inter_id[(i2,j1)], -inter_id[(i2,j2)]])
            # (b) 2 intra + 2 inter: (i1,i2) intra, (j1,j2) intra, i1->j1, i2->j2 (or i1->j2, i2->j1)
            s.add_clause([-intra_id[(i1,i2)], -intra_id[(j1,j2)], -inter_id[(i1,j1)], -inter_id[(i2,j2)]])
            s.add_clause([-intra_id[(i1,i2)], -intra_id[(j1,j2)], -inter_id[(i1,j2)], -inter_id[(i2,j1)]])
    # 3. 3-layer C4: i in L0, j1!=j2 in L1, k in L2: i->j1, i->j2, j1->k, j2->k
    for i in range(W):
        for k in range(W):
            for j1, j2 in combinations(range(W), 2):
                s.add_clause([-inter_id[(i,j1)], -inter_id[(i,j2)], -inter_id[(j1,k)], -inter_id[(j2,k)]])

    n = W * P
    def build_adj(m):
        adj = [[] for _ in range(n)]
        for t in range(P):
            nt = (t + 1) % P
            for (i, j), vid in intra_id.items():
                if vid in m:
                    a, b = t * W + i, t * W + j
                    adj[a].append(b); adj[b].append(a)
            for (i, j), vid in inter_id.items():
                if vid in m:
                    a, b = t * W + i, nt * W + j
                    adj[a].append(b); adj[b].append(a)
        return adj

    def edge_to_var(a, b):
        ta, ia = a // W, a % W
        tb, ib = b // W, b % W
        if ta == tb: return intra_id[(min(ia, ib), max(ia, ib))]
        if (ta + 1) % P == tb: return inter_id[(ia, ib)]
        if (tb + 1) % P == ta: return inter_id[(ib, ia)]
        return None

    def is_connected(adj):
        vis = {0}; st = [0]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in vis: vis.add(w); st.append(w)
        return len(vis) == n

    def find_cycle_len(adj, target):
        for start in range(W):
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
            intra_on = [k for k, v in intra_id.items() if v in m]
            inter_on = [k for k, v in inter_id.items() if v in m]
            print(f"  [W={W}, P={P}] FOUND {forbid_lens}-FREE! intra={intra_on} inter={inter_on}", flush=True)
            # Check C32 on P=17!
            c32 = find_cycle_len(adj, 32)
            print(f"    -> has_C32 on P={P}: {c32 is not None}", flush=True)
            if c32 is None:
                s.delete()
                return True, f"*** JACKPOT {{C4,C8,C16,C32}}-FREE! W={W} P={P} intra={intra_on} inter={inter_on} ***"
            vs = set()
            for idx_c in range(len(c32)):
                v = edge_to_var(c32[idx_c], c32[(idx_c + 1) % len(c32)])
                if v: vs.add(v)
            s.add_clause([-v for v in vs])
            continue
        vs = set()
        for idx_c in range(len(bad_cyc)):
            v = edge_to_var(bad_cyc[idx_c], bad_cyc[(idx_c + 1) % len(bad_cyc)])
            if v: vs.add(v)
        s.add_clause([-v for v in vs])
    s.delete()
    return None, f"TIMEOUT at {iters} iters (found={found})"

if __name__ == "__main__":
    ok, info = search_infinite_tube(4, P=17, forbid_lens=(4, 8), max_iters=3000)
    print(f"Infinite-limit W=4 (P=17) {{C4,C8}}-free: {ok} -> {info}", flush=True)
    ok, info = search_infinite_tube(4, P=17, forbid_lens=(4, 8, 16), max_iters=3000)
    print(f"Infinite-limit W=4 (P=17) {{C4,C8,C16}}-free: {ok} -> {info}", flush=True)
