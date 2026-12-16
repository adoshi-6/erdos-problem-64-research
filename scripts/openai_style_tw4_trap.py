#!/usr/bin/env python3
"""
OpenAI #183-Style Non-Expander Construction Search:
Search for a translation-invariant (period-1 or period-2) NON-BIPARTITE cubic tube
of width W in {4, 5, 6} (treewidth <= W+1) on a ring of P layers (n = W * P)
that avoids {C_4, C_8, C_16} — and check if ANY avoids C_32 as well!

Why non-expander?
Random/Cayley expanders flood all even cycle lengths near 32.
A periodic tube of width W has bounded treewidth and finite-state cycle lengths:
if its transfer automaton avoids {4, 8, 16, 32, ...}, it gives an infinite family
of power-of-2-free cubic graphs (or a concrete disproof candidate)!
If ZERO exist at width W=4, that gives direct evidence for a tw=4 theorem!
"""
from itertools import combinations
from pysat.solvers import Cadical195
from pysat.card import CardEnc

def search_periodic_tube(W, P, forbid_lens=(4, 8, 16), check_c32=True, max_iters=4000):
    """
    Period-1 translation-invariant cubic graph on W * P vertices:
    Vertex (t, i) for t in 0..P-1, i in 0..W-1.
    Allowed edges:
      - Intra-layer: (t, i) -- (t, j) for i < j  (W*(W-1)/2 vars)
      - Inter-layer: (t, i) -- ((t+1)%P, j) for i, j in 0..W-1 (W^2 vars)
    Same pattern repeated at every layer t!
    """
    intra = []
    intra_id = {}
    for i in range(W):
        for j in range(i + 1, W):
            intra_id[(i, j)] = len(intra) + 1
            intra.append((i, j))

    inter = []
    inter_id = {}
    base_inter = len(intra)
    for i in range(W):
        for j in range(W):
            inter_id[(i, j)] = base_inter + len(inter) + 1
            inter.append((i, j))

    n_vars = base_inter + len(inter)
    s = Cadical195()
    top_id = n_vars

    # Degree 3 for every vertex i in layer t:
    # deg = intra neighbors + outgoing inter (i -> j) + incoming inter (k -> i)
    for i in range(W):
        lits = []
        for j in range(W):
            if j != i:
                lits.append(intra_id[(min(i, j), max(i, j))])
            lits.append(inter_id[(i, j)])
            lits.append(inter_id[(j, i)])
        cnf = CardEnc.equals(lits=lits, bound=3, top_id=top_id)
        for cl in cnf.clauses: s.add_clause(cl)
        top_id = cnf.nv

    # Must have at least 3 inter-layer edges (for 3-edge-connectivity of the tube!)
    all_inter = list(inter_id.values())
    cnf = CardEnc.atleast(lits=all_inter, bound=3, top_id=top_id)
    for cl in cnf.clauses: s.add_clause(cl)
    top_id = cnf.nv

    # Helper to build full ring graph on n = W*P vertices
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
        if ta == tb:
            return intra_id[(min(ia, ib), max(ia, ib))]
        if (ta + 1) % P == tb:
            return inter_id[(ia, ib)]
        if (tb + 1) % P == ta:
            return inter_id[(ib, ia)]
        return None

    def is_connected(adj):
        vis = {0}; st = [0]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in vis: vis.add(w); st.append(w)
        return len(vis) == n

    def find_cycle_len(adj, target):
        # By translation invariance, only need to start from layer 0 (vertices 0..W-1)!
        for start in range(W):
            # Iterative/recursive DFS
            def dfs(u, vis, path):
                if len(path) == target:
                    if start in adj[u]:
                        return path
                    return None
                for w in adj[u]:
                    if w != start and not (vis & (1 << w)):
                        # Prune if start is unreachable? For target <= 16, fast!
                        r = dfs(w, vis | (1 << w), path + [w])
                        if r is not None:
                            return r
                return None
            r = dfs(start, 1 << start, [start])
            if r is not None:
                return r
        return None

    iters = 0
    found_c16free = 0
    while iters < max_iters:
        iters += 1
        if not s.solve():
            s.delete()
            return False, f"UNSAT in {iters} iters (found_c16free={found_c16free})"
        m = set(x for x in s.get_model() if x > 0)
        adj = build_adj(m)
        if not is_connected(adj):
            # Block this exact model
            s.add_clause([-x for x in range(1, n_vars + 1) if x in m])
            continue
        bad_cyc = None
        for L in forbid_lens:
            bad_cyc = find_cycle_len(adj, L)
            if bad_cyc is not None:
                break
        if bad_cyc is None:
            found_c16free += 1
            intra_on = [k for k, v in intra_id.items() if v in m]
            inter_on = [k for k, v in inter_id.items() if v in m]
            c32 = find_cycle_len(adj, 32) if (check_c32 and n >= 32) else None
            print(f"  [W={W}, P={P}, n={n}] FOUND {forbid_lens}-FREE! has_C32={c32 is not None} intra={intra_on} inter={inter_on}", flush=True)
            if check_c32 and c32 is None and n >= 32:
                s.delete()
                return True, f"*** JACKPOT! {{C4,C8,C16,C32}}-FREE TUBE W={W} P={P} n={n} intra={intra_on} inter={inter_on} ***"
            if c32 is not None:
                # Block the C32 edges too!
                vs = set()
                for idx in range(len(c32)):
                    v = edge_to_var(c32[idx], c32[(idx + 1) % len(c32)])
                    if v: vs.add(v)
                s.add_clause([-v for v in vs])
            else:
                s.add_clause([-x for x in range(1, n_vars + 1) if x in m])
            continue
        # Block the forbidden cycle's template variables!
        vs = set()
        for idx in range(len(bad_cyc)):
            v = edge_to_var(bad_cyc[idx], bad_cyc[(idx + 1) % len(bad_cyc)])
            if v: vs.add(v)
        s.add_clause([-v for v in vs])
    s.delete()
    return None, f"TIMEOUT at {iters} iters (found_c16free={found_c16free})"

if __name__ == "__main__":
    for W, P in [(4, 10), (5, 8), (6, 7), (7, 6)]:
        ok, info = search_periodic_tube(W, P, forbid_lens=(4, 8, 16), check_c32=True, max_iters=3000)
        print(f"W={W}, P={P} (n={W*P}): {ok} -> {info}", flush=True)
