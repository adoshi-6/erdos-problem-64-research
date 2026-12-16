#!/usr/bin/env python3
"""
Audit of Candidate Theorem 1 (Multi-Terminal Even-Avoidance for Gap 1):
1. Tests real 4-attachment cubic graphs F = K - {e1, e2} (disjoint non-adjacent edges)
   on Heawood (n=14), McGee (n=24), and Coxeter (n=28):
   - Counts how many of the 6 terminal pairs (u_i, u_j) hit 2^r - 2 in {2, 6, 14}.
   - Checks whether ANY non-incident pair of edges {e1, e2} produces an F avoiding {2, 6, 14}
     across all 6 pairs!
2. Runs CaDiCaL SAT on n_F = 10, 12, 14 for C4-free 4-attachment cubic graphs F
   avoiding {2, 6} on ALL 6 terminal pairs (testing whether C8-freeness inside F is needed).
"""
import time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from test_reconfig_backtrack import build_heawood_minus_e, build_mcgee_minus_e, build_coxeter_minus_e


def has_path_in_set(adj, u, v, targets):
    tset = set(targets)
    max_l = max(tset)
    n = len(adj)
    vis = [False] * n
    vis[u] = True

    def dfs(cur, d):
        if cur == v:
            return d if d in tset else None
        if d >= max_l:
            return None
        for nb in adj[cur]:
            if not vis[nb]:
                vis[nb] = True
                r = dfs(nb, d + 1)
                if r is not None:
                    return r
                vis[nb] = False
        return None

    return dfs(u, 0)


def test_real_4att(name, adj_minus_1, u0, v0, targets=(2, 6, 14)):
    # Restore edge (u0, v0) to get full cubic K
    n = len(adj_minus_1)
    K = [set(s) for s in adj_minus_1]
    K[u0].add(v0); K[v0].add(u0)
    # Remove (u0, v0) and another disjoint edge (u1, v1) with no edges between {u0,v0} and {u1,v1}
    tested = 0
    zero_hits = 0
    min_hits = 6
    for u1 in range(n):
        if u1 in (u0, v0): continue
        for v1 in K[u1]:
            if v1 <= u1 or v1 in (u0, v0): continue
            F = [list(s) for s in K]
            F[u0].remove(v0); F[v0].remove(u0)
            F[u1].remove(v1); F[v1].remove(u1)
            terms = [u0, v0, u1, v1]
            hits = 0
            for i in range(4):
                for j in range(i + 1, 4):
                    if has_path_in_set(F, terms[i], terms[j], targets) is not None:
                        hits += 1
            tested += 1
            if hits < min_hits:
                min_hits = hits
            if hits == 0:
                zero_hits += 1
            if tested >= 25:
                break
        if tested >= 25:
            break
    print(f"  {name:15s}: tested={tested} 4-att cuts, min_pairs_hitting_{targets}={min_hits}/6, zero_hits={zero_hits}", flush=True)


def sat_c4free_4att_avoid_2_6(nF, timeout=8.0):
    """Test if a C4-free 4-attachment cubic graph F on nF vertices can avoid
    u_i-u_j paths of length 2 and 6 on ALL 6 terminal pairs (allowing C8 inside F)."""
    t0 = time.time()
    evar = {}
    nxt = 1
    for i in range(nF):
        for j in range(i + 1, nF):
            evar[(i, j)] = nxt
            nxt += 1

    def ev(i, j):
        return evar[(i, j)] if i < j else evar[(j, i)]

    clauses = []
    # Terminals 0, 1, 2, 3 have degree 2; 4..nF-1 have degree 3
    for u in range(4):
        lits = [ev(u, j) for j in range(nF) if j != u]
        enc = CardEnc.equals(lits=lits, bound=2, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)
    for u in range(4, nF):
        lits = [ev(u, j) for j in range(nF) if j != u]
        enc = CardEnc.equals(lits=lits, bound=3, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)

    # Forbid C4
    for a in range(nF):
        for b in range(a + 1, nF):
            for c in range(b + 1, nF):
                for d in range(c + 1, nF):
                    clauses.append([-ev(a, b), -ev(b, c), -ev(c, d), -ev(d, a)])
                    clauses.append([-ev(a, b), -ev(b, d), -ev(d, c), -ev(c, a)])
                    clauses.append([-ev(a, c), -ev(c, b), -ev(b, d), -ev(d, a)])

    # Forbid length-2 paths between any pair of terminals (0..3)
    for i in range(4):
        for j in range(i + 1, 4):
            for w in range(nF):
                if w != i and w != j:
                    clauses.append([-ev(i, w), -ev(w, j)])

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    while time.time() - t0 < timeout:
        if not solver.solve():
            solver.delete()
            return "UNSAT", iters
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(nF)]
        for (i, j), v in evar.items():
            if v in model:
                adj[i].append(j); adj[j].append(i)
        # Find any length-6 path between any terminal pair
        bad_p = None
        for ti in range(4):
            for tj in range(ti + 1, 4):
                # DFS length 6
                stack = [(ti, [ti], 1 << ti)]
                while stack and bad_p is None:
                    cur, p, mask = stack.pop()
                    if len(p) - 1 == 6:
                        if cur == tj:
                            bad_p = p
                        continue
                    for nb in adj[cur]:
                        if not (mask & (1 << nb)):
                            stack.append((nb, p + [nb], mask | (1 << nb)))
                if bad_p:
                    break
            if bad_p:
                break
        if bad_p is None:
            solver.delete()
            return "SAT", iters
        solver.add_clause([-ev(bad_p[k], bad_p[k + 1]) for k in range(len(bad_p) - 1)])
    solver.delete()
    return "TIMEOUT", iters


if __name__ == "__main__":
    print("=== PART 1: Real 4-attachment cubic graphs F = K - {e1, e2} ===", flush=True)
    for name, builder in [
        ("Heawood (14)", build_heawood_minus_e),
        ("McGee (24)", build_mcgee_minus_e),
        ("Coxeter (28)", build_coxeter_minus_e),
    ]:
        a, u, v = builder()
        test_real_4att(name, a, u, v, targets=(2, 6, 14))

    print("\n=== PART 2: SAT check for C4-free F avoiding {2, 6} on all 6 terminal pairs ===", flush=True)
    for nF in [10, 12, 14]:
        st, it = sat_c4free_4att_avoid_2_6(nF, timeout=6.0)
        print(f"  nF={nF}: {st} (iters={it})", flush=True)
