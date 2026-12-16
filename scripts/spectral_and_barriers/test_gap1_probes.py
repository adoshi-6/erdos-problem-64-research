#!/usr/bin/env python3
"""
Probe 1: Relativization & anatomy test for Gap 1 (Mixed-Degree -> Cubic).
Checks if there exist 2-connected, C4-free, edge-minimal delta>=3 graphs
with H != empty on n = 10..15 (which automatically avoid P_{>=16}).
Also checks the maximum edge density of the oriented K2-quotient graph D
(Delta+ <= 2, Delta- <= 2, every cycle Z of length L with s sources avoids
powers of 2 in [2L - s, 3L - 2s]).
"""
import time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

POW2 = {4, 8, 16, 32, 64, 128}


def find_minimal_c4free_mixed(n, max_h=3, timeout=10.0):
    """Find a C4-free graph on n vertices with delta>=3, H independent,
    L3 empty, edge-minimal (no proper subgraph has delta>=3), and |H|>=1."""
    t0 = time.time()
    # Variables: edge (u, v) for 0 <= u < v < n
    edge_var = {}
    nxt = 1
    for u in range(n):
        for v in range(u + 1, n):
            edge_var[(u, v)] = nxt
            nxt += 1

    def ev(u, v):
        return edge_var[(u, v)] if u < v else edge_var[(v, u)]

    # Fix vertex 0 to be in H (degree >= 4)
    # Fix vertices 1..n-1 to have degree >= 3
    clauses = []
    # Degree constraints
    # Vertex 0: deg >= 4
    lits0 = [ev(0, v) for v in range(1, n)]
    enc = CardEnc.atleast(lits=lits0, bound=4, top_id=nxt - 1, encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    nxt = max(nxt, enc.nv + 1)

    for u in range(1, n):
        lits = [ev(u, v) for v in range(n) if v != u]
        enc = CardEnc.atleast(lits=lits, bound=3, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)

    # C4-free: for every 4-tuple (a, b, c, d), forbid a-b-c-d-a
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    # 3 distinct 4-cycles on {a,b,c,d}
                    clauses.append([-ev(a, b), -ev(b, c), -ev(c, d), -ev(d, a)])
                    clauses.append([-ev(a, b), -ev(b, d), -ev(d, c), -ev(c, a)])
                    clauses.append([-ev(a, c), -ev(c, b), -ev(b, d), -ev(d, a)])

    # H independent: if u, v both have deg >= 4, forbid edge (u, v)
    # Indicator h_u: true if deg(u) >= 4
    h_var = {}
    for u in range(n):
        h_var[u] = nxt
        nxt += 1
        lits = [ev(u, v) for v in range(n) if v != u]
        # h_u -> deg(u) >= 4 (not needed for soundness, we need deg(u)>=4 -> h_u)
        # i.e. if NOT h_u then deg(u) <= 3
        enc = CardEnc.atmost(lits=lits, bound=3, top_id=nxt - 1, encoding=EncType.seqcounter)
        for cl in enc.clauses:
            clauses.append([h_var[u]] + cl)
        nxt = max(nxt, enc.nv + 1)

    clauses.append([h_var[0]])
    for u in range(n):
        for v in range(u + 1, n):
            clauses.append([-h_var[u], -h_var[v], -ev(u, v)])

    # Limit |H| <= max_h
    enc = CardEnc.atmost(lits=[h_var[u] for u in range(n)], bound=max_h, top_id=nxt - 1, encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    nxt = max(nxt, enc.nv + 1)

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    while time.time() - t0 < timeout:
        if not solver.solve():
            solver.delete()
            return None, iters, "UNSAT"
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [set() for _ in range(n)]
        edges = []
        for (u, v), var in edge_var.items():
            if var in model:
                adj[u].add(v)
                adj[v].add(u)
                edges.append((u, v))

        # Check edge-minimality (3-core of G - e must be empty for every e)
        bad_sub = None
        for (eu, ev_node) in edges:
            # Compute 3-core of G - e
            deg = [len(adj[x]) for x in range(n)]
            deg[eu] -= 1
            deg[ev_node] -= 1
            alive = [True] * n
            q = [x for x in range(n) if deg[x] < 3]
            for x in q:
                alive[x] = False
            idx = 0
            while idx < len(q):
                x = q[idx]
                idx += 1
                for y in adj[x]:
                    if (x == eu and y == ev_node) or (x == ev_node and y == eu):
                        continue
                    if alive[y]:
                        deg[y] -= 1
                        if deg[y] < 3:
                            alive[y] = False
                            q.append(y)
            core = [x for x in range(n) if alive[x]]
            if core:
                # Found a proper subgraph with delta >= 3! Block its edges.
                core_set = set(core)
                sub_edges = []
                for x in core:
                    for y in adj[x]:
                        if x < y and y in core_set:
                            if not ((x == eu and y == ev_node) or (x == ev_node and y == eu)):
                                sub_edges.append((x, y))
                bad_sub = sub_edges
                break

        if bad_sub is None:
            # Check 2-connectivity
            # Check if any vertex is a cut-vertex
            cut = False
            for rem in range(n):
                start = 1 if rem == 0 else 0
                vis = {start}
                st = [start]
                while st:
                    x = st.pop()
                    for y in adj[x]:
                        if y != rem and y not in vis:
                            vis.add(y)
                            st.append(y)
                if len(vis) < n - 1:
                    cut = True
                    break
            if not cut:
                solver.delete()
                return (adj, edges), iters, "SAT"
            else:
                # Block this exact graph
                solver.add_clause([-ev(u, v) for (u, v) in edges])
        else:
            solver.add_clause([-ev(u, v) for (u, v) in bad_sub])

    solver.delete()
    return None, iters, "TIMEOUT"


def test_oriented_k2_quotient(m, target_edges, timeout=15.0):
    """Test if there exists an oriented simple graph D on m vertices with:
    - Delta+ <= 2, Delta- <= 2
    - |E(D)| >= target_edges
    - For every simple cycle Z of length L with s Out-Out vertices,
      [2L - s, 3L - 2s] contains no power of 2.
    """
    t0 = time.time()
    # Directed edge var d(u, v) for u != v
    dvar = {}
    nxt = 1
    for u in range(m):
        for v in range(m):
            if u != v:
                dvar[(u, v)] = nxt
                nxt += 1

    clauses = []
    # Simple: at most one of (u, v), (v, u)
    for u in range(m):
        for v in range(u + 1, m):
            clauses.append([-dvar[(u, v)], -dvar[(v, u)]])

    # Delta+ <= 2 and Delta- <= 2
    for u in range(m):
        out_lits = [dvar[(u, v)] for v in range(m) if v != u]
        enc = CardEnc.atmost(lits=out_lits, bound=2, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)

        in_lits = [dvar[(v, u)] for v in range(m) if v != u]
        enc = CardEnc.atmost(lits=in_lits, bound=2, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)

    # Total edges >= target_edges
    all_d = list(dvar.values())
    enc = CardEnc.atleast(lits=all_d, bound=target_edges, top_id=nxt - 1, encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    nxt = max(nxt, enc.nv + 1)

    # Forbid directed C3 (s=0 -> [6,9] hits 8)
    for a in range(m):
        for b in range(m):
            if b == a:
                continue
            for c in range(m):
                if c == a or c == b:
                    continue
                if a < b and a < c:
                    clauses.append([-dvar[(a, b)], -dvar[(b, c)], -dvar[(c, a)]])

    # Forbid ALL underlying C4 (since L=4 always hits 8)
    # Use undirected helper u(a, b) = d(a,b) | d(b,a)
    uvar = {}
    for a in range(m):
        for b in range(a + 1, m):
            uvar[(a, b)] = nxt
            nxt += 1
            clauses.append([-dvar[(a, b)], uvar[(a, b)]])
            clauses.append([-dvar[(b, a)], uvar[(a, b)]])
            clauses.append([-uvar[(a, b)], dvar[(a, b)], dvar[(b, a)]])

    def uv(a, b):
        return uvar[(a, b)] if a < b else uvar[(b, a)]

    for a in range(m):
        for b in range(a + 1, m):
            for c in range(b + 1, m):
                for d in range(c + 1, m):
                    clauses.append([-uv(a, b), -uv(b, c), -uv(c, d), -uv(d, a)])
                    clauses.append([-uv(a, b), -uv(b, d), -uv(d, c), -uv(c, a)])
                    clauses.append([-uv(a, c), -uv(c, b), -uv(b, d), -uv(d, a)])

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    while time.time() - t0 < timeout:
        if not solver.solve():
            solver.delete()
            return None, iters, "UNSAT"
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [set() for _ in range(m)]
        dir_edges = set()
        for (u, v), var in dvar.items():
            if var in model:
                dir_edges.add((u, v))
                adj[u].add(v)
                adj[v].add(u)

        # Find any simple cycle Z whose interval [2L - s, 3L - 2s] hits POW2
        bad_cycle = None
        for start in range(m):
            # DFS for simple cycles with min vertex = start
            stack = [(start, [start])]
            while stack and bad_cycle is None:
                curr, path = stack.pop()
                for nb in adj[curr]:
                    if nb == start and len(path) >= 3:
                        if path[1] < path[-1]:  # canonical direction
                            L = len(path)
                            # Count Out-Out vertices (sources on cycle)
                            s = 0
                            for i in range(L):
                                prv = path[(i - 1) % L]
                                cur = path[i]
                                nxt_v = path[(i + 1) % L]
                                if (cur, prv) in dir_edges and (cur, nxt_v) in dir_edges:
                                    s += 1
                            lo, hi = 2 * L - s, 3 * L - 2 * s
                            if any(lo <= p <= hi for p in POW2):
                                bad_cycle = list(path)
                                break
                    elif nb > start and nb not in path:
                        stack.append((nb, path + [nb]))
            if bad_cycle is not None:
                break

        if bad_cycle is None:
            solver.delete()
            return (dir_edges, len(dir_edges)), iters, "SAT"
        else:
            # Block this oriented cycle
            L = len(bad_cycle)
            cl = []
            for i in range(L):
                u = bad_cycle[i]
                v = bad_cycle[(i + 1) % L]
                if (u, v) in dir_edges:
                    cl.append(-dvar[(u, v)])
                else:
                    cl.append(-dvar[(v, u)])
            solver.add_clause(cl)

    solver.delete()
    return None, iters, "TIMEOUT"


if __name__ == "__main__":
    print("=== PROBE 1: Minimal 2-connected C4-free mixed-degree graphs (n=10..15) ===", flush=True)
    for n in range(10, 16):
        res, iters, status = find_minimal_c4free_mixed(n, max_h=4, timeout=4.0)
        if res is not None:
            adj, edges = res
            degs = sorted([len(adj[u]) for u in range(n)], reverse=True)
            print(f"n={n}: FOUND ({status}, iters={iters}), degs={degs}, |E|={len(edges)}", flush=True)
        else:
            print(f"n={n}: {status} (iters={iters})", flush=True)

    print("\n=== PROBE 2: Max edges in oriented K2-quotient D (m=6..12) ===", flush=True)
    for m in range(6, 13):
        best = 0
        for e in range(2 * m - 3, m - 1, -1):
            res, iters, status = test_oriented_k2_quotient(m, e, timeout=2.5)
            if status == "SAT":
                best = e
                print(f"m={m}: max |E(D)| >= {e} (ratio={e/m:.3f}, iters={iters})", flush=True)
                break
            elif status == "TIMEOUT":
                print(f"m={m}, e={e}: TIMEOUT (iters={iters})", flush=True)
                continue
            else:
                print(f"m={m}, e={e}: UNSAT (iters={iters})", flush=True)
        else:
            print(f"m={m}: max |E(D)| < {m}", flush=True)
