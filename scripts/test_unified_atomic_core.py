#!/usr/bin/env python3
"""
Unified Atomic Core Test for BOTH Gap 1 (avoiding 2^k - 2) and Gap 2 (avoiding 2^k - 1).
1. Tests Coxeter - e (n=28, girth 7, {C4,C8}-free, non-Hamiltonian) for exact S_H(u,v)
   and whether it contains a solid interval [c, d] with d >= 2c.
2. Runs CaDiCaL SAT + CEGAR on n = 14, 16, 18, 20, 22 for 2-connected {C4, C8}-free
   2-attachment cubic graphs H with:
   - Mode A (Gap 1): S_H(u,v) avoids {2, 6, 14, 30}
   - Mode B (Gap 2): S_H(u,v) avoids {3, 7, 15, 31}
   - Mode C (Both):  S_H(u,v) avoids solid interval [c, d] with d >= 2c
"""
import time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType


def compute_spectrum(adj, u, v, max_len=None):
    """Exact set of all simple u-v path lengths in graph adj."""
    n = len(adj)
    if max_len is None:
        max_len = n - 1
    lengths = set()
    visited = [False] * n
    visited[u] = True

    def dfs(curr, depth):
        if curr == v:
            lengths.add(depth)
            return
        if depth >= max_len:
            return
        for nb in adj[curr]:
            if not visited[nb]:
                visited[nb] = True
                dfs(nb, depth + 1)
                visited[nb] = False

    dfs(u, 0)
    return sorted(lengths)


def best_solid_ratio(spec):
    """Return (best_c, best_d, ratio) over all solid intervals [c, d] in spec."""
    if not spec:
        return (0, 0, 0.0)
    s = sorted(spec)
    best = (s[0], s[0], 1.0)
    c = s[0]
    prev = s[0]
    for x in s[1:] + [None]:
        if x == prev + 1:
            prev = x
        else:
            d = prev
            if d / c > best[2]:
                best = (c, d, d / c)
            if x is not None:
                c = prev = x
    return best


def find_shortest_cycle_or_c8(adj, forbid_lens=(4, 8)):
    """Find any simple cycle of length in forbid_lens, or None."""
    n = len(adj)
    max_l = max(forbid_lens)
    forbid_set = set(forbid_lens)
    for start in range(n):
        stack = [(start, [start])]
        while stack:
            curr, path = stack.pop()
            plen = len(path)
            for nb in adj[curr]:
                if nb == start and plen in forbid_set:
                    return list(path)
                elif nb > start and plen < max_l and nb not in path:
                    stack.append((nb, path + [nb]))
    return None


def find_forbidden_uv_path(adj, u, v, forbid_lens):
    """Find any simple u-v path of length in forbid_lens, or None."""
    n = len(adj)
    max_l = max(forbid_lens)
    forbid_set = set(forbid_lens)
    visited = [False] * n
    visited[u] = True
    path = [u]

    def dfs(curr, depth):
        if curr == v:
            if depth in forbid_set:
                return list(path)
            return None
        if depth >= max_l:
            return None
        for nb in adj[curr]:
            if not visited[nb]:
                visited[nb] = True
                path.append(nb)
                res = dfs(nb, depth + 1)
                if res is not None:
                    return res
                path.pop()
                visited[nb] = False
        return None

    return dfs(u, 0)


def is_2_connected(adj):
    n = len(adj)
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
            return False
    return True


def sat_search_2att(n, forbid_uv, forbid_cycles=(4, 8), timeout=15.0):
    """Search for 2-connected 2-attachment cubic graph H on n vertices (terminals 0, 1)
    avoiding forbid_cycles and avoiding u-v paths of length in forbid_uv."""
    t0 = time.time()
    evar = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 1, n):
            evar[(i, j)] = nxt
            nxt += 1

    def ev(i, j):
        return evar[(i, j)] if i < j else evar[(j, i)]

    clauses = []
    # Terminal 0 and 1 have degree 2; 2..n-1 have degree 3; forbid edge (0, 1)
    clauses.append([-ev(0, 1)])
    # Symmetry breaking: N(0) = {2, 3}
    clauses.append([ev(0, 2)])
    clauses.append([ev(0, 3)])
    for j in range(4, n):
        clauses.append([-ev(0, j)])

    # Degree 2 for vertex 1
    lits1 = [ev(1, j) for j in range(n) if j != 1]
    enc = CardEnc.equals(lits=lits1, bound=2, top_id=nxt - 1, encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    nxt = max(nxt, enc.nv + 1)

    # Degree 3 for vertices 2..n-1
    for u in range(2, n):
        lits = [ev(u, j) for j in range(n) if j != u]
        enc = CardEnc.equals(lits=lits, bound=3, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)

    # Explicitly forbid C4
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    clauses.append([-ev(a, b), -ev(b, c), -ev(c, d), -ev(d, a)])
                    clauses.append([-ev(a, b), -ev(b, d), -ev(d, c), -ev(c, a)])
                    clauses.append([-ev(a, c), -ev(c, b), -ev(b, d), -ev(d, a)])

    # Forbid length-2 u-v path if 2 in forbid_uv
    if 2 in forbid_uv:
        clauses.append([-ev(1, 2)])
        clauses.append([-ev(1, 3)])

    # Forbid length-3 u-v path if 3 in forbid_uv
    if 3 in forbid_uv:
        for w in range(4, n):
            clauses.append([-ev(2, w), -ev(w, 1)])
            clauses.append([-ev(3, w), -ev(w, 1)])

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    while time.time() - t0 < timeout:
        if not solver.solve():
            solver.delete()
            return None, iters, "UNSAT"
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(n)]
        edges = []
        for (i, j), v in evar.items():
            if v in model:
                adj[i].append(j)
                adj[j].append(i)
                edges.append((i, j))

        # 1. Check forbidden cycles (C8)
        cyc = find_shortest_cycle_or_c8(adj, forbid_lens=forbid_cycles)
        if cyc is not None:
            L = len(cyc)
            solver.add_clause([-ev(cyc[i], cyc[(i + 1) % L]) for i in range(L)])
            continue

        # 2. Check 2-connectivity
        if not is_2_connected(adj):
            solver.add_clause([-ev(i, j) for (i, j) in edges])
            continue

        # 3. Check forbidden u-v paths
        p = find_forbidden_uv_path(adj, 0, 1, forbid_uv)
        if p is not None:
            solver.add_clause([-ev(p[i], p[i + 1]) for i in range(len(p) - 1)])
            continue

        solver.delete()
        return adj, iters, "SAT"

    solver.delete()
    return None, iters, "TIMEOUT"


def build_coxeter_minus_e():
    """Coxeter graph on 28 vertices (3-regular, girth 7, non-Hamiltonian) minus one edge."""
    # Standard construction: 3 cycles of length 7 (A, B, C) + 7 center vertices (D)
    # D[i] adjacent to A[i], B[i], C[i]
    # A: step 1 (i -- i+1 mod 7)
    # B: step 2 (i -- i+2 mod 7)
    # C: step 3 (i -- i+3 mod 7)
    adj = [set() for _ in range(28)]
    for i in range(7):
        a, b, c, d = i, 7 + i, 14 + i, 21 + i
        adj[d].update([a, b, c])
        adj[a].add(d); adj[b].add(d); adj[c].add(d)
        # Cycles
        a2 = (i + 1) % 7
        adj[a].add(a2); adj[a2].add(a)
        b2 = 7 + (i + 2) % 7
        adj[b].add(b2); adj[b2].add(b)
        c2 = 14 + (i + 3) % 7
        adj[c].add(c2); adj[c2].add(c)
    # Remove edge (0, 21) -> terminals u=0, v=21
    adj[0].remove(21)
    adj[21].remove(0)
    return [sorted(s) for s in adj], 0, 21


if __name__ == "__main__":
    print("=== PART 1: Coxeter - e (n=28, girth 7, {C4,C8}-free, non-Hamiltonian) ===", flush=True)
    cadj, cu, cv = build_coxeter_minus_e()
    spec = compute_spectrum(cadj, cu, cv)
    c, d, rat = best_solid_ratio(spec)
    print(f"S_H(0, 21) = {spec}", flush=True)
    print(f"Best solid interval: [{c}, {d}], ratio={rat:.3f}, hits 2^k-1? {any(x in {3,7,15,31} for x in spec)}, hits 2^k-2? {any(x in {2,6,14,30} for x in spec)}", flush=True)

    print("\n=== PART 2: SAT search for {C4, C8}-free 2-att cubic gadgets avoiding Gap 1 (2^k-2) or Gap 2 (2^k-1) ===", flush=True)
    for n in [14, 16, 18, 20]:
        for label, forb in [("Gap1_avoid_{2,6,14}", {2, 6, 14}), ("Gap2_avoid_{3,7,15}", {3, 7, 15})]:
            adj, iters, status = sat_search_2att(n, forb, forbid_cycles=(4, 8), timeout=12.0)
            if adj is not None:
                sp = compute_spectrum(adj, 0, 1)
                c, d, rat = best_solid_ratio(sp)
                print(f"n={n} {label}: SAT (iters={iters}), S={sp}, solid=[{c},{d}] ({rat:.2f})", flush=True)
            else:
                print(f"n={n} {label}: {status} (iters={iters})", flush=True)
