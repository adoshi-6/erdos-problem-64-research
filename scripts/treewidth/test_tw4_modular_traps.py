import time
import itertools
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def get_2disjoint_crossing_sums(G, L_ports, R_ports):
    """
    For each unordered pair of left ports {la, lb} and right ports {ra, rb},
    compute all possible values of len(P1) + len(P2) + 2 where P1, P2 are
    vertex-disjoint simple paths in G joining {la, lb} to {ra, rb}.
    """
    n = G.number_of_nodes()
    adj = [list(G.neighbors(u)) for u in range(n)]
    # Collect all simple paths between L_ports and R_ports
    paths = {}
    for l in L_ports:
        for r in R_ports:
            res = []
            st = [(l, 0, 1 << l)]
            while st:
                cur, d, mask = st.pop()
                if cur == r:
                    res.append((d, mask))
                    continue
                for nb in adj[cur]:
                    if not (mask & (1 << nb)):
                        st.append((nb, d + 1, mask | (1 << nb)))
            paths[(l, r)] = res

    sums_by_pair = {}
    all_diag_sums = set()
    for i in range(3):
        for j in range(i + 1, 3):
            la, lb = L_ports[i], L_ports[j]
            ra, rb = R_ports[i], R_ports[j]
            s = set()
            # Pairing 1: (la->ra, lb->rb)
            for d1, m1 in paths[(la, ra)]:
                for d2, m2 in paths[(lb, rb)]:
                    if (m1 & m2) == 0:
                        s.add(d1 + d2 + 2)
            # Pairing 2: (la->rb, lb->ra)
            for d1, m1 in paths[(la, rb)]:
                for d2, m2 in paths[(lb, ra)]:
                    if (m1 & m2) == 0:
                        s.add(d1 + d2 + 2)
            sums_by_pair[(i, j)] = sorted(s)
            all_diag_sums |= s
    return sums_by_pair, sorted(all_diag_sums)

def has_cycle_len(G, L):
    n = G.number_of_nodes()
    if L > n: return False
    adj = [list(G.neighbors(u)) for u in range(n)]
    for s in range(n):
        st = [(s, 1, 1 << s)]
        while st:
            cur, d, mask = st.pop()
            if d == L:
                if s in adj[cur]: return True
                continue
            for nb in adj[cur]:
                if nb > s and not (mask & (1 << nb)):
                    st.append((nb, d + 1, mask | (1 << nb)))
    return False

def search_tw4_modular_trap(n_T, trap_mod, max_time=12):
    """
    Search for a connected C4-free, C8-free 3-left, 3-right subcubic transfer block T on n_T vertices:
    - L_ports = [0, 1, 2] (deg 2 in T), R_ports = [3, 4, 5] (deg 2 in T), internal 6..n_T-1 (deg 3 in T)
    - Connected, no C4, no C8 inside T, and NO C4 in T1 + T2 (so no edge (li, lj) and (ri, rj) simultaneously!)
    - Every diagonal 2-disjoint-path crossing sum (x1 + x2 + 2) is 0 mod trap_mod (or all congruent mod trap_mod)!
    """
    t0 = time.time()
    solver = Cadical153()
    evar = {}
    nxt = 1
    for u in range(n_T):
        for v in range(u + 1, n_T):
            evar[(u, v)] = nxt
            nxt += 1
    def E(u, v):
        return evar[(min(u, v), max(u, v))]

    # Degrees: 0..5 have deg 2, 6..n_T-1 have deg 3
    for u in range(n_T):
        d_req = 2 if u < 6 else 3
        inc = [E(u, v) for v in range(n_T) if v != u]
        cnf1 = CardEnc.atleast(lits=inc, bound=d_req, top_id=nxt - 1)
        nxt = max(nxt, cnf1.nv + 1)
        for cl in cnf1.clauses:
            solver.add_clause(cl)
        cnf2 = CardEnc.atmost(lits=inc, bound=d_req, top_id=nxt - 1)
        nxt = max(nxt, cnf2.nv + 1)
        for cl in cnf2.clauses:
            solver.add_clause(cl)

    # Forbid C4 inside T
    for a in range(n_T):
        for b in range(a + 1, n_T):
            for c in range(a + 1, n_T):
                if c == b: continue
                for d in range(c + 1, n_T):
                    if d == b: continue
                    solver.add_clause([-E(a, c), -E(c, b), -E(b, d), -E(d, a)])

    # Forbid C4 across T1--T2 boundary: cannot have BOTH edge (i, j) in L and edge (3+i, 3+j) in R
    for i in range(3):
        for j in range(i + 1, 3):
            solver.add_clause([-E(i, j), -E(3 + i, 3 + j)])

    iters = 0
    while time.time() - t0 < max_time:
        iters += 1
        if not solver.solve():
            return ("UNSAT", iters, time.time() - t0, None)
        model = set(l for l in solver.get_model() if l > 0)
        G = nx.Graph()
        G.add_nodes_from(range(n_T))
        edges = []
        for (u, v), ev in evar.items():
            if ev in model:
                G.add_edge(u, v)
                edges.append((u, v))
        if not nx.is_connected(G) or has_cycle_len(G, 8):
            solver.add_clause([-E(u, v) for u, v in edges])
            continue
        # Also check T1 + T2 (two chained copies) for C8!
        T2 = nx.Graph()
        for u, v in edges:
            T2.add_edge(u, v)
            T2.add_edge(u + n_T, v + n_T)
        for i in range(3):
            T2.add_edge(3 + i, i + n_T)
        if has_cycle_len(T2, 4) or has_cycle_len(T2, 8):
            solver.add_clause([-E(u, v) for u, v in edges])
            continue

        sums_by_pair, all_diag = get_2disjoint_crossing_sums(G, [0, 1, 2], [3, 4, 5])
        if not all_diag:
            solver.add_clause([-E(u, v) for u, v in edges])
            continue
        # Check if all_diag lies in a SINGLE residue class mod trap_mod (for trap_mod=3 or 4)
        mods = {x % trap_mod for x in all_diag}
        if len(mods) == 1:
            return ("SAT", iters, time.time() - t0, (edges, all_diag, sums_by_pair, nx.is_bipartite(G)))
        solver.add_clause([-E(u, v) for u, v in edges])
    return ("TIMEOUT", iters, time.time() - t0, None)

print("=== TREEWIDTH-4 3-PORT CUBIC TRANSFER BLOCK MODULAR-TRAP SEARCH ===")
for trap_mod in [3, 4]:
    for n_T in [6, 8, 10]:
        res, iters, dt, info = search_tw4_modular_trap(n_T, trap_mod, max_time=10)
        if info:
            edges, all_diag, sbp, bip = info
            print(f"mod {trap_mod}, n_T={n_T:2d}: {res:7s} in {iters:4d} iters ({dt:.2f}s) | bip={bip} | diag_sums={all_diag} | per_pair={sbp}")
        else:
            print(f"mod {trap_mod}, n_T={n_T:2d}: {res:7s} in {iters:4d} iters ({dt:.2f}s)")
