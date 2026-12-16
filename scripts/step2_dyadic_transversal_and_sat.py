#!/usr/bin/env python3
"""
Step 2 (Point 3):
Compute relational features across our adversarial benchmark set:
  - Total # of C_4, C_8, C_16 cycles
  - Min / Max / Mean number of power-of-2 cycles per edge (testing counting laws!)
  - Exact dyadic transversal number tau_pow2(G): minimum number of edges whose removal
    destroys ALL power-of-2 cycles in G (computed via exact hitting-set SAT / RC2).
"""
from pysat.solvers import Cadical195
from pysat.card import CardEnc
from overnight_track1_b4prime import build_blanusa1, build_flower, build_mcgee

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0: val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1: adj[i].append(j); adj[j].append(i)
    return n, adj

def all_pow2_cycles(n, adj, max_L=16):
    targets = [L for L in (4, 8, 16) if L <= min(n, max_L)]
    tset = set(targets)
    cycs = []
    seen = set()
    for start in range(n):
        def dfs(u, vis, path):
            L = len(path)
            if L in tset and start in adj[u]:
                p = list(path)
                if p[1] > p[-1]: p = [p[0]] + p[1:][::-1]
                tp = tuple(p)
                if tp not in seen:
                    seen.add(tp)
                    cycs.append(tp)
            if L == max(targets): return
            for w in adj[u]:
                if w > start and not (vis & (1 << w)):
                    dfs(w, vis | (1 << w), path + [w])
        dfs(start, 1 << start, [start])
    return cycs

def analyze_relational(name, n, adj, max_L=16):
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    e_id = {e: i + 1 for i, e in enumerate(edges)}
    cycs = all_pow2_cycles(n, adj, max_L=max_L)
    cnt_by_L = {}
    edge_hits = {e: 0 for e in edges}
    cyc_edge_ids = []
    for c in cycs:
        L = len(c)
        cnt_by_L[L] = cnt_by_L.get(L, 0) + 1
        c_eids = []
        for i in range(L):
            a, b = c[i], c[(i + 1) % L]
            e = (a, b) if a < b else (b, a)
            edge_hits[e] += 1
            c_eids.append(e_id[e])
        cyc_edge_ids.append(c_eids)
    # Exact dyadic transversal number via iterative bound k = 1, 2, ...
    tau = None
    for k in range(1, len(edges) + 1):
        s = Cadical195()
        for cl in cyc_edge_ids:
            s.add_clause(cl)
        cnf = CardEnc.atmost(lits=list(range(1, len(edges) + 1)), bound=k, top_id=len(edges))
        for cl in cnf.clauses: s.add_clause(cl)
        ok = s.solve()
        s.delete()
        if ok:
            tau = k; break
    hvals = list(edge_hits.values())
    print(f"{name:16s} (n={n:2d}, m={len(edges):2d}): pow2_cycs={cnt_by_L}, "
          f"edge_hits=[min={min(hvals)}, max={max(hvals)}, avg={sum(hvals)/len(hvals):.1f}], tau_pow2={tau}", flush=True)

if __name__ == "__main__":
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    adj_p = [[] for _ in range(10)]
    for a, b in pet_edges: adj_p[a].append(b); adj_p[b].append(a)
    analyze_relational("Petersen", 10, adj_p)

    tk4 = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(6,7),(7,8),(8,6),(9,10),(10,11),(11,9),
           (0,3),(1,6),(2,9),(4,7),(5,10),(8,11)]
    adj_tk = [[] for _ in range(12)]
    for a, b in tk4: adj_tk[a].append(b); adj_tk[b].append(a)
    analyze_relational("Trunc(K4)", 12, adj_tk)

    adj_h = [[] for _ in range(14)]
    for i in range(14):
        for j in [(i+1)%14, (i+(5 if i%2==0 else -5))%14]:
            if j not in adj_h[i]: adj_h[i].append(j); adj_h[j].append(i)
    analyze_relational("Heawood", 14, adj_h)

    n, adj = parse_g6("M?AAD?WoR_AoJ?Ag?")
    analyze_relational("M14_outlier", n, adj)

    n, adj = build_blanusa1()
    analyze_relational("Blanusa-1", n, adj)

    n, adj = build_flower(5)
    analyze_relational("Flower J_5", n, adj)
