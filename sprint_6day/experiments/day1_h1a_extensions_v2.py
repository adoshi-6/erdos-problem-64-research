#!/usr/bin/env python3
"""
Sprint Day 1 (v2, fast symmetry-broken local-patch SAT):
1. Non-Cubic H1a local patch: root C5 = (0,1,2,3,4), deg(0..4) >= 3 (NO upper bound!),
   every edge incident to 0..4 lies on a C5 inside 0..N-1, no C4 or C8.
   (If SAT: gives an explicit counterexample patch showing where deg >= 4 breaks H1a!
    If UNSAT: proves H1a extends to ALL delta >= 3 graphs!)
2. Cubic H1a+ local patch (C3 or C5, no C4/C8):
   (a) Root C3 = (0,1,2) + spokes (0,3),(1,4),(2,5), interior verts {0..5} exact deg 3,
       all edges incident to 0..5 on C3 or C5, no C4 or C8.
   (b) Root C5 = (0,1,2,3,4) + spokes (0,5),(1,6),(2,7),(3,8),(4,9), interior verts {0..4} exact deg 3,
       all 10 fixed edges on C3 or C5, no C4 or C8.
"""
import subprocess, os, time

def atmost_k_seq(lits, k, top_id):
    m = len(lits)
    if k >= m: return [], top_id
    if k == 0: return [[-x] for x in lits], top_id
    clauses = []
    s = [[0] * k for _ in range(m - 1)]
    for i in range(m - 1):
        for j in range(k):
            top_id += 1; s[i][j] = top_id
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k): clauses.append([-s[0][j]])
    for i in range(1, m - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])
    clauses.append([-lits[m - 1], -s[m - 2][k - 1]])
    return clauses, top_id

def atleast_k_seq(lits, k, top_id):
    return atmost_k_seq([-x for x in lits], len(lits) - k, top_id)

def find_forbidden_cycle(n, adj, forbidden_lens):
    for target in forbidden_lens:
        if target > n: break
        for s in range(n - target + 1):
            vis = [False] * n; vis[s] = True
            path = [s]
            def dfs(u, depth):
                if depth == target - 1:
                    return s in adj[u]
                for v in adj[u]:
                    if v > s and not vis[v]:
                        vis[v] = True; path.append(v)
                        if dfs(v, depth + 1): return True
                        path.pop(); vis[v] = False
                return False
            if dfs(s, 0): return path[:]
    return None

def run_cadical(num_vars, clauses, tmp_path, timeout_s=30):
    with open(tmp_path, "w") as f:
        f.write(f"p cnf {num_vars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    try:
        p = subprocess.run(["cadical", "-q", tmp_path], capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    if p.returncode == 20: return None
    if p.returncode != 10: raise RuntimeError(f"cadical rc={p.returncode}")
    model = set()
    for line in p.stdout.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                val = int(tok)
                if val > 0: model.add(val)
    return model

def add_edge_on_C3_or_C5(u, v, n, evar, clauses, top_id, allow_c3=True, forced_present=False):
    cands = [x for x in range(n) if x != u and x != v]
    guard = [] if forced_present else [-evar[(u, v)]]
    if allow_c3:
        top_id += 1; is_c3 = top_id
        tri_lits = []
        for x in cands:
            top_id += 1; tw = top_id
            clauses.append([-tw, evar[(u, x)]])
            clauses.append([-tw, evar[(x, v)]])
            tri_lits.append(tw)
        clauses.append(guard + [-is_c3] + tri_lits)
    else:
        is_c3 = None

    pos = {}
    for t in range(3):
        for x in cands:
            top_id += 1; pos[(t, x)] = top_id
    for t in range(3):
        row = [pos[(t, x)] for x in cands]
        if allow_c3:
            clauses.append(guard + [is_c3] + row)
        else:
            clauses.append(guard + row)
        c_amo, top_id = atmost_k_seq(row, 1, top_id)
        clauses.extend(c_amo)
    for x in cands:
        col = [pos[(t, x)] for t in range(3)]
        c_amo, top_id = atmost_k_seq(col, 1, top_id)
        clauses.extend(c_amo)
    for x in cands:
        clauses.append([-pos[(0, x)], evar[(u, x)]])
        clauses.append([-pos[(2, x)], evar[(x, v)]])
    for t in (0, 1):
        for x in cands:
            for y in cands:
                if x == y: continue
                clauses.append([-pos[(t, x)], -pos[(t + 1, y)], evar[(x, y)]])
    return top_id

def run_patch(label, n, fixed_edges, deg3_verts, deg_ge3_verts, cubic_cap, req_fixed_edges, req_inc_verts, allow_c3, timeout_s=30):
    t0 = time.time()
    evar = {}; edges = []; vid = 1
    for u in range(n):
        for v in range(u + 1, n):
            evar[(u, v)] = vid; evar[(v, u)] = vid
            edges.append((u, v, vid)); vid += 1
    top_id = vid - 1; clauses = []
    for (u, v) in fixed_edges:
        clauses.append([evar[(u, v)]])
    for u in range(n):
        inc = [evar[(u, v)] for v in range(n) if v != u]
        if cubic_cap:
            c_amo, top_id = atmost_k_seq(inc, 3, top_id); clauses.extend(c_amo)
        if u in deg3_verts or u in deg_ge3_verts:
            c_alo, top_id = atleast_k_seq(inc, 3, top_id); clauses.extend(c_alo)
    # Eager C4
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(a + 1, n):
                if c == b: continue
                for d in range(b + 1, n):
                    if d == c: continue
                    clauses.append([-evar[(a, b)], -evar[(b, c)], -evar[(c, d)], -evar[(d, a)]])
    done_e = set()
    for (u, v) in req_fixed_edges:
        e = (min(u, v), max(u, v))
        if e not in done_e:
            done_e.add(e)
            top_id = add_edge_on_C3_or_C5(u, v, n, evar, clauses, top_id, allow_c3=allow_c3, forced_present=True)
    for u in req_inc_verts:
        for v in range(n):
            if v == u: continue
            e = (min(u, v), max(u, v))
            if e not in done_e:
                done_e.add(e)
                top_id = add_edge_on_C3_or_C5(u, v, n, evar, clauses, top_id, allow_c3=allow_c3, forced_present=False)

    tmp_path = f"/tmp/sprint2_{label}_{n}.cnf"
    iters = 0
    while True:
        if time.time() - t0 > timeout_s:
            print(f"[{label}] N={n} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)"); break
        res = run_cadical(top_id, clauses, tmp_path, timeout_s=max(5, int(timeout_s - (time.time() - t0))))
        if res == "TIMEOUT":
            print(f"[{label}] N={n} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)"); break
        if res is None:
            print(f"[{label}] N={n} UNSAT ({iters} iters, {time.time()-t0:.2f}s)"); break
        iters += 1
        adj = [set() for _ in range(n)]; elist = []
        for u, v, ev in edges:
            if ev in res: adj[u].add(v); adj[v].add(u); elist.append((u, v))
        cyc = find_forbidden_cycle(n, adj, (4, 8))
        if cyc is None:
            degs = [len(adj[u]) for u in range(n)]
            print(f"[{label}] N={n} SAT ({iters} iters, {time.time()-t0:.2f}s) |E|={len(elist)} degs={degs}")
            print(f"  EDGES={elist}")
            break
        L = len(cyc)
        clauses.append([-evar[(cyc[i], cyc[(i + 1) % L])] for i in range(L)])
    if os.path.exists(tmp_path): os.remove(tmp_path)

if __name__ == "__main__":
    c5 = [(0,1),(1,2),(2,3),(3,4),(4,0)]
    sp5 = [(0,5),(1,6),(2,7),(3,8),(4,9)]
    print("=== 1. Non-Cubic H1a Patch (deg(0..4) >= 3, NO deg<=3 cap, C5-only, no C4/C8) ===")
    for n in (12, 14, 16):
        run_patch("NonCubic_H1a_patch", n, c5 + sp5, set(), set(range(5)), False, c5 + sp5, set(), allow_c3=False, timeout_s=25)

    print("\n=== 2. Cubic H1a+ Patch A (root C5 + 5 spokes, deg<=3, C3 or C5, no C4/C8) ===")
    for n in (12, 14, 16):
        run_patch("H1aplus_C5root", n, c5 + sp5, set(range(5)), set(), True, c5 + sp5, set(), allow_c3=True, timeout_s=25)

    c3 = [(0,1),(1,2),(2,0)]
    sp3 = [(0,3),(1,4),(2,5)]
    print("\n=== 3. Cubic H1a+ Patch B (root C3 + 3 spokes, interior 0..5 deg=3, all inc edges on C3/C5, no C4/C8) ===")
    for n in (12, 14, 16):
        run_patch("H1aplus_C3root", n, c3 + sp3, set(range(6)), set(), True, c3 + sp3, set(range(6)), allow_c3=True, timeout_s=25)
