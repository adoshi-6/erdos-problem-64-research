#!/usr/bin/env python3
"""
Sprint Day 1 — H1a+ and Non-Cubic H1a Local-Patch SAT Tests
1. H1a+ (Cubic, C3 or C5): Does every connected cubic graph in which every edge lies on a
   C3 or a C5 contain a C4 or a C8?
   (Tests local patch: root edge (0,1) + depth-1/2 interior vertices of exact deg 3,
    all interior edges on C3 or C5, no C4 or C8.)
2. Non-cubic H1a (delta >= 3, C5 only): Does every graph with delta >= 3 in which every edge
   lies on a C5 contain a C4 or a C8?
   (Tests local patch: root C5 (0..4), interior vertices have deg >= 3 (no upper bound 3!),
    all edges incident to 0..4 on C5, no C4 or C8.)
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

def run_cadical(num_vars, clauses, tmp_path, timeout_s=60):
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

def add_edge_on_C3_or_C5(u, v, n, evar, clauses, top_id, allow_c3=True):
    """If edge (u,v) is present, it lies on a C3 (u-w-v) or C5 (u-w1-w2-w3-v)."""
    cands = [x for x in range(n) if x != u and x != v]
    if allow_c3:
        top_id += 1; is_c3 = top_id
    else:
        is_c3 = None

    # If allow_c3: is_c3 -> exists x in cands with (u,x) and (x,v)
    if allow_c3:
        tri_lits = []
        for x in cands:
            top_id += 1; tw = top_id
            clauses.append([-tw, evar[(u, x)]])
            clauses.append([-tw, evar[(x, v)]])
            tri_lits.append(tw)
        clauses.append([-evar[(u, v)], -is_c3] + tri_lits)

    # C5 witness: pos[0..2][x]
    pos = {}
    for t in range(3):
        for x in cands:
            top_id += 1; pos[(t, x)] = top_id
    for t in range(3):
        row = [pos[(t, x)] for x in cands]
        if allow_c3:
            clauses.append([-evar[(u, v)], is_c3] + row)
        else:
            clauses.append([-evar[(u, v)]] + row)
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

def test_full_graph(label, n, cubic, allow_c3, forbidden_lens, timeout_s=45):
    """Test if a FULL graph on n vertices with deg == 3 (or >= 3) has EVERY edge on C3/C5 and no C4/C8."""
    t0 = time.time()
    evar = {}; edges = []; vid = 1
    for u in range(n):
        for v in range(u + 1, n):
            evar[(u, v)] = vid; evar[(v, u)] = vid
            edges.append((u, v, vid)); vid += 1
    top_id = vid - 1
    clauses = []
    # Symmetry breaking: root edge (0,1), and deg(0) >= 3 with neighbors 1,2,3
    clauses.append([evar[(0, 1)]])
    clauses.append([evar[(0, 2)]])
    clauses.append([evar[(0, 3)]])
    for u in range(n):
        inc = [evar[(u, v)] for v in range(n) if v != u]
        c_alo, top_id = atleast_k_seq(inc, 3, top_id)
        clauses.extend(c_alo)
        if cubic:
            c_amo, top_id = atmost_k_seq(inc, 3, top_id)
            clauses.extend(c_amo)
    # Eager C4
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(a + 1, n):
                if c == b: continue
                for d in range(b + 1, n):
                    if d == c: continue
                    clauses.append([-evar[(a, b)], -evar[(b, c)], -evar[(c, d)], -evar[(d, a)]])
    # Every present edge lies on C3 or C5 (for small n <= 16, encode for ALL edges!)
    for u, v, _ in edges:
        top_id = add_edge_on_C3_or_C5(u, v, n, evar, clauses, top_id, allow_c3=allow_c3)

    tmp_path = f"/tmp/sprint_{label}_{n}.cnf"
    iters = 0
    while True:
        rem = timeout_s - (time.time() - t0)
        if rem <= 1:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            print(f"[{label}] N={n} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)")
            return "TIMEOUT"
        res = run_cadical(top_id, clauses, tmp_path, timeout_s=max(5, int(rem)))
        if res == "TIMEOUT":
            if os.path.exists(tmp_path): os.remove(tmp_path)
            print(f"[{label}] N={n} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)")
            return "TIMEOUT"
        if res is None:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            print(f"[{label}] N={n} UNSAT ({iters} iters, {time.time()-t0:.2f}s)")
            return "UNSAT"
        iters += 1
        adj = [set() for _ in range(n)]
        elist = []
        for u, v, ev in edges:
            if ev in res:
                adj[u].add(v); adj[v].add(u); elist.append((u, v))
        cyc = find_forbidden_cycle(n, adj, forbidden_lens)
        if cyc is None:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            degs = sorted(len(adj[u]) for u in range(n))
            print(f"[{label}] N={n} SAT ({iters} iters, {time.time()-t0:.2f}s) |E|={len(elist)} degs={degs}")
            print(f"  EDGES: {elist}")
            return "SAT"
        L = len(cyc)
        clauses.append([-evar[(cyc[i], cyc[(i + 1) % L])] for i in range(L)])

if __name__ == "__main__":
    print("=== 1. Non-Cubic H1a (delta >= 3, every edge on C5, no C4/C8) for N = 10..16 ===")
    for n in range(10, 17):
        test_full_graph("NonCubic_H1a", n, cubic=False, allow_c3=False, forbidden_lens=(4, 8), timeout_s=45)

    print("\n=== 2. Cubic H1a+ (deg == 3, every edge on C3 or C5, no C4/C8) — local patch on root C3 + 3 spokes + depth-1 ===")
    # Test local patch: root triangle (0,1,2), spokes (0,3),(1,4),(2,5), interior verts 0..5 all deg 3,
    # all edges incident to 0..2 AND 3..5? Start with root C3 (0,1,2) + spokes (0,3),(1,4),(2,5) + 6 depth-2 edges,
    # interior verts {0,1,2,3,4,5}, interior edges = all 12 fixed edges on C3 or C5, no C4/C8!
    for n in (12, 14, 16, 18):
        t0 = time.time()
        evar = {}; edges = []; vid = 1
        for u in range(n):
            for v in range(u + 1, n):
                evar[(u, v)] = vid; evar[(v, u)] = vid
                edges.append((u, v, vid)); vid += 1
        top_id = vid - 1; clauses = []
        fixed = [(0,1),(1,2),(2,0),(0,3),(1,4),(2,5)]
        for (u, v) in fixed: clauses.append([evar[(u, v)]])
        for u in range(n):
            inc = [evar[(u, v)] for v in range(n) if v != u]
            c_amo, top_id = atmost_k_seq(inc, 3, top_id); clauses.extend(c_amo)
            if u < 6:
                c_alo, top_id = atleast_k_seq(inc, 3, top_id); clauses.extend(c_alo)
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(a + 1, n):
                    if c == b: continue
                    for d in range(b + 1, n):
                        if d == c: continue
                        clauses.append([-evar[(a, b)], -evar[(b, c)], -evar[(c, d)], -evar[(d, a)]])
        # Every edge incident to 0..5 must lie on C3 or C5
        for u in range(6):
            for v in range(u + 1, n):
                top_id = add_edge_on_C3_or_C5(u, v, n, evar, clauses, top_id, allow_c3=True)
        tmp_path = f"/tmp/sprint_H1aplus_{n}.cnf"
        iters = 0
        while True:
            res = run_cadical(top_id, clauses, tmp_path, timeout_s=45)
            if res == "TIMEOUT":
                print(f"[H1a+_patch] N={n} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)"); break
            if res is None:
                print(f"[H1a+_patch] N={n} UNSAT ({iters} iters, {time.time()-t0:.2f}s)"); break
            iters += 1
            adj = [set() for _ in range(n)]; elist = []
            for u, v, ev in edges:
                if ev in res: adj[u].add(v); adj[v].add(u); elist.append((u, v))
            cyc = find_forbidden_cycle(n, adj, (4, 8))
            if cyc is None:
                print(f"[H1a+_patch] N={n} SAT ({iters} iters, {time.time()-t0:.2f}s) |E|={len(elist)} EDGES={elist}"); break
            L = len(cyc)
            clauses.append([-evar[(cyc[i], cyc[(i + 1) % L])] for i in range(L)])
        if os.path.exists(tmp_path): os.remove(tmp_path)
