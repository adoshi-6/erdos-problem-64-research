#!/usr/bin/env python3
"""
Phase 9 Task C: Local-Patch SAT Solver for H1b (with H1a C5-only Control!)

Tests whether a local patch on N vertices around a root edge e0 = (0, 1) (or root C5 for H1a control)
can satisfy:
  - Every vertex in the patch has degree <= 3
  - Every interior vertex (within distance r of root) has exact degree 3
  - Every interior edge lies on a simple C5 (control) OR simple C5 or C9 (H1b) inside the patch
  - No simple C4, C8 (control) or no simple C4, C8, C16 (H1b) anywhere in the patch

Uses /usr/bin/cadical with explicit witness-path variables for interior edges + eager C4 + lazy C8/C16 CEGAR.
"""
import subprocess, os, time, sys

def atmost_k_seq(lits, k, top_id):
    m = len(lits)
    if k >= m: return [], top_id
    clauses = []
    if k == 0:
        return [[-x] for x in lits], top_id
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

def add_edge_on_C5_or_C9(u, v, n, evar, clauses, top_id, allow_c9=True):
    """
    Encode: edge (u, v) lies on a simple C5 (u - w1 - w2 - w3 - v)
    OR (if allow_c9) a simple C9 (u - w1 - w2 - w3 - w4 - w5 - w6 - w7 - v) inside 0..n-1.
    """
    if allow_c9:
        top_id += 1; is_c5 = top_id
        max_steps = 7
    else:
        is_c5 = None
        max_steps = 3

    # pos[t][x] for t in 0..max_steps-1, x in 0..n-1 (x != u, x != v)
    cands = [x for x in range(n) if x != u and x != v]
    pos = {}
    for t in range(max_steps):
        for x in cands:
            top_id += 1; pos[(t, x)] = top_id

    # Exactly 1 vertex at step t (for t < 3 always; for t >= 3 when not is_c5)
    for t in range(max_steps):
        row = [pos[(t, x)] for x in cands]
        if t < 3 or not allow_c9:
            clauses.append(row)
        else:
            clauses.append([is_c5] + row)
        # At most 1 at step t (pairwise or sequential)
        c_amo, top_id = atmost_k_seq(row, 1, top_id)
        clauses.extend(c_amo)

    # Distinctness: each vertex x used at most once across all active steps
    for x in cands:
        col = [pos[(t, x)] for t in range(max_steps)]
        c_amo, top_id = atmost_k_seq(col, 1, top_id)
        clauses.extend(c_amo)

    # Edge links:
    # Step 0 adjacent to u
    for x in cands:
        clauses.append([-pos[(0, x)], evar[(u, x)]])
    # Step t -> t+1
    for t in range(max_steps - 1):
        for x in cands:
            for y in cands:
                if x == y: continue
                if t < 2 or not allow_c9:
                    clauses.append([-pos[(t, x)], -pos[(t + 1, y)], evar[(x, y)]])
                else:
                    clauses.append([is_c5, -pos[(t, x)], -pos[(t + 1, y)], evar[(x, y)]])
    # Closing edge to v:
    if not allow_c9:
        for x in cands:
            clauses.append([-pos[(2, x)], evar[(x, v)]])
    else:
        # If is_c5: pos[2][x] -> edge(x, v)
        for x in cands:
            clauses.append([-is_c5, -pos[(2, x)], evar[(x, v)]])
        # If not is_c5: pos[6][x] -> edge(x, v)
        for x in cands:
            clauses.append([is_c5, -pos[(6, x)], evar[(x, v)]])
    return top_id

def run_patch_test(label, n, fixed_edges, interior_verts, interior_edges, allow_c9, forbidden_lens, timeout_s=120):
    t0 = time.time()
    evar = {}; edges = []; vid = 1
    for u in range(n):
        for v in range(u + 1, n):
            evar[(u, v)] = vid; evar[(v, u)] = vid
            edges.append((u, v, vid)); vid += 1
    top_id = vid - 1
    clauses = []

    # Fix root edges
    for (u, v) in fixed_edges:
        clauses.append([evar[(u, v)]])

    # Degree <= 3 for all vertices; degree == 3 for interior_verts
    for u in range(n):
        inc = [evar[(u, v)] for v in range(n) if v != u]
        c_amo, top_id = atmost_k_seq(inc, 3, top_id)
        clauses.extend(c_amo)
        if u in interior_verts:
            c_alo, top_id = atleast_k_seq(inc, 3, top_id)
            clauses.extend(c_alo)

    # Interior edges must lie on C5 (or C5/C9)
    for (u, v) in interior_edges:
        top_id = add_edge_on_C5_or_C9(u, v, n, evar, clauses, top_id, allow_c9=allow_c9)

    # Eager C4 blocking if n <= 24 (else lazy C4 + C8 + C16)
    if n <= 20:
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(a + 1, n):
                    if c == b: continue
                    for d in range(b + 1, n):
                        if d == c: continue
                        clauses.append([-evar[(a, b)], -evar[(b, c)], -evar[(c, d)], -evar[(d, a)]])

    init_vars = top_id; init_cls = len(clauses)
    tmp_path = f"/tmp/phase9_{label}_{n}.cnf"
    iters = 0
    while True:
        rem = timeout_s - (time.time() - t0)
        if rem <= 1:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            print(f"[{label}] N={n} vars={init_vars} init_cls={init_cls} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)")
            return "TIMEOUT"
        res = run_cadical(top_id, clauses, tmp_path, timeout_s=max(5, int(rem)))
        if res == "TIMEOUT":
            if os.path.exists(tmp_path): os.remove(tmp_path)
            print(f"[{label}] N={n} vars={init_vars} init_cls={init_cls} TIMEOUT ({iters} iters, {time.time()-t0:.2f}s)")
            return "TIMEOUT"
        if res is None:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            print(f"[{label}] N={n} vars={init_vars} init_cls={init_cls} UNSAT ({iters} iters, {time.time()-t0:.2f}s)")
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
            degs = [len(adj[u]) for u in range(n)]
            print(f"[{label}] N={n} vars={init_vars} init_cls={init_cls} SAT ({iters} iters, {time.time()-t0:.2f}s) |E|={len(elist)} degs={degs}")
            print(f"  PATCH_EDGES: {elist}")
            return "SAT"
        L = len(cyc)
        clauses.append([-evar[(cyc[i], cyc[(i + 1) % L])] for i in range(L)])

if __name__ == "__main__":
    # 1. CONTROL: H1a (C5 only, no C4/C8) on root C5 (0-1-2-3-4-0) + spokes (0-5, 1-6, 2-7, 3-8, 4-9)
    # Wait: in H1a, spokes at adjacent vertices could theoretically share a vertex (triangle),
    # so only fix root C5 = (0,1,2,3,4), plus ONE spoke (0,5) and ONE spoke (1,6) (or fix all 5 spokes distinct if C3-free).
    # Even cleaner: fix root C5 = (0,1,2,3,4) with interior_verts = {0,1,2,3,4}, fix spoke (0,5) and (1,6) where 5 != 6 (by C4/H1a proof, w0 != w1 if w0-w2 exists; actually let's test BOTH with 5 fixed distinct spokes AND with 2 fixed spokes!)
    c5_edges = [(0,1),(1,2),(2,3),(3,4),(4,0)]
    spokes = [(0,5),(1,6),(2,7),(3,8),(4,9)]
    print("=== CONTROL 1: H1a Local Patch (C5-only, no C4/C8, root C5 + 5 spokes) ===")
    for n in (12, 14, 16):
        run_patch_test("H1a_CTRL", n, c5_edges + spokes, set(range(5)), c5_edges + spokes,
                       allow_c9=False, forbidden_lens=(4, 8), timeout_s=60)

    print("\n=== TEST 2: H1b Local Patch r=1 (C5 or C9, no C4/C8/C16, root e0=(0,1) + 4 incident edges) ===")
    r1_edges = [(0,1),(0,2),(0,3),(1,4),(1,5)]
    for n in (20, 30, 40):
        run_patch_test("H1b_r1", n, r1_edges, {0, 1}, r1_edges,
                       allow_c9=True, forbidden_lens=(4, 8, 16), timeout_s=90)

    print("\n=== TEST 3: H1b Local Patch r=2 (C5 or C9, no C4/C8/C16, root e0 + depth-1 + depth-2 tree = 13 edges) ===")
    r2_edges = [(0,1),(0,2),(0,3),(1,4),(1,5),
                (2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13)]
    for n in (30, 40):
        run_patch_test("H1b_r2", n, r2_edges, {0, 1, 2, 3, 4, 5}, r2_edges,
                       allow_c9=True, forbidden_lens=(4, 8, 16), timeout_s=180)
