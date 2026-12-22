#!/usr/bin/env python3
"""
Phase 7 Route 9: Exact computation of ex_pow2(n) using /usr/bin/cadical (zero external deps).
Uses sequential counter cardinality encoding + eager C4 blocking + lazy C8/C16/C32 CEGAR.
"""
import subprocess, tempfile, os, time, sys

def find_pow2_cycle(n, adj):
    for target in (4, 8, 16, 32):
        if target > n:
            break
        for start in range(n):
            vis = [False] * n
            vis[start] = True
            path = [start]
            def dfs(u, depth):
                if depth == target - 1:
                    return start in adj[u]
                for v in adj[u]:
                    if v > start and not vis[v]:
                        vis[v] = True
                        path.append(v)
                        if dfs(v, depth + 1):
                            return True
                        path.pop()
                        vis[v] = False
                return False
            if dfs(start, 0):
                return path[:]
    return None

def atleast_seq(lits, k, top_id):
    """Sinz sequential counter encoding sum(lits) >= k <=> sum(-lits) <= len(lits) - k."""
    nlits = [-x for x in lits]
    m = len(nlits)
    ub = m - k
    if ub < 0:
        return [[1], [-1]], top_id
    if ub >= m:
        return [], top_id
    clauses = []
    if ub == 0:
        for x in nlits:
            clauses.append([-x])
        return clauses, top_id
    # s[i][j] for i in 0..m-2, j in 0..ub-1
    s = [[0] * ub for _ in range(m - 1)]
    for i in range(m - 1):
        for j in range(ub):
            top_id += 1
            s[i][j] = top_id
    clauses.append([-nlits[0], s[0][0]])
    for j in range(1, ub):
        clauses.append([-s[0][j]])
    for i in range(1, m - 1):
        clauses.append([-nlits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, ub):
            clauses.append([-nlits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-nlits[i], -s[i - 1][ub - 1]])
    clauses.append([-nlits[m - 1], -s[m - 2][ub - 1]])
    return clauses, top_id

def run_cadical(num_vars, clauses, tmp_path):
    with open(tmp_path, "w") as f:
        f.write(f"p cnf {num_vars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    p = subprocess.run(["cadical", "-q", tmp_path], capture_output=True, text=True)
    if p.returncode == 20:
        return None
    if p.returncode != 10:
        raise RuntimeError(f"cadical rc={p.returncode}: {p.stderr}")
    model = set()
    for line in p.stdout.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                val = int(tok)
                if val > 0:
                    model.add(val)
    return model

def solve_ex_pow2(n, min_m, min_deg=0, two_conn=False, timeout_s=30):
    t0 = time.time()
    edges = []
    evar = {}
    vid = 1
    for u in range(n):
        for v in range(u + 1, n):
            evar[(u, v)] = vid
            evar[(v, u)] = vid
            edges.append((u, v, vid))
            vid += 1
    top_id = vid - 1
    clauses = []
    c_card, top_id = atleast_seq([x[2] for x in edges], min_m, top_id)
    clauses.extend(c_card)
    if min_deg > 0:
        for u in range(n):
            inc = [evar[(u, v)] for v in range(n) if v != u]
            cd, top_id = atleast_seq(inc, min_deg, top_id)
            clauses.extend(cd)
    # Eager C4 blocking
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(a + 1, n):
                if c == b: continue
                for d in range(b + 1, n):
                    if d == c: continue
                    clauses.append([-evar[(a, b)], -evar[(b, c)], -evar[(c, d)], -evar[(d, a)]])

    tmp_path = f"/tmp/ex_pow2_{n}_{min_m}.cnf"
    iters = 0
    while True:
        if time.time() - t0 > timeout_s:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            return ("TIMEOUT", None, iters, time.time() - t0)
        model = run_cadical(top_id, clauses, tmp_path)
        if model is None:
            if os.path.exists(tmp_path): os.remove(tmp_path)
            return ("UNSAT", None, iters, time.time() - t0)
        iters += 1
        adj = [set() for _ in range(n)]
        for u, v, ev in edges:
            if ev in model:
                adj[u].add(v); adj[v].add(u)
        cyc = find_pow2_cycle(n, adj)
        if cyc is None:
            if two_conn:
                bad = False
                for rm in range(n):
                    st_v = 1 if rm == 0 else 0
                    seen = {st_v}; q = [st_v]
                    while q:
                        cur = q.pop()
                        for nb in adj[cur]:
                            if nb != rm and nb not in seen:
                                seen.add(nb); q.append(nb)
                    if len(seen) < n - 1:
                        bad = True; break
                if bad:
                    clauses.append([-ev for _, _, ev in edges if ev in model])
                    continue
            if os.path.exists(tmp_path): os.remove(tmp_path)
            return ("SAT", [(u, v) for u, v, ev in edges if ev in model], iters, time.time() - t0)
        L = len(cyc)
        clauses.append([-evar[(cyc[i], cyc[(i + 1) % L])] for i in range(L)])

if __name__ == "__main__":
    print("=== Exact ex_pow2(n) for n = 4..14 (unrestricted) ===")
    for n in range(4, 15):
        best_m = 0
        best_edges = None
        start_m = max(n - 1, (3 * n) // 2 - 2)
        for m in range(start_m, 2 * n):
            st, elist, iters, dt = solve_ex_pow2(n, m, timeout_s=25)
            if st == "SAT":
                best_m = m; best_edges = elist
            elif st == "UNSAT":
                flag = " >= 3n/2 !!" if 2 * best_m >= 3 * n else ""
                print(f"n={n:2d}: ex_pow2(n) = {best_m:2d} (m/n = {best_m/n:.4f}, 3n/2 = {1.5*n:.1f}){flag} [iters={iters}, {dt:.2f}s]")
                if best_edges and 2 * best_m >= 3 * n:
                    degs = [0]*n
                    for u, v in best_edges: degs[u]+=1; degs[v]+=1
                    print(f"   WITNESS degs={sorted(degs)} edges={best_edges}")
                break
            else:
                print(f"n={n:2d}: m={m} TIMEOUT (best so far={best_m})")
                break
