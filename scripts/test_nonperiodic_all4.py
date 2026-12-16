#!/usr/bin/env python3
"""
Exact exhaustive DFS over non-periodic all-4-wide {C4, C8}-free bipartite cubic tubes:
L_0 -M0- L_1 -M1- L_2 -M2- L_3 ...
where every internal layer L_1, ..., L_{k-1} has degree 3, and NO C4 or C8 exists!
Finds the EXACT maximum number of consecutive internal layers of size 4!
"""
from itertools import combinations

def gen_c4free_4x4(num_edges):
    res = []
    for comb in combinations(range(16), num_edges):
        rows = [0, 0, 0, 0]
        cols = [0, 0, 0, 0]
        for idx in comb:
            r, c = idx // 4, idx % 4
            rows[r] |= (1 << c)
            cols[c] |= (1 << r)
        if any(x.bit_count() > 3 for x in rows) or any(x.bit_count() > 3 for x in cols):
            continue
        ok = True
        for i in range(4):
            for j in range(i + 1, 4):
                if (rows[i] & rows[j]).bit_count() >= 2:
                    ok = False; break
            if not ok: break
        if ok:
            res.append((tuple(rows), tuple(cols)))
    return res

def has_c8_new_layer(adj, start_nodes):
    """Check if any C8 passes through any vertex in start_nodes."""
    for start in start_nodes:
        def dfs(u, vis, length):
            if length == 7:
                return start in adj[u]
            for w in adj[u]:
                if w != start and not (vis & (1 << w)):
                    if dfs(w, vis | (1 << w), length + 1):
                        return True
            return False
        if dfs(start, 1 << start, 0):
            return True
    return False

def max_all4_depth(e0, e1, max_layers=8):
    """Find max number of matrices M_0, M_1, ..., M_{d-1} (with e0, e1, e0, e1, ...) without C4 or C8."""
    m_by_e = {}
    by_rdeg = {}
    for e in {e0, e1}:
        mats = gen_c4free_4x4(e)
        m_by_e[e] = mats
        d = {}
        for rM, cM in mats:
            rd = tuple(x.bit_count() for x in rM)
            d.setdefault(rd, []).append((rM, cM))
        by_rdeg[e] = d

    # Symmetry breaking on M_0: sort row_degs and col_degs descending
    m0_sym = []
    for rM, cM in m_by_e[e0]:
        rd = tuple(x.bit_count() for x in rM)
        cd = tuple(x.bit_count() for x in cM)
        if rd == tuple(sorted(rd, reverse=True)) and cd == tuple(sorted(cd, reverse=True)):
            # Also check no 2-layer C8 inside M_0 itself
            adj = [[] for _ in range(8)]
            for u in range(4):
                for v in range(4):
                    if (rM[u] >> v) & 1:
                        adj[u].append(4 + v); adj[4 + v].append(u)
            if not has_c8_new_layer(adj, [0, 1, 2, 3]):
                m0_sym.append((rM, cM))

    best_depth = 0
    best_seq = None
    nodes_explored = 0

    def dfs(depth, prev_rM, prev_cM, adj):
        nonlocal best_depth, best_seq, nodes_explored
        nodes_explored += 1
        if depth > best_depth:
            best_depth = depth
            best_seq = depth
        if depth >= max_layers:
            return True # reached cap!
        e_next = e1 if (depth % 2 == 1) else e0
        # Required row_degs of next matrix = 3 - col_degs(prev)
        need_rd = tuple(3 - x.bit_count() for x in prev_cM)
        cands = by_rdeg[e_next].get(need_rd, [])
        base_prev = 4 * (depth - 1)
        base_curr = 4 * depth
        base_next = 4 * (depth + 1)
        for rM, cM in cands:
            # 3-layer C4 check: prev_rM * rM must have no entry >= 2
            bad = False
            for u in range(4):
                for w in range(4):
                    if (prev_rM[u] & cM[w]).bit_count() >= 2:
                        bad = True; break
                if bad: break
            if bad:
                continue
            # Add edges to adj
            new_adj = [list(a) for a in adj] + [[], [], [], []]
            for u in range(4):
                for v in range(4):
                    if (rM[u] >> v) & 1:
                        new_adj[base_curr + u].append(base_next + v)
                        new_adj[base_next + v].append(base_curr + u)
            # Check C8 touching the new layer
            if has_c8_new_layer(new_adj, [base_next, base_next+1, base_next+2, base_next+3]):
                continue
            if dfs(depth + 1, rM, cM, new_adj):
                return True
        return False

    for r0, c0 in m0_sym:
        adj0 = [[] for _ in range(8)]
        for u in range(4):
            for v in range(4):
                if (r0[u] >> v) & 1:
                    adj0[u].append(4 + v); adj0[4 + v].append(u)
        if dfs(1, r0, c0, adj0):
            break
    return best_depth, nodes_explored

if __name__ == "__main__":
    for e0, e1 in [(3, 9), (9, 3), (4, 8), (8, 4), (5, 7), (7, 5), (6, 6)]:
        d, nodes = max_all4_depth(e0, e1, max_layers=6)
        print(f"e=({e0},{e1}): max_matrices={d} (max internal deg-3 layers={d-1}), nodes={nodes}", flush=True)
