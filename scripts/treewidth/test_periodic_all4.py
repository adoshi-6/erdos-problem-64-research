#!/usr/bin/env python3
"""
Exhaustively test whether ANY period-2 translation-invariant all-4-wide
bipartite cubic tube (... - L0 -A- L1 -B- L2 -A- L3 -B- ...) is {C4, C8}-free!
Every vertex in L0 has deg_A(u) + deg_B^T(u) = 3, and in L1 has deg_A^T(v) + deg_B(v) = 3.
"""
from itertools import combinations

def gen_c4free_4x4(num_edges):
    """All 4x4 0/1 matrices with num_edges 1s, max row/col sum <= 3, no 2x2 all-1s (no C4)."""
    res = []
    cells = [(r, c) for r in range(4) for c in range(4)]
    for comb in combinations(range(16), num_edges):
        rows = [0, 0, 0, 0]
        cols = [0, 0, 0, 0]
        for idx in comb:
            r, c = idx // 4, idx % 4
            rows[r] |= (1 << c)
            cols[c] |= (1 << r)
        if any(x.bit_count() > 3 for x in rows) or any(x.bit_count() > 3 for x in cols):
            continue
        # No C4: no two rows share >= 2 columns
        ok = True
        for i in range(4):
            for j in range(i + 1, 4):
                if (rows[i] & rows[j]).bit_count() >= 2:
                    ok = False; break
            if not ok: break
        if ok:
            res.append((tuple(rows), tuple(cols)))
    return res

def has_c4_or_c8_ring(A_rows, B_rows, P=10):
    """Build ring of length P (even, >= 10 so wrap-around doesn't create fake C8) and check C4, C8."""
    n = 4 * P
    adj = [[] for _ in range(n)]
    for t in range(P):
        nt = (t + 1) % P
        M = A_rows if (t % 2 == 0) else B_rows
        for u in range(4):
            m = M[u]
            for v in range(4):
                if (m >> v) & 1:
                    a, b = 4*t + u, 4*nt + v
                    adj[a].append(b); adj[b].append(a)
    # Check C4 on layers 0, 1, 2
    for u in range(8):
        for w in range(u + 1, min(n, u + 12)):
            cnt = sum(1 for x in adj[u] if x in adj[w])
            if cnt >= 2:
                return True
    # Check C8 starting from any vertex in layer 0 or 1
    for start in range(8):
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

if __name__ == "__main__":
    # Group matrices by (row_degs, col_degs)
    for eA, eB in [(6, 6), (5, 7), (4, 8), (3, 9)]:
        mA = gen_c4free_4x4(eA)
        mB = gen_c4free_4x4(eB)
        # Index mB by (row_degs_B, col_degs_B) where we need:
        # row_degs(A) + col_degs(B) == (3,3,3,3) and col_degs(A) + row_degs(B) == (3,3,3,3)
        by_degB = {}
        for rB, cB in mB:
            key = (tuple(x.bit_count() for x in rB), tuple(x.bit_count() for x in cB))
            by_degB.setdefault(key, []).append((rB, cB))
        # Also break symmetry on A: only take A where row 0 is lexicographically smallest or just sample/dedup?
        # Wait: how many mA are there? Let's print!
        found = 0
        checked = 0
        # Deduplicate A up to row/col permutations? No, just test! Let's check size first.
        seen_A_canonical = set()
        # Keep only A with row_degs sorted descending (symmetry breaking on L0) and col_degs sorted descending (on L1)
        mA_sym = []
        for rA, cA in mA:
            rd = tuple(x.bit_count() for x in rA)
            cd = tuple(x.bit_count() for x in cA)
            if rd == tuple(sorted(rd, reverse=True)) and cd == tuple(sorted(cd, reverse=True)):
                mA_sym.append((rA, cA, rd, cd))
        print(f"e=({eA},{eB}): |mA|={len(mA)}, |mA_sym|={len(mA_sym)}, |mB|={len(mB)}", flush=True)
        for rA, cA, rdA, cdA in mA_sym:
            need_rB = tuple(3 - x for x in cdA)
            need_cB = tuple(3 - x for x in rdA)
            cands = by_degB.get((need_rB, need_cB), [])
            for rB, cB in cands:
                # Quick 3-layer C4 check: A*B and B*A must have no entry >= 2!
                bad = False
                for u in range(4):
                    for w in range(4):
                        # common neighbors between u in L0 and w in L2 via L1
                        if (rA[u] & cB[w]).bit_count() >= 2:
                            bad = True; break
                        if (rB[u] & cA[w]).bit_count() >= 2:
                            bad = True; break
                    if bad: break
                if bad:
                    continue
                checked += 1
                if not has_c4_or_c8_ring(rA, rB, P=10):
                    found += 1
                    print(f"  FOUND {{C4,C8}}-FREE PERIOD-2 ALL-4 TUBE! A={rA}, B={rB}", flush=True)
                    break
            if found >= 3:
                break
        print(f"  -> checked {checked} C4-free pairs, found {found} {{C4,C8}}-free!", flush=True)
