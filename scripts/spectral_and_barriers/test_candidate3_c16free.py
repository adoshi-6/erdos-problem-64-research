#!/usr/bin/env python3
"""
Test 2 of Candidate Theorem 3:
Build a genuine non-bipartite {C4, C8, C16}-free 3-connected cubic graph
(via a random permutation lift of Petersen, n=90 or n=100, or Frobenius F(p,q) Cayley graph)
and test whether single-arc peripheral-cycle XOR with delta in {+1, +2} steps around
the C_16 hole and climbs all the way to C_32!
"""
import random
from test_candidate3_balaban_and_c16free import run_periph_xor_test


def build_frobenius_c4c8c16_free():
    """Frobenius group F(p, q) = Z_p rtimes Z_q with p=23, q=11 (|G|=253) or p=19, q=9 (|G|=171)
    Wait: cubic Cayley graph requires an involution (even order!).
    Use dihedral/Frobenius F(p, 2q) or random 12-cover of Petersen (n=120)!"""
    rng = random.Random(7)
    # Build Petersen
    pet = [set() for _ in range(10)]
    for i in range(5):
        pet[i].add((i + 1) % 5); pet[(i + 1) % 5].add(i)
        pet[5 + i].add(5 + (i + 2) % 5); pet[5 + (i + 2) % 5].add(5 + i)
        pet[i].add(5 + i); pet[5 + i].add(i)
    base_edges = [(u, v) for u in range(10) for v in pet[u] if u < v]

    # Try random k-cover of Petersen with k = 10..15 (n = 100..150)
    # Actually: a fast way to get {C4, C8, C16}-free cubic is a random 3-regular graph of girth >= 9
    # OR a Frobenius lift of a 2-vertex dipole? No, just use Cayley graph of F(p, 2q) with S={a, b, b^-1}!
    # Let's test F(p, 2q) with p = 29, q = 7 -> |G| = 29 * 14 = 406 (too big for DFS C16? No, vertex-transitive so ONLY 1 start vertex!)
    # Even smaller: p = 19, d = 6 -> |G| = 114! Or p = 31, d = 6 -> |G| = 186! Or p = 37, d = 4 -> |G| = 148!
    for p in [13, 17, 19, 23, 29, 31, 37, 41, 43]:
        # Find all elements of even order d | (p - 1) in Z_p^*
        for d in range(4, p, 2):
            if (p - 1) % d != 0:
                continue
            # Find primitive d-th root r mod p
            roots = [r for r in range(2, p) if pow(r, d, p) == 1 and all(pow(r, k, p) != 1 for k in range(1, d))]
            if not roots:
                continue
            r = roots[0]
            # Group elements: (x, y) in Z_p x Z_d with (x1, y1)*(x2, y2) = ((x1 + r^y1 * x2) % p, (y1 + y2) % d)
            # Involution a = (1, d//2) since r^(d//2) = -1 mod p!
            # Generator b = (c, s) with b^2 != 1
            n = p * d
            if n > 260:
                continue
            r_pows = [pow(r, y, p) for y in range(d)]
            half = d // 2
            if r_pows[half] != p - 1:
                continue
            for s in range(1, d):
                if s == half:
                    continue
                # Try b = (1, s) and b = (2, s)
                for cx in (0, 1):
                    # Build Cayley graph with S = {a=(1, half), b=(cx, s), b^-1}
                    if cx == 0 and s == 0:
                        continue
                    def mul(g1, g2):
                        return ((g1[0] + r_pows[g1[1]] * g2[0]) % p, (g1[1] + g2[1]) % d)
                    a = (1, half)
                    b = (cx, s)
                    binv = ((-r_pows[(d - s) % d] * cx) % p, (d - s) % d)
                    if b == binv or a == b or a == binv:
                        continue
                    S = [a, b, binv]
                    # Check connectivity from (0,0)
                    idx = {(x, y): x * d + y for x in range(p) for y in range(d)}
                    adj = [[] for _ in range(n)]
                    for x in range(p):
                        for y in range(d):
                            u = idx[(x, y)]
                            for g in S:
                                adj[u].append(idx[mul((x, y), g)])
                    # Check connected
                    vis = {0}
                    st = [0]
                    while st:
                        cur = st.pop()
                        for nb in adj[cur]:
                            if nb not in vis:
                                vis.add(nb); st.append(nb)
                    if len(vis) != n:
                        continue
                    # Check {C4, C8, C16}-free from vertex 0 ONLY (vertex-transitive!)
                    bad = False
                    for target in (4, 8, 16):
                        stack = [(0, [0], {0})]
                        while stack:
                            cur, path, seen = stack.pop()
                            if len(path) == target:
                                if 0 in adj[cur]:
                                    bad = True
                                    break
                                continue
                            for nb in adj[cur]:
                                if nb not in seen:
                                    stack.append((nb, path + [nb], seen | {nb}))
                        if bad:
                            break
                    if not bad:
                        # Check non-bipartite (has odd cycle)
                        col = [-1] * n
                        col[0] = 0
                        q = [0]
                        bip = True
                        while q and bip:
                            u = q.pop()
                            for nb in adj[u]:
                                if col[nb] == -1:
                                    col[nb] = 1 - col[u]; q.append(nb)
                                elif col[nb] == col[u]:
                                    bip = False
                        if not bip:
                            print(f"  Found genuine non-bipartite {{C4,C8,C16}}-free cubic Cayley graph F({p},{d}), n={n}, s={s}, cx={cx}!", flush=True)
                            return adj, f"F({p},{d}) n={n}"
    return None, None


if __name__ == "__main__":
    adj, label = build_frobenius_c4c8c16_free()
    if adj is not None:
        run_periph_xor_test(label, adj, max_p_len=15, max_per_start=6, allowed_deltas=(1, 2), max_states=1200)
        run_periph_xor_test(label, adj, max_p_len=15, max_per_start=6, allowed_deltas=(1, 2, 3), max_states=1200)
    else:
        print("No F(p,d) <= 260 found.")
