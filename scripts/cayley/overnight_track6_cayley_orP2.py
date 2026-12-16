#!/usr/bin/env python3
"""
Overnight Track 6B:
Attack Dual Cubic Cayley Groups Gamma = O rtimes P_2 (normal odd Hall subgroup O <= Gamma):
1. Verify UNIVERSAL C_16 (or C_8) word for ALL Dihedral groups D_{2m} = Z_m rtimes Z_2 (Type I and Type II)!
2. Test ALL Frobenius groups F(p, 2^k) = Z_p rtimes Z_{2^k} (p odd prime, 2^k | (p-1)) for Type I and Type II
   cubic Cayley graphs: find the EXACT universal power-of-2 cycle word (or maximum required exponent 2^k)!
"""
from collections import deque

def check_dihedral_all(m_list):
    print("=== Subtrack 6B-1: Dihedral Groups D_{2m} = Z_m rtimes Z_2 ===")
    # Check Type I: S = {s r^i, s r^j, s r^k} -> by automorphism shift i=0, j=1 (if gcd(j-i, m)=1) or general
    # Wait: test universal word of length 16 in {a, b, c}!
    # Word W_16: want alternating sum of indices = 0 in Z_m, simple walk for ALL m >= 3!
    # Try finding a universal simple C_8 or C_16 word in D_{2m} for all odd m >= 3:
    # First test a candidate C_16 word!
    # In D_{2m}, a = s*r^0, b = s*r^x, c = s*r^y (x, y distinct nonzero mod m, <x, y> = Z_m).
    # For any even word s_1 s_2 ... s_{2L} of reflections, its value is r^Delta where
    # Delta = sum_{t=1}^L (idx(s_{2t}) - idx(s_{2t-1})).
    # Wait: if we choose:
    #   a at odd: 3 times, even: 3 times (6 total)
    #   b at odd: 3 times, even: 3 times (6 total)
    #   c at odd: 2 times, even: 2 times (4 total)
    # Let's test if W_16 = (a, b, c, a, b, c, b, a, c, b, a, c, a, b, a, b)? Wait: let's search for a universal W_16!
    from itertools import product
    def test_word_dihedral(word):
        L = len(word)
        # Check adjacent distinct cyclically
        if any(word[i] == word[(i + 1) % L] for i in range(L)):
            return False
        # Check net coefficient of a, b, c is 0
        net = {0: 0, 1: 0, 2: 0}
        for idx, ch in enumerate(word):
            net[ch] += (1 if idx % 2 == 1 else -1)
        if any(v != 0 for v in net.values()):
            return False
        # Check simplicity on D_{2m} for all odd m in [3, 5, 7, 9, 11, 13, 15, 17, 19, 21] and all generating (x, y)
        for m in [5, 7, 9, 11, 13, 15]:
            for x in range(1, m):
                for y in range(x + 1, m):
                    # Check gcd(x, y, m) == 1
                    from math import gcd
                    if gcd(gcd(x, y), m) != 1: continue
                    # Trace walk: state = (rot, flip)
                    idx_map = {0: 0, 1: x, 2: y}
                    rot, flip = 0, 0
                    vis = set()
                    ok = True
                    for ch in word:
                        if (rot, flip) in vis:
                            ok = False; break
                        vis.add((rot, flip))
                        # Multiply on right by (s r^k): (r^rot s^flip)(s r^k)
                        k = idx_map[ch]
                        if flip == 0:
                            rot = (rot + k) % m if False else (k - rot) % m # wait: r^rot * (s r^k) = s r^{k - rot}
                            flip = 1
                        else:
                            # (s r^rot) * (s r^k) = r^{k - rot}
                            rot = (k - rot) % m
                            flip = 0
                    if not ok or (rot, flip) != (0, 0):
                        return False
        return True

    # Actually let's check what minimum power-of-2 cycle exists in EVERY Type-I D_{2m} (m=3..21)!
    for m in m_list:
        max_min_pow2 = 0
        worst = None
        from math import gcd
        for x in range(1, m):
            for y in range(x + 1, m):
                if gcd(gcd(x, y), m) != 1: continue
                # Build Cayley graph of D_{2m} with S = {s, s r^x, s r^y}
                # Vertices: 0..m-1 (rotations), m..2m-1 (reflections s r^t)
                n = 2 * m
                adj = [[] for _ in range(n)]
                for t in range(m):
                    # (r^t) * (s r^k) = s r^{k - t}
                    for k in (0, x, y):
                        u = t
                        v = m + (k - t) % m
                        adj[u].append(v); adj[v].append(u)
                # Find smallest pow2 cycle through vertex 0
                found_p = None
                for target in (4, 8, 16, 32):
                    if target > n: break
                    def dfs(u, vis, length):
                        if length == target - 1:
                            return 0 in adj[u]
                        for w in adj[u]:
                            if w != 0 and not (vis & (1 << w)):
                                if dfs(w, vis | (1 << w), length + 1):
                                    return True
                        return False
                    if dfs(0, 1, 0):
                        found_p = target; break
                if found_p is None or found_p > max_min_pow2:
                    max_min_pow2 = found_p or 999
                    worst = (x, y)
        print(f"  D_{2*m:2d} (m={m:2d}, Type I): worst min pow2 cycle = C_{max_min_pow2} (at x,y={worst})", flush=True)

def check_frobenius_2k():
    print("\n=== Subtrack 6B-2: Frobenius Groups F(p, 2^k) = Z_p rtimes Z_{2^k} ===")
    for p in [5, 13, 17, 29, 37, 41]:
        # Find largest 2^k | (p - 1) with k >= 2
        d = 4
        while (p - 1) % d == 0:
            # Find primitive d-th root r mod p
            roots = [r for r in range(2, p) if pow(r, d, p) == 1 and all(pow(r, j, p) != 1 for j in range(1, d))]
            r = roots[0]
            r_pows = [pow(r, y, p) for y in range(d)]
            half = d // 2
            n = p * d
            # Type II: a = (1, half), b = (cx, s) with s odd (so <b_y> = Z_d!)
            worst_p = 0
            tested = 0
            for s in range(1, d, 2):
                for cx in (0, 1):
                    def mul(g1, g2):
                        return ((g1[0] + r_pows[g1[1]] * g2[0]) % p, (g1[1] + g2[1]) % d)
                    a = (1, half)
                    b = (cx, s)
                    binv = ((-r_pows[(d - s) % d] * cx) % p, (d - s) % d)
                    idx = {(x, y): x * d + y for x in range(p) for y in range(d)}
                    adj = [[] for _ in range(n)]
                    for x in range(p):
                        for y in range(d):
                            u = idx[(x, y)]
                            for g in (a, b, binv):
                                adj[u].append(idx[mul((x, y), g)])
                    # Check connected
                    vis = {0}; st = [0]
                    while st:
                        u = st.pop()
                        for w in adj[u]:
                            if w not in vis: vis.add(w); st.append(w)
                    if len(vis) != n: continue
                    tested += 1
                    found_p = None
                    for target in (4, 8, 16, 32):
                        if target > n: break
                        def dfs(u, vis_m, length):
                            if length == target - 1:
                                return 0 in adj[u]
                            for w in adj[u]:
                                if w != 0 and not (vis_m & (1 << w)):
                                    if dfs(w, vis_m | (1 << w), length + 1):
                                        return True
                            return False
                        if dfs(0, 1, 0):
                            found_p = target; break
                    if found_p is None or found_p > worst_p:
                        worst_p = found_p or 999
            print(f"  F({p:2d}, {d:2d}) (n={n:3d}): tested={tested}, worst min pow2 = C_{worst_p}", flush=True)
            d *= 2

if __name__ == "__main__":
    check_dihedral_all([3, 5, 7, 9, 11, 13, 15])
    check_frobenius_2k()
