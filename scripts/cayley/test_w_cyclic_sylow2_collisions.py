#!/usr/bin/env python3
"""
Check ALL possible prefix collisions of W_{2^{m+2}} = (a b)^{2^m} (a b^{-1})^{2^m}
in Gamma = O rtimes C_{2^m} (O finite abelian of odd order, m >= 2).
Specifically:
  Every prefix g_i of W has projection pi(g_i) in C_{2^m}.
  Two prefixes g_i, g_j (0 <= i < j < L) can ONLY collide if pi(g_i) == pi(g_j) in C_{2^m}!
  Let's list EVERY pair (i, j) with pi(g_i) == pi(g_j) for m = 2 (L=16) and m = 3 (L=32),
  and compute the EXACT algebraic relation g_i^{-1} g_j = 1 on O_+ and O_-!
"""

def analyze_W(m):
    d = 1 << m
    half = 1 << (m - 1)
    # Word: (a b)^d (a B)^d, length 4*d
    # Encode: 0=a, 1=b, 2=B
    W = [0, 1] * d + [0, 2] * d
    L = len(W)
    # Track pi(g_i) in Z_d: pi(a)=half, pi(b)=1, pi(B)=d-1
    pi_vals = []
    cur = 0
    for ch in W:
        pi_vals.append(cur)
        if ch == 0: cur = (cur + half) % d
        elif ch == 1: cur = (cur + 1) % d
        else: cur = (cur - 1) % d
    assert cur == 0

    print(f"=== m={m} (C_{d}, word length L={L}) ===")
    # Also track EXACT symbolic expression on O_+ (where a acts trivially and a_+=0, so g = (k * b_+, t))
    # Wait: on O_+, b_+ might still have phi(b_+) != b_+!
    # In fact, on O_+, phi^half = +1, so b acts by phi on O_+, and a=(0, half) acts by +1!
    # Track exact Z[phi]/(phi^half - 1) coefficient of b_+ AND exact Z[phi]/(phi^half + 1) coefficients of (a_-, b_-)!
    def poly_add(p, q):
        return [x + y for x, y in zip(p, q)]
    def poly_sub(p, q):
        return [x - y for x, y in zip(p, q)]
    def poly_shift(p, k, sign):
        # multiply p(phi) by phi^k mod (phi^half - sign)
        res = [0] * half
        for idx, coeff in enumerate(p):
            if coeff == 0: continue
            tot = idx + k
            q_div, rem = divmod(tot, half)
            s = (sign ** (q_div % 2)) if sign == -1 else 1
            res[rem] += coeff * s
        return res

    # Trace g_i = (t_i, bp_poly, am_poly, bm_poly)
    # Multiplication by a = (half, 0, 1, 0):
    #   bp' = bp (since a_+=0)
    #   am' = am + phi^{t_i} * 1 (mod phi^half + 1)
    #   bm' = bm
    #   t'  = (t + half) % d
    # Multiplication by b = (1, 1, 0, 1):
    #   bp' = bp + phi^{t_i} * 1 (mod phi^half - 1)
    #   am' = am
    #   bm' = bm + phi^{t_i} * 1 (mod phi^half + 1)
    #   t'  = (t + 1) % d
    # Multiplication by B = (d-1, -phi^{-1}, 0, -phi^{-1}):
    #   since (x, 1) * (-phi^{-1} x, -1) = (x - phi(phi^{-1} x), 0) = (0, 0)!
    #   So multiplying on right by B adds -phi^{t_i - 1} to bp and bm!
    states = []
    t = 0
    bp = [0] * half
    am = [0] * half
    bm = [0] * half
    one = [1] + [0] * (half - 1)
    for ch in W:
        states.append((t, bp[:], am[:], bm[:]))
        if ch == 0:
            am = poly_add(am, poly_shift(one, t, -1))
            t = (t + half) % d
        elif ch == 1:
            bp = poly_add(bp, poly_shift(one, t, +1))
            bm = poly_add(bm, poly_shift(one, t, -1))
            t = (t + 1) % d
        else:
            bp = poly_sub(bp, poly_shift(one, t - 1, +1))
            bm = poly_sub(bm, poly_shift(one, t - 1, -1))
            t = (t - 1) % d
    assert t == 0 and all(x == 0 for x in bp) and all(x == 0 for x in am) and all(x == 0 for x in bm), \
        f"WORD NOT IDENTICALLY 1! t={t}, bp={bp}, am={am}, bm={bm}"
    print(f"  SYMBOLIC PROOF VERIFIED: W_{L} == 1 IDENTICALLY in ALL Gamma = O rtimes C_{d} (O abelian, odd)!")

    # Now check ALL pairs (i, j) with pi(g_i) == pi(g_j)!
    colls = []
    for i in range(L):
        for j in range(i + 1, L):
            if pi_vals[i] == pi_vals[j]:
                diff_bp = poly_sub(states[j][1], states[i][1])
                diff_am = poly_sub(states[j][2], states[i][2])
                diff_bm = poly_sub(states[j][3], states[i][3])
                cyc_len = min(j - i, L - (j - i))
                colls.append((cyc_len, i, j, diff_bp, diff_am, diff_bm))
    colls.sort()
    by_len = {}
    for cl, i, j, dbp, dam, dbm in colls:
        by_len.setdefault(cl, []).append((i, j, dbp, dam, dbm))
    for cl in sorted(by_len):
        print(f"  Possible collision distance {cl:2d}: {len(by_len[cl]):3d} pairs (example: i={by_len[cl][0][0]}, j={by_len[cl][0][1]}, dbp={by_len[cl][0][2]}, dam={by_len[cl][0][3]}, dbm={by_len[cl][0][4]})")

analyze_W(2)
analyze_W(3)
