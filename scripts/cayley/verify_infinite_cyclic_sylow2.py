#!/usr/bin/env python3
"""
Verify the INFINITE FAMILY THEOREM for ALL Gamma = O rtimes C_{2^m} (O finite abelian, odd order, m >= 3):
  W_{2^{m+1}} = (a b)^{2^{m-2}} (a b^{2^{m-1}-1}) (a B)^{2^{m-2}-1} (a B^{2^{m-2}})^2
Check for m = 3, 4, 5, 6 (L = 16, 32, 64, 128) that:
  1. W_{2^{m+1}} == 1 identically in ALL Gamma = O rtimes C_{2^m} (O abelian, odd).
  2. EVERY prefix collision (i, j) with pi(g_i) == pi(g_j) satisfies EITHER:
     (A) dbp == +- [1, 1, ..., 1]  --> forces b^{2^m} = 1 --> simple C_{2^m}, OR
     (B) dbp == [0, ..., 0] AND (dam, dbm) == +- phi^r * (1 + phi^2 + ... + phi^{2k-2}) * (-1+phi, 2)
         for some 1 <= k <= 2^{m-2} --> by cyclotomic resultant = power of 2, forces u = a b a B = 1 --> simple C_4!
"""

def verify_m(m):
    d = 1 << m
    h = 1 << (m - 1)
    q = 1 << (m - 2)
    exps = [1]*q + [h - 1] + [-1]*(q - 1) + [-q, -q]
    word_str = ''.join('a' + ('b'*e if e > 0 else 'B'*(-e)) for e in exps)
    W = [{'a': 0, 'b': 1, 'B': 2}[c] for c in word_str]
    L = len(W)
    assert L == 2 * d

    def p_add(p, r): return [x + y for x, y in zip(p, r)]
    def p_sub(p, r): return [x - y for x, y in zip(p, r)]
    def p_sh(p, k, sign):
        res = [0] * h
        for idx, coeff in enumerate(p):
            if coeff == 0: continue
            qd, rem = divmod(idx + k, h)
            s = (sign ** (qd % 2)) if sign == -1 else 1
            res[rem] += coeff * s
        return res

    one = [1] + [0] * (h - 1)
    t = 0; bp = [0]*h; am = [0]*h; bm = [0]*h
    states = []
    for ch in W:
        states.append((t, bp[:], am[:], bm[:]))
        if ch == 0:
            am = p_add(am, p_sh(one, t, -1)); t = (t + h) % d
        elif ch == 1:
            bp = p_add(bp, p_sh(one, t, +1)); bm = p_add(bm, p_sh(one, t, -1)); t = (t + 1) % d
        else:
            bp = p_sub(bp, p_sh(one, t - 1, +1)); bm = p_sub(bm, p_sh(one, t - 1, -1)); t = (t - 1) % d

    assert t == 0 and all(x == 0 for x in bp) and all(x == 0 for x in am) and all(x == 0 for x in bm), "Not identically 1!"

    # Precompute all valid Type (B) targets: +- phi^r * (1 + phi^2 + ... + phi^{2k-2}) * (-1+phi, 2)
    u_am = [-1, 1] + [0]*(h - 2)
    u_bm = [2] + [0]*(h - 1)
    valid_B = {}
    for k in range(1, q + 1):
        # sum_{j=0}^{k-1} phi^{2j} * (u_am, u_bm)
        sa = [0]*h; sb = [0]*h
        for j in range(k):
            sa = p_add(sa, p_sh(u_am, 2*j, -1))
            sb = p_add(sb, p_sh(u_bm, 2*j, -1))
        for r in range(d):
            ta = tuple(p_sh(sa, r, -1))
            tb = tuple(p_sh(sb, r, -1))
            valid_B[(ta, tb)] = (k, r)

    cnt_A = 0; cnt_B = 0; bad = []
    for i in range(L):
        for j in range(i + 1, L):
            if states[i][0] == states[j][0]:
                dbp = p_sub(states[j][1], states[i][1])
                dam = tuple(p_sub(states[j][2], states[i][2]))
                dbm = tuple(p_sub(states[j][3], states[i][3]))
                if all(x == 1 for x in dbp) or all(x == -1 for x in dbp):
                    cnt_A += 1
                elif all(x == 0 for x in dbp) and (dam, dbm) in valid_B:
                    cnt_B += 1
                else:
                    bad.append((i, j, dbp, dam, dbm))
    print(f"m={m} (C_{d:2d}, L={L:3d}): IDENTICALLY 1 | Type-A (b^d=1 -> C_d): {cnt_A:3d} | Type-B (u=1 -> C_4): {cnt_B:3d} | BAD: {len(bad)}")
    for b in bad[:5]:
        print("   BAD:", b)

for m in (3, 4, 5, 6):
    verify_m(m)
