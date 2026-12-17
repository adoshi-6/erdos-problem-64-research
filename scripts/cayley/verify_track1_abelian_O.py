#!/usr/bin/env python3
"""
Verify:
1. Complete symbolic proof for ALL Gamma = O rtimes C_4 (O finite abelian, odd order):
   W_16 = (a b)^4 (a b^-1)^4 == 1, and EVERY collision forces either b^4 = 1 (C_4) or a C_4!
2. Symbolic check of the 5 candidate W_16 words for m = 3 (Gamma = O rtimes C_8, O abelian),
   and check whether a general W_{16} works for ALL m >= 3!
"""

def check_word_symbolic(m, word_str):
    d = 1 << m
    half = 1 << (m - 1)
    W = [{'a': 0, 'b': 1, 'B': 2}[c] for c in word_str]
    L = len(W)

    def poly_add(p, q): return [x + y for x, y in zip(p, q)]
    def poly_sub(p, q): return [x - y for x, y in zip(p, q)]
    def poly_shift(p, k, sign):
        res = [0] * half
        for idx, coeff in enumerate(p):
            if coeff == 0: continue
            q_div, rem = divmod(idx + k, half)
            s = (sign ** (q_div % 2)) if sign == -1 else 1
            res[rem] += coeff * s
        return res

    one = [1] + [0] * (half - 1)
    t = 0
    bp = [0] * half
    am = [0] * half
    bm = [0] * half
    states = []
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

    is_id = (t == 0 and all(x == 0 for x in bp) and all(x == 0 for x in am) and all(x == 0 for x in bm))
    if not is_id:
        return False, f"NOT IDENTICALLY 1: t={t}, bp={bp}, am={am}, bm={bm}"

    # Check all pairs (i, j) with same t
    bad_colls = []
    good_colls = []
    for i in range(L):
        for j in range(i + 1, L):
            if states[i][0] == states[j][0]:
                cyc = min(j - i, L - (j - i))
                dbp = poly_sub(states[j][1], states[i][1])
                dam = poly_sub(states[j][2], states[i][2])
                dbm = poly_sub(states[j][3], states[i][3])
                # Check if cyc is power of 2 OR dbp is a nonzero constant multiple of [1,1,...,1] (which forces b^d = 1 -> C_d!)
                is_pow2 = cyc in (4, 8, 16, 32)
                is_const_nonzero = (len(set(dbp)) == 1 and dbp[0] != 0 and (abs(dbp[0]) & (abs(dbp[0]) - 1)) == 0)
                if is_pow2 or is_const_nonzero:
                    good_colls.append((cyc, i, j, dbp))
                else:
                    bad_colls.append((cyc, i, j, dbp, dam, dbm))
    return True, (len(good_colls), bad_colls)

print("=== CHECK 1: m=2 W_16 = ababababaBaBaBaB ===")
ok, info = check_word_symbolic(2, "ababababaBaBaBaB")
print("  m=2:", ok, "good_colls=", info[0], "bad_colls=", len(info[1]))
if info[1]:
    for b in info[1]: print("   BAD:", b)

print("\n=== CHECK 2: m=3 candidate W_16 words ===")
cands_m3 = ['abababbbaBaBBaBB', 'aBBaBabbbababaBB', 'ababbabbaBaBaBBB', 'abbabbabaBBBaBaB', 'abbabbabbaBBBBBB']
for w in cands_m3:
    ok, info = check_word_symbolic(3, w)
    if ok:
        print(f"  m=3 {w}: IDENTICALLY 1! good={info[0]}, bad={len(info[1])}")
        for b in info[1][:5]: print(f"    bad: {b}")
    else:
        print(f"  m=3 {w}: {info}")
