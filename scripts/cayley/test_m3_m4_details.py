#!/usr/bin/env python3
"""
Check:
1. Exact verification of ALL 11 collisions of m=3 word W_16 = 'abababbbaBaBBaBB'
   (confirming EVERY single collision forces C_4 or C_8!).
2. Check if m=4 (Gamma = O rtimes C_16, O abelian) has a universal W_32 whose EVERY collision
   forces C_4, C_8, or C_16!
3. Check the EXACT general formula for ALL m >= 3:
   What is the universal word of length 2^{m+1} (or 32) for Gamma = O rtimes C_{2^m} (O abelian)?
"""
import sys
sys.path.append(r'C:\Users\Aryan\.gemini\antigravity\scratch\erdos-gyarfas-unified-architecture\scripts\cayley')
from verify_track1_abelian_O import check_word_symbolic

def detail_collisions(m, word_str):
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
    t = 0; bp = [0]*half; am = [0]*half; bm = [0]*half
    states = []
    for ch in W:
        states.append((t, bp[:], am[:], bm[:]))
        if ch == 0: am = poly_add(am, poly_shift(one, t, -1)); t = (t + half) % d
        elif ch == 1: bp = poly_add(bp, poly_shift(one, t, +1)); bm = poly_add(bm, poly_shift(one, t, -1)); t = (t + 1) % d
        else: bp = poly_sub(bp, poly_shift(one, t - 1, +1)); bm = poly_sub(bm, poly_shift(one, t - 1, -1)); t = (t - 1) % d
    print(f"=== DETAILED COLLISIONS FOR m={m}, W={word_str} (L={L}) ===")
    assert t == 0 and all(x==0 for x in bp) and all(x==0 for x in am) and all(x==0 for x in bm)
    for i in range(L):
        for j in range(i + 1, L):
            if states[i][0] == states[j][0]:
                cyc = min(j - i, L - (j - i))
                dbp = poly_sub(states[j][1], states[i][1])
                dam = poly_sub(states[j][2], states[i][2])
                dbm = poly_sub(states[j][3], states[i][3])
                print(f"  ({i:2d},{j:2d}) dist={cyc:2d} sub={word_str[i:j]:12s} | dbp={dbp} dam={dam} dbm={dbm}")

detail_collisions(3, "abababbbaBaBBaBB")

# Now construct the general family for ANY m >= 3 of length 2^{m+1}?!
# Look at m=3 (half=4, L=16): a b a b a b^3 a B a B^2 a B^2
# Rewrite as: (a b)^2 (a b^{half-1}) (a B) (a B^{half/2}) (a B^{half/2})?
# Wait: for m=4 (half=8, L=32):
#   Let's check: we want sum of (+1) on O_- at positions of u = a b a B (which adds (1-phi)a_- - 2 b_-)
#   to be multiplied by (1 + phi^half) = 0 on O_-!
#   Notice 'abababbbaBaBBaBB' has:
#     t-values of 'a': 0, 5, 2, 7, 4, 1  (mod 8)!
#     Notice pairs (0, 4), (5, 1), (2, 6?) -> wait:
#     Let's check the general word: (a b)^{half-1} ...
#   Actually, let's test W_32 for m=4: (a b)^2 a b^7 a B a B^2 a B^6? No, length is 4 + 8 + 2 + 3 + 7 = 24!
#   What about: W = (a b)^{k} a b^{half-1} ... Wait: in 'abababbbaBaBBaBB':
#     (a b) (a b) (a b^3) (a B) (a B^2) (a B^2)
#     Look at the b-exponents between consecutive a's: [1, 1, 3, -1, -2, -2]!
#     Sum of exponents = 1 + 1 + 3 - 1 - 2 - 2 = 0!
#     Number of a's = 6 (even)!
#     Total length = 6 + (1 + 1 + 3 + 1 + 2 + 2) = 16!
#     Now check for general m >= 3 (half = 2^{m-1}):
#     Take 6 a's with b-exponents [1, 1, half - 1, -1, -half//2, -half//2]?
#     Check length: 6 + 1 + 1 + (half - 1) + 1 + half//2 + half//2 = 2*half + 8 = 2^m + 8 (for half=4: 16; for half=8: 24).
#     For m=4 (half=8, L=32), we need sum |e_i| + #a = 32!
#     Try 8 a's or 6 a's with sum |e_i| = 26 -> e.g. [1, 1, 1, 1, 7, -1, -1, -1, -4, -4]?
#     Let's test directly!
def test_exps(m, exps):
    # exps = list of nonzero ints, len even, sum=0
    s = ""
    for e in exps:
        s += "a" + ("b" * e if e > 0 else "B" * (-e))
    ok, info = check_word_symbolic(m, s)
    return s, ok, info

print("\n=== TEST GENERAL m=4 (C_16, L=32) CANDIDATES ===")
# Try symmetric/shifted exponent patterns with len=32
for k in range(1, 7):
    # [1]*k + [7] + [-1]*k + ... wait: for m=4, half=8.
    # To cancel bp (mod phi^8 - 1) AND am, bm (mod phi^8 + 1):
    # Notice [1, 1, 3, -1, -2, -2] at half=4 had:
    #   first half (3 a's): [1, 1, 3] (sum = 5 = half + 1)
    #   second half (3 a's): [-1, -2, -2] (sum = -5 = -(half + 1))
    # For half=8, try:
    #   first half (5 a's): [1, 1, 1, 1, 5]? sum = 9 = half + 1! Total |e| = 9, +5 a's = 14 (not 16)
    #   first half (5 a's): [1, 1, 1, 1, 7]? sum = 11!
    #   Wait: if first half has sum = 9 = half + 1, and second half has sum = -9, then sum |e| = 18, need #a = 14 (7 + 7)!
    #   Wait: 7 a's with sum = 9: [1, 1, 1, 1, 1, 1, 3]! Second half 7 a's with sum = -9: [-1, -1, -1, -1, -1, -2, -2]!
    pass

for e1, e2 in [
    ([1,1,1,1,1,1,3], [-1,-1,-1,-1,-1,-2,-2]),
    ([1,1,1,1,1,2,2], [-1,-1,-1,-1,-1,-2,-2]),
    ([1,1,1,1,7], [-1,-1,-1,-4,-4]),
    ([1,1,1,1,1,1,5], [-1,-1,-1,-1,-1,-3,-3]),
    ([1,1,1,1,1,1,1,2], [-1,-1,-1,-1,-1,-1,-1,-2]),
]:
    exps = e1 + e2
    s, ok, info = test_exps(4, exps)
    print(f"  L={len(s)} exps={exps} -> ok={ok} {info if not ok else (info[0], len(info[1]))}")
