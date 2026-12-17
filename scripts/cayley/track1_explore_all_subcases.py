#!/usr/bin/env python3
"""
Track 1: Comprehensive subcase exploration for Cyclic Sylow-2 Cubic Cayley Graphs Gamma = O rtimes C_{2^m}.
Checks:
  1. m = 2, O abelian (Gamma = O rtimes C_4): search universal W_8, W_16!
  2. m = 3, O abelian (Gamma = O rtimes C_8): search universal W_16!
  3. All m >= 2, O abelian: check W_16 = [a b a b^-1, b^k ...] and W_32 candidates!
  4. m = 1, O non-abelian (Type II: 3 involutions; Type I: a^2=1, b in O or b not in O):
     test on O = F(7,3) (order 21) and O = Heis(3) (order 27)!
"""

def make_abelian_semidirect(p1, p2, m, r2, a_tuple, b_tuple):
    d = 1 << m
    r_pows = [pow(r2, k, p2) for k in range(d)]
    n = p1 * p2 * d
    def enc(x, y, t): return (x * p2 + y) * d + t
    def dec(u):
        t = u % d; u //= d
        y = u % p2; x = u // p2
        return x, y, t
    def mul(g1, g2):
        x1, y1, t1 = g1; x2, y2, t2 = g2
        return ((x1 + x2) % p1, (y1 + r_pows[t1] * y2) % p2, (t1 + t2) % d)
    def inv(g):
        x, y, t = g
        ti = (d - t) % d
        return ((-x) % p1, (-r_pows[ti] * y) % p2, ti)
    a = a_tuple; b = b_tuple; B = inv(b)
    assert mul(a, a) == (0, 0, 0)
    gens = [a, b, B]
    fns = [lambda u, g=g: enc(*mul(dec(u), g)) for g in gens]
    return n, fns

def eval_in_groups(word, groups):
    for name, n, fns in groups:
        cur = 0
        vis = {}
        for idx, ch in enumerate(word):
            if cur in vis:
                return False, f"coll({vis[cur]},{idx}) in {name}"
            vis[cur] = idx
            cur = fns[ch](cur)
        if cur != 0:
            return False, f"nontriv in {name}"
    return True, "OK"

def search_word_mitm(L, groups, limit=5):
    half = L // 2
    n1, f1 = groups[0][1], groups[0][2]
    n2, f2 = groups[1][1], groups[1][2]
    inv_ch = {0: 0, 1: 2, 2: 1}
    b0, b1 = {}, {}
    def dfs(d, u1, u2, last, word, vis1, target_dict):
        if d == half:
            target_dict.setdefault((u1, u2), []).append((word, vis1))
            return
        for ch in (0, 1, 2):
            if last != -1 and ch == inv_ch[last]:
                continue
            nu1 = f1[ch](u1)
            if nu1 in vis1:
                continue
            nu2 = f2[ch](u2)
            dfs(d + 1, nu1, nu2, ch, word + (ch,), vis1 | {nu1}, target_dict)
    dfs(1, f1[0](0), f2[0](0), 0, (0,), {0, f1[0](0)}, b0)
    dfs(1, f1[1](0), f2[1](0), 1, (1,), {0, f1[1](0)}, b1)
    hits = []
    for key, l0 in b0.items():
        if key not in b1: continue
        l1 = b1[key]
        for w0, v0 in l0:
            for w1, v1 in l1:
                if len(v0 & v1) != 2: continue
                if w0[-1] == w1[-1]: continue
                fw = w0 + tuple(inv_ch[c] for c in reversed(w1))
                ok, _ = eval_in_groups(fw, groups)
                if ok:
                    hits.append(fw)
                    if len(hits) >= limit:
                        return hits
    return hits

print("=== 1. m = 2, O ABELIAN (Gamma = O rtimes C_4) ===")
g_m2 = [
    ("C3xC5_C4", *make_abelian_semidirect(3, 5, 2, 2, (0, 1, 2), (1, 0, 1))),
    ("C7xC13_C4", *make_abelian_semidirect(7, 13, 2, 5, (0, 1, 2), (1, 0, 1))),
    ("C5xC17_C4", *make_abelian_semidirect(5, 17, 2, 4, (0, 1, 2), (1, 1, 1))),
    ("C11xC29_C4", *make_abelian_semidirect(11, 29, 2, 12, (0, 1, 2), (1, 2, 1))),
]
for L in (8, 16):
    hits = search_word_mitm(L, g_m2, limit=5)
    print(f"  m=2 L={L}: {len(hits)} hits -> {[''.join('abB'[c] for c in w) for w in hits]}")

print("\n=== 2. m = 3, O ABELIAN (Gamma = O rtimes C_8) ===")
g_m3 = [
    ("C3xC17_C8", *make_abelian_semidirect(3, 17, 3, 2, (0, 1, 4), (1, 0, 1))),
    ("C5xC17_C8", *make_abelian_semidirect(5, 17, 3, 9, (0, 1, 4), (1, 1, 1))),
    ("C7xC41_C8", *make_abelian_semidirect(7, 41, 3, 3, (0, 1, 4), (1, 2, 1))),
]
for L in (8, 16):
    hits = search_word_mitm(L, g_m3, limit=5)
    print(f"  m=3 L={L}: {len(hits)} hits -> {[''.join('abB'[c] for c in w) for w in hits]}")

print("\n=== 3. GENERAL m >= 2, O ABELIAN: CHECK W_16 WITH ALL PREFIXES IN METABELIAN FREE GROUP? ===")
# Test if ANY word of length 16 works for BOTH m=2 AND m=3 when a is NOT fixed to (0,1,2) (Wait: we already tested g_m2 + g_m3 -> 0 hits at L=16!)
# What about L=16 in m=2 when C_4 acts by inversion on O (t: x -> -x, so t^2 = id, i.e., a=(0,0,2) is CENTRAL!!)?
# WAIT A SECOND! If t^2 = id on O, then a = (x, y, 2) has a^2 = (2x, 2y, 0) = (0,0,0) => x=y=0 => a = (0,0,2) is CENTRAL => [a, b] = 1 => C_4!!
print("  Note: if t^{2^{m-1}} acts trivially on O, then a=(0,0,2^{m-1}) is central -> [a,b]=1 -> C_4 immediately!")

print("\n=== 4. m = 1, O NON-ABELIAN: F(7, 3) rtimes C_2 (order 42) ===")
# O = Z_7 rtimes Z_3 (multiplication: (x1, y1)*(x2, y2) = (x1 + 2^{y1} x2 mod 7, y1 + y2 mod 3))
# Automorphism phi of order 2 on O: phi(x, y) = (-x mod 7, y) -> check:
#   phi((x1,y1)(x2,y2)) = (-(x1 + 2^{y1} x2), y1+y2) = (-x1 + 2^{y1}(-x2), y1+y2) = phi(x1,y1)phi(x2,y2)! YES!
# Wait: phi(x, y) = (-x, y) is an order-2 automorphism of O = F(7,3) (non-abelian)!
# So Gamma = O rtimes_phi C_2 has order 42, Sylow 2-subgroup C_2!
pows2_7 = [1, 2, 4]
def mul_42(g1, g2):
    x1, y1, t1 = g1; x2, y2, t2 = g2
    # apply phi^{t1} to (x2, y2): (-1)^{t1} * x2, y2
    if t1 == 1: x2 = (-x2) % 7
    return ((x1 + pows2_7[y1] * x2) % 7, (y1 + y2) % 3, (t1 + t2) % 2)

elems_42 = [(x, y, t) for x in range(7) for y in range(3) for t in range(2)]
inv_42 = {}
for g in elems_42:
    for h in elems_42:
        if mul_42(g, h) == (0, 0, 0):
            inv_42[g] = h; break
invols_42 = [g for g in elems_42 if g != (0, 0, 0) and mul_42(g, g) == (0, 0, 0)]
print(f"  Gamma = F(7,3) rtimes C_2 (order 42): {len(invols_42)} involutions")
# Check ALL Type-II (3 involutions) and Type-I (1 involution + {b, b^-1}) generating sets!
def check_min_pow2(elems, mul_fn, S):
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    adj = [[idx[mul_fn(g, s)] for s in S] for g in elems]
    # Check connected
    vis = {0}; q = [0]
    while q:
        u = q.pop()
        for v in adj[u]:
            if v not in vis: vis.add(v); q.append(v)
    if len(vis) != n:
        return None
    for target in (4, 8, 16):
        def dfs(u, vis_m, d):
            if d == target - 1: return 0 in adj[u]
            for v in adj[u]:
                if v != 0 and not (vis_m & (1 << v)):
                    if dfs(v, vis_m | (1 << v), d + 1): return True
            return False
        if dfs(0, 1, 0): return target
    return 999

# Type II on order 42
from itertools import combinations
max_t2 = 0; cnt_t2 = 0
for S in combinations(invols_42, 3):
    r = check_min_pow2(elems_42, mul_42, S)
    if r is not None:
        cnt_t2 += 1
        if r > max_t2: max_t2 = r
print(f"  Order 42 Type II: {cnt_t2} connected Cayley graphs, worst min pow2 = C_{max_t2}")

# Type I on order 42 (fix a = invols_42[0])
a0 = invols_42[0]
max_t1_in = 0; cnt_t1_in = 0
max_t1_out = 0; cnt_t1_out = 0
for b in elems_42:
    if b == (0,0,0) or b == a0 or mul_42(b, b) == (0,0,0): continue
    S = [a0, b, inv_42[b]]
    r = check_min_pow2(elems_42, mul_42, S)
    if r is not None:
        if b[2] == 0:
            cnt_t1_in += 1; max_t1_in = max(max_t1_in, r)
        else:
            cnt_t1_out += 1; max_t1_out = max(max_t1_out, r)
print(f"  Order 42 Type I (b in O): {cnt_t1_in} connected, worst min pow2 = C_{max_t1_in}")
print(f"  Order 42 Type I (b not in O): {cnt_t1_out} connected, worst min pow2 = C_{max_t1_out}")
