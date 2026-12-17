#!/usr/bin/env python3
"""
Track 1: Cyclic Sylow-2 Cubic Cayley Graphs Gamma = O rtimes C_{2^m} (m >= 1).
1. Test Type I (m >= 2, O abelian): search for universal reduced word of length 8 or 16
   with all-distinct prefixes (or C4/C8/C16 collision witnesses).
2. Test Type I (m = 1, O non-abelian, e.g. O = F(7,3) order 21, F(13,3) order 39, Heis(3) order 27).
3. Test Type II (m = 1, O non-abelian, S = {a, b, c} 3 involutions).
4. Test Type I (m >= 2, O non-abelian, e.g. O = F(7,3) or Heis(3) with C_4 action).
"""
from collections import deque
import random

def min_pow2_cycle_cayley(n, mul_gens):
    # Vertex-transitive: check cycles through 0 of length 4, 8, 16, 32
    adj = [mul_gens(u) for u in range(n)]
    for target in (4, 8, 16, 32):
        if target > n:
            break
        # Meet-in-the-middle for target=16, 32; DFS for 4, 8
        if target <= 8:
            def dfs(u, vis, d):
                if d == target - 1:
                    return 0 in adj[u]
                for v in adj[u]:
                    if v != 0 and not (vis & (1 << v)):
                        if dfs(v, vis | (1 << v), d + 1):
                            return True
                return False
            if dfs(0, 1, 0):
                return target
        else:
            # Bounded randomized DFS / BFS half-paths for 16, 32
            half = target // 2
            # Collect paths of length half from 0
            paths_by_end = {}
            def dfs_h(u, vis, d):
                if d == half:
                    paths_by_end.setdefault(u, []).append(vis)
                    return
                for v in adj[u]:
                    if v != 0 and not (vis & (1 << v)):
                        dfs_h(v, vis | (1 << v), d + 1)
                        if len(paths_by_end) > 50000:
                            return
            dfs_h(0, 1, 0)
            for end, masks in paths_by_end.items():
                if len(masks) < 2:
                    continue
                for i in range(len(masks)):
                    m1 = masks[i]
                    for j in range(i + 1, len(masks)):
                        if (m1 & masks[j]) == (1 | (1 << end)):
                            return target
    return None

# ----------------------------------------------------------------------
# TEST A: Type I, m >= 2, O abelian (Gamma = O rtimes C_{2^m})
# Check universal length-16 commutator word in {a, b, b^-1} (encoded 0=a, 1=b, 2=b^-1)
# ----------------------------------------------------------------------
print("=== TEST A: Type I, m >= 2, O abelian (Gamma = O rtimes C_{2^m}) ===")
# In Gamma = O rtimes C_{2^m}, O is abelian, pi(a) = t^{2^{m-1}}, pi(b) = t.
# Any word w in {a, b, b^-1} whose total b-exponent + (2^{m-1} * #a) == 0 mod 2^m lies in O!
# Even simpler: ANY word with (#a even) and (net_b == 0) lies in [Gamma, Gamma] <= O!
# So ANY commutator [u, v] where u, v have (#a even, net_b == 0) is IDENTICALLY 1 in ALL Gamma = O rtimes C_{2^m} (O abelian)!
# Let's test candidate length-16 words of the form [u, v] or u*v*u^-1*v^-1!
# Wait: u = a b a b^-1 (len 4, #a=2, net_b=0), v = b a b^-1 a (len 4, #a=2, net_b=0)?
# Notice u * v = a b a b^-1 b a b^-1 a -> cancels!
# What about u = a b a b^-1, v = b^-1 a b a? Wait: u v u^-1 v^-1:
#   u   = a b a b^-1
#   v   = b^-1 a b a
#   u^-1 = b a b^-1 a
#   v^-1 = a b^-1 a b  -> u^-1 ends in a, v^-1 starts with a (cancels!)
# Wait: we want a cyclically reduced length-16 word in {a, b, B} (B = b^-1) that is trivial in ALL metabelian groups
# with a^2 = 1 AND has all 16 prefixes distinct in the free metabelian group <a, b | a^2=1, [[x,y],[z,w]]=1>!

def eval_in_test_groups(word, groups):
    # Returns (is_trivial_in_all, max_prefix_collisions_on_large_group)
    for name, n, gen_fns in groups:
        cur = 0
        vis = {}
        for idx, ch in enumerate(word):
            if cur in vis:
                return (False, f"prefix_collision({vis[cur]},{idx}) in {name}")
            vis[cur] = idx
            cur = gen_fns[ch](cur)
        if cur != 0:
            return (False, f"non_trivial in {name}")
    return (True, "OK")

# Build 4 structurally different Type-I O-abelian test groups with m >= 2:
# G1: (C_3 x C_5) rtimes C_4, t acts (x->x, y->2y), a=(0,1,2), b=(1,0,1) -> ord(b)=12
# G2: (C_7 x C_13) rtimes C_4, t acts (x->x, y->5y), a=(0,1,2), b=(1,0,1) -> ord(b)=28
# G3: C_17 rtimes C_8, t acts x->2x, a=(1,4), b=(0,1) -> ord(b)=8 (Wait: want ord(b) != 2^m! Use C_3 x C_17 rtimes C_8!)
# G4: (C_5 x C_5) rtimes C_4, t swaps/rotates: (x,y)->(-y,x), a=(1,0,2)? Check: t^2=(-x,-y), a^2=(1-1,0,0)=0! b=(0,1,1) -> b^4=0!
#     Make ord(b)=20: (C_5 x C_5 x C_5) or (C_7 x C_17) rtimes C_8!

def make_abelian_semidirect(p1, p2, m, r2, a_tuple, b_tuple):
    # O = Z_{p1} x Z_{p2}, C_{2^m} acts by (x, y) -> (x, r2 * y mod p2)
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
    assert mul(a, a) == (0, 0, 0), "a not involution!"
    gens = [a, b, B]
    fns = [lambda u, g=g: enc(*mul(dec(u), g)) for g in gens]
    return n, fns

test_groups_A = [
    ("C3xC5_rtimes_C4", *make_abelian_semidirect(3, 5, 2, 2, (0, 1, 2), (1, 0, 1))),
    ("C7xC13_rtimes_C4", *make_abelian_semidirect(7, 13, 2, 5, (0, 1, 2), (1, 0, 1))),
    ("C5xC17_rtimes_C8", *make_abelian_semidirect(5, 17, 3, 2, (0, 1, 4), (1, 0, 1))),
    # Also test a non-trivial action on BOTH factors: (C_5 x C_13) rtimes C_4 with a=(1,1,2), b=(1,2,1)
    ("C3xC17_rtimes_C4_gen", *make_abelian_semidirect(3, 17, 2, 4, (0, 1, 2), (1, 1, 1))),
]

# Search for a cyclically reduced length-16 word that is trivial AND simple in ALL 4 test groups!
# Wait: in a group with O abelian, a word of length 16 has 16 letters in {0(a), 1(b), 2(B)}.
# Let's check ALL words of length 16 with #a in {2, 4, 6, 8} that are commutators or balanced!
# Actually, let's check our ALREADY-KNOWN commutator word W_16 for Type I metabelian?
# Wait: in Proposition 4, Type I metabelian only had W_32 = [abab^-1, b^5(abab^-1)b^-5]!
# Let's check if ANY length-16 word works for Type I metabelian with a^2 = 1!
# Notice a word in <a, b | a^2=1> lies in [[G,G],[G,G]] = 1 iff its Fox-derivative polynomial in Z[C_{2^m}] cancels!
# Let's search systematically over length 16 (backtracking with net_b=0, #a even, and evaluating in G1 to prune)!
def search_universal_word(L, groups):
    # Track state in G1 (and G2) simultaneously during DFS, plus parity of #a and net_b!
    # Wait: even faster — meet-in-the-middle of length L/2 in (G1, G2)!
    half = L // 2
    n1, f1 = groups[0][1], groups[0][2]
    n2, f2 = groups[1][1], groups[1][2]
    # Forward paths of length half starting with '0' (a)
    inv_ch = {0: 0, 1: 2, 2: 1}
    # State = (u1, u2)
    buckets = {}
    def dfs_f(d, u1, u2, last, word, vis1):
        if d == half:
            buckets.setdefault((u1, u2), []).append((word, vis1))
            return
        for ch in (0, 1, 2):
            if last != -1 and ch == inv_ch[last]:
                continue
            nu1 = f1[ch](u1)
            if nu1 in vis1:
                continue
            nu2 = f2[ch](u2)
            dfs_f(d + 1, nu1, nu2, ch, word + (ch,), vis1 | {nu1})
    dfs_f(1, f1[0](0), f2[0](0), 0, (0,), {0, f1[0](0)})
    print(f"  MitM L={L}: half-paths={sum(len(v) for v in buckets.values())} across {len(buckets)} endpoints", flush=True)
    # Pair two half-paths ending at the same (u1, u2): w1 + reverse_inv(w2)
    for (u1, u2), lst in buckets.items():
        if len(lst) < 2:
            continue
        for i in range(len(lst)):
            w1, v1 = lst[i]
            for j in range(i + 1, len(lst)):
                w2, v2 = lst[j]
                if len(v1 & v2) != 2:  # must share ONLY 0 and u1
                    continue
                if w1[-1] == w2[-1]:  # would cancel at join!
                    continue
                if w1[0] == w2[0]:    # would cancel at 0! (both start with 0!)
                    continue
                # Wait: both start with 0, so we need w2 to start with 1 or 2!
    # Fix: allow w2 to start with 1!
    buckets1 = {}
    def dfs_f1(d, u1, u2, last, word, vis1):
        if d == half:
            buckets1.setdefault((u1, u2), []).append((word, vis1))
            return
        for ch in (0, 1, 2):
            if last != -1 and ch == inv_ch[last]:
                continue
            nu1 = f1[ch](u1)
            if nu1 in vis1:
                continue
            nu2 = f2[ch](u2)
            dfs_f1(d + 1, nu1, nu2, ch, word + (ch,), vis1 | {nu1})
    dfs_f1(1, f1[1](0), f2[1](0), 1, (1,), {0, f1[1](0)})
    found = []
    for key, lst0 in buckets.items():
        if key not in buckets1:
            continue
        lst1 = buckets1[key]
        for w0, v0 in lst0:
            for w1, v1 in lst1:
                if len(v0 & v1) != 2:
                    continue
                if w0[-1] == w1[-1]:
                    continue
                full_w = w0 + tuple(inv_ch[c] for c in reversed(w1))
                ok, msg = eval_in_test_groups(full_w, groups)
                if ok:
                    return full_w
    return None

w8 = search_universal_word(8, test_groups_A)
print("  Universal W_8 (Type I, O abelian):", w8)
w16 = search_universal_word(16, test_groups_A)
print("  Universal W_16 (Type I, O abelian):", w16)
if w16:
    s = "".join("abB"[c] for c in w16)
    print("  W_16 string:", s)
