import networkx as nx

def shortest_p2_cayley(gens_fn, ident, max_L=32):
    """Exact meet-in-the-middle check for C4, C8, C16, C32 through ident."""
    # gens_fn: list of 3 callables, inv_idx: list of 3 inverse indices
    gens, inv_idx = gens_fn
    for L in (4, 8, 16, 32):
        if L > max_L:
            break
        half = L // 2
        if half <= 8:
            # Exact MITM
            left = {}
            st = [(ident, -1, {ident})]
            while st:
                cur, last, vis = st.pop()
                if len(vis) - 1 == half:
                    left.setdefault(cur, []).append(vis)
                    continue
                for gi in range(3):
                    if last != -1 and gi == inv_idx[last]: continue
                    nxt = gens[gi](cur)
                    if nxt not in vis:
                        st.append((nxt, gi, vis | {nxt}))
            for cur, vlist in left.items():
                if len(vlist) >= 2:
                    for i in range(len(vlist)):
                        for j in range(i + 1, len(vlist)):
                            if len(vlist[i] & vlist[j]) == 2:
                                return L
        else:
            # L = 32: capped MITM (half = 16, cap 50000 paths)
            left = {}
            st = [(ident, -1, {ident})]
            cnt = 0
            while st and cnt < 60000:
                cur, last, vis = st.pop()
                if len(vis) - 1 == half:
                    cnt += 1
                    if cur in left:
                        for ov in left[cur]:
                            if len(ov & vis) == 2:
                                return L
                    left.setdefault(cur, []).append(vis)
                    continue
                for gi in range(3):
                    if last != -1 and gi == inv_idx[last]: continue
                    nxt = gens[gi](cur)
                    if nxt not in vis:
                        st.append((nxt, gi, vis | {nxt}))
    return None

# 1. Test ALL Type I generators on AGL(1, p) = Z_p \rtimes Z_p* for p in {5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
print("=== METABELIAN TYPE I: AGL(1, p) FOR p = 5..37 ===")
total_tested = 0
dist_all = {}
misses = []
for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
    # a = (-1, 1), b = (c, 0) for every c in 2..p-2 (by conjugation, any (c, d) with c!=1 is conjugate to (c, 0)!)
    for c in range(2, p - 1):
        ci = pow(c, p - 2, p)
        fa = lambda v, p=p: ((v[0]*(p-1))%p, (v[0]+v[1])%p)
        fb = lambda v, c=c, p=p: ((v[0]*c)%p, v[1])
        fB = lambda v, ci=ci, p=p: ((v[0]*ci)%p, v[1])
        hit = shortest_p2_cayley(([fa, fb, fB], [0, 2, 1]), (1, 0), max_L=32)
        total_tested += 1
        dist_all[hit] = dist_all.get(hit, 0) + 1
        if hit is None:
            misses.append((p, c))
print(f"Tested {total_tested} AGL(1, p) Type I cubic Cayley graphs: shortest C_{{2^k}} dist = {dist_all}, misses = {misses}")

# 2. Test metabelian Type II (3 involutions) on Z_p^2 \rtimes (Z_2 x Z_2) / Z_p \rtimes D_{2k}
#    Specifically, dihedral-acted metabelian group: Z_p \rtimes D_{2m} where D_{2m} acts on Z_p by a=(r, 0), b=(-1, 1), c=(-1, d)
#    Wait: in Z_p \rtimes (Z_p^*): ALL involutions have linear part -1, so any 3 involutions generate a Dihedral group (already proved by Prop 4(2)!).
#    For a NON-Abelian-by-C2 Type II metabelian group, use Z_p^2 \rtimes S_3? No, S_3 is metabelian, Z_p^2 \rtimes S_3 is 3-step solvable!
#    For 2-step solvable (metabelian!) Type II with [G : G'] > 2: G/G' = Z_2^3!
#    Take V = Z_p^3 with Z_2^3 acting by diagonal +-1 matrices!
#    a = ((-1, -1, 1), (1, 0, 0)), b = ((-1, 1, -1), (0, 1, 0)), c = ((1, -1, -1), (0, 0, 1)) -> wait:
#    Check a^2 = ((1,1,1), (0,0,0)) = 1! b^2 = 1! c^2 = 1!
#    And (ab) = ((1, -1, -1), (1, -1, 0)) -> (ab)^2 = ((1, 1, 1), (2, 0, 0)) != 1 (order 2p)!
#    AND [G : G'] = 8 (NOT 2!!)!
print("\n=== METABELIAN TYPE II (G/G' = Z_2^3, [G:G']=8): Z_p^3 \\rtimes Z_2^3 ===")
dist_t2 = {}
for p in [3, 5, 7, 11, 13]:
    def mk_inv(signs, vec, p=p):
        def f(state):
            s, v = state
            ns = (s[0]*signs[0], s[1]*signs[1], s[2]*signs[2])
            nv = ((v[0] + s[0]*vec[0]) % p, (v[1] + s[1]*vec[1]) % p, (v[2] + s[2]*vec[2]) % p)
            return (ns, nv)
        return f
    # Ensure a^2 = 1: requires vec[i] = 0 whenever signs[i] == 1!
    for v1 in [(1, 1, 0), (1, 2, 0)]:
        fa = mk_inv((-1, -1, 1), v1, p)
        fb = mk_inv((-1, 1, -1), (1, 0, 1), p)
        fc = mk_inv((1, -1, -1), (0, 1, 2 % p if p > 2 else 1), p)
        ident = ((1, 1, 1), (0, 0, 0))
        hit = shortest_p2_cayley(([fa, fb, fc], [0, 1, 2]), ident, max_L=32)
        dist_t2[hit] = dist_t2.get(hit, 0) + 1
print(f"Tested Z_p^3 \\rtimes Z_2^3 Type II metabelian graphs: shortest C_{{2^k}} dist = {dist_t2}")
