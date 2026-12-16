import random

# 1. Verify W32_TypeI in FREE metabelian group (a^2 = 1) using Magnus rep mod P = 1000000007
P = 1000000007
def mult(x, y): return ((x[0] * y[0]) % P, (x[0] * y[1] + x[1]) % P)

W32_I = "ababbbbabaBBBBBaBaBBBBBBaBaBBBBB"  # Wait: B^6 is b^6! Let's write carefully:
# u = a b a B
# v = b^5 a b a B^6
# u^-1 = b a B a
# v^-1 = b^6 a B a B^5
# u * v * u^-1 * v^-1 = a b a b^4 a b a B^5 a B a b^6 a B a B^5
W32_I = "aba" + "bbbb" + "aba" + "BBBBB" + "aBa" + "bbbbbb" + "aBa" + "BBBBB"
assert len(W32_I) == 32, f"len={len(W32_I)}"

t, u, v = 1234567, 891011, 1213141
ti = pow(t, P - 2, P)
gI = {'a': (P - 1, u), 'b': (t, v), 'B': (ti, (-ti * v) % P)}
cur = (1, 0)
prefs = [cur]
for ch in W32_I:
    cur = mult(cur, gI[ch])
    prefs.append(cur)
print(f"W32_TypeI (len={len(W32_I)}): eval == 1? {cur == (1, 0)}, distinct prefixes = {len(set(prefs[:-1]))}/32")

# 2. Verify W32_TypeII = (abab)(cbcb abab bcbc)(baba)(cbcb baba bcbc) in a TRUE metabelian group
#    where [a,b] and c(abab)c are nontrivial and x=bc does NOT have order 2!
#    Build a concrete finite metabelian group: G = Z_p^3 \rtimes (Z_2^3) with nontrivial action?
#    Wait: in Z_p^3 \rtimes Z_2^3, (bc)^2 = 1 in Z_2^3 so (bc)^2 in Z_p^3 has order p (NOT 2!),
#    and we can make a, b, c involutions with non-commuting products!
#    Even better: represent G = V \rtimes H where H = Z_2^3 acts diagonally on V = F_P^7 (one coord per nontrivial char of Z_2^3),
#    with a = (sa, va), b = (sb, vb), c = (sc, vc) where sa_i = -1 => va_i free, sa_i = +1 => va_i = 0.
#    WAIT: in THAT rep, each coord i has a^2=b^2=c^2=1 AND G' <= V is abelian!
W32_II = "abab" + "cbcbababbcbc" + "baba" + "cbcb" + "baba" + "bcbc"
assert len(W32_II) == 32
chars = [
    ((-1, 11111), (-1, 22222), (-1, 33333)),
    ((-1, 44444), (-1, 55555), (1, 0)),
    ((-1, 66666), (1, 0), (-1, 77777)),
    ((1, 0), (-1, 88888), (-1, 99999)),
    ((-1, 12345), (1, 0), (1, 0)),
    ((1, 0), (-1, 23456), (1, 0)),
    ((1, 0), (1, 0), (-1, 34567)),
]
cur7 = [(1, 0)] * 7
prefs7 = [tuple(cur7)]
for ch in W32_II:
    idx_ch = {'a': 0, 'b': 1, 'c': 2}[ch]
    cur7 = [(cur7[i][0] * chars[i][idx_ch][0], cur7[i][0] * chars[i][idx_ch][1] + cur7[i][1]) for i in range(7)]
    prefs7.append(tuple(cur7))
print(f"W32_TypeII (len={len(W32_II)}): eval == 1? {cur7 == [(1, 0)]*7}, distinct prefixes = {len(set(prefs7[:-1]))}/32")

# 3. Track 1C: Benchmark NON-SOLVABLE even-order cubic Cayley graphs: PSL(2, p) for p in {5, 7, 11, 13, 17}!
def psl_mul(A, B, p):
    a = (A[0]*B[0] + A[1]*B[2]) % p
    b = (A[0]*B[1] + A[1]*B[3]) % p
    c = (A[2]*B[0] + A[3]*B[2]) % p
    d = (A[2]*B[1] + A[3]*B[3]) % p
    # Canonicalize sign
    half = p // 2
    if a > half or (a == 0 and b > half):
        a, b, c, d = (-a)%p, (-b)%p, (-c)%p, (-d)%p
    return (a, b, c, d)

def psl_inv(A, p):
    a, b, c, d = A[3], (-A[1])%p, (-A[2])%p, A[0]
    half = p // 2
    if a > half or (a == 0 and b > half):
        a, b, c, d = (-a)%p, (-b)%p, (-c)%p, (-d)%p
    return (a, b, c, d)

def check_psl_cubic_cayley(p, trials=20):
    # Standard involution S = [[0, -1], [1, 0]] (order 2 in PSL(2, p)!)
    ident = (1, 0, 0, 1)
    a = (0, p - 1, 1, 0)
    half = p // 2
    if a[0] > half or (a[0] == 0 and a[1] > half):
        a = ((-a[0])%p, (-a[1])%p, (-a[2])%p, (-a[3])%p)

    # Generate random b in PSL(2, p) with b^2 != 1 and check shortest power-of-2 cycle in Cay(PSL(2,p), {a, b, b^-1})
    hit_dist = {}
    for _ in range(trials):
        while True:
            x, y, z = random.randrange(p), random.randrange(p), random.randrange(p)
            if x != 0:
                w = ((1 + y * z) * pow(x, p - 2, p)) % p
                b = (x, y, z, w)
                if b[0] > half or (b[0] == 0 and b[1] > half):
                    b = ((-b[0])%p, (-b[1])%p, (-b[2])%p, (-b[3])%p)
                if b != ident and psl_mul(b, b, p) != ident and b != a:
                    break
        B = psl_inv(b, p)
        gens = [a, b, B]
        inv_idx = [0, 2, 1]
        # Meet-in-the-middle check for C4, C8, C16, C32!
        hit = None
        for L in (4, 8, 16):
            half_L = L // 2
            # BFS/DFS of depth half_L from ident
            left = {}
            st = [(ident, -1, {ident})]
            while st:
                cur, last, vis = st.pop()
                if len(vis) - 1 == half_L:
                    left.setdefault(cur, []).append(vis)
                    continue
                for gi in range(3):
                    if last != -1 and gi == inv_idx[last]: continue
                    nxt = psl_mul(cur, gens[gi], p)
                    if nxt not in vis:
                        st.append((nxt, gi, vis | {nxt}))
            found_L = False
            for cur, vlist in left.items():
                if len(vlist) >= 2:
                    for i in range(len(vlist)):
                        for j in range(i + 1, len(vlist)):
                            if len(vlist[i] & vlist[j]) == 2:  # only ident and cur!
                                found_L = True
                                break
                        if found_L: break
                if found_L: break
            if found_L:
                hit = L
                break
        hit_dist[hit] = hit_dist.get(hit, 0) + 1
    print(f"PSL(2, {p:2d}) (|G|={p*(p*p-1)//2:5d}): {trials} random Type I cubic Cayley graphs -> shortest C_{{2^k}} dist = {hit_dist}")

print("\n=== TRACK 1C: NON-SOLVABLE PSL(2, p) CUBIC CAYLEY BENCHMARK ===")
for p in [5, 7, 11, 13, 17, 19, 23]:
    check_psl_cubic_cayley(p, trials=15)
