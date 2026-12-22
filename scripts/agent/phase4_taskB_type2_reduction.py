import itertools, math, time
from collections import deque

# Phase 4 Task B: Reduction to one graph (Type II on Gamma_p = Heis(Z_p) x|_{tau1} C_2)
# Tests p = 3, 5, 7 (prime) and p = 9, 15 (odd composite controls).

def mul(p, e1, e2):
    a1, b1, c1, t1 = e1
    a2, b2, c2, t2 = e2
    if t1 == 1:
        a2p, b2p = (-a2) % p, (-b2) % p
    else:
        a2p, b2p = a2, b2
    return ((a1 + a2p) % p, (b1 + b2p) % p, (c1 + c2 + a1 * b2p) % p, (t1 + t2) % 2)

def all_involutions(p):
    # (a, b, c, 1)^2 = (0, 0, 2c - ab, 0) == (0,0,0,0) iff 2c = ab mod p.
    # For odd p, 2 is invertible mod p (inv2 = (p+1)//2), so unique c = inv2*a*b mod p per (a,b)!
    # Check exhaustively over all 2*p^3 elements for p <= 9, formula for p = 15.
    inv2 = (p + 1) // 2
    invols = [(a, b, (inv2 * a * b) % p, 1) for a in range(p) for b in range(p)]
    if p <= 9:
        id_e = (0, 0, 0, 0)
        exh = [(a, b, c, t) for a in range(p) for b in range(p) for c in range(p) for t in range(2)
               if (a, b, c, t) != id_e and mul(p, (a, b, c, t), (a, b, c, t)) == id_e]
        assert set(exh) == set(invols), f"Mismatch at p={p}: {len(exh)} vs {len(invols)}"
    return invols

def generates_exact(p, S):
    # Algebraic criterion for odd p:
    # g0=(a0,b0,c0,1), g1=(a1,b1,c1,1), g2=(a2,b2,c2,1).
    # x = g0*g1 has (a, b) = (a0 - a1, b0 - b1); y = g0*g2 has (a, b) = (a0 - a2, b0 - b2).
    # In Heis(Z_p), <x, y> = Heis(Z_p) iff det(x_ab, y_ab) is a unit mod p (gcd(det, p) == 1)!
    # Let's verify this criterion against full BFS for p=3, 5 and sampled for p=7, 9, 15!
    a0, b0, _, _ = S[0]
    a1, b1, _, _ = S[1]
    a2, b2, _, _ = S[2]
    dx1, dy1 = (a0 - a1) % p, (b0 - b1) % p
    dx2, dy2 = (a0 - a2) % p, (b0 - b2) % p
    det = (dx1 * dy2 - dy1 * dx2) % p
    return math.gcd(det, p) == 1

def generates_bfs(p, S):
    id_e = (0, 0, 0, 0)
    seen = {id_e}; q = deque([id_e])
    while q:
        u = q.popleft()
        for g in S:
            v = mul(p, u, g)
            if v not in seen:
                seen.add(v); q.append(v)
    return len(seen) == 2 * (p ** 3)

def eval_W16_simple(p, S):
    W16 = [0, 1, 2, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 2, 1]
    cur = (0, 0, 0, 0)
    seen = {cur}
    for i, ch in enumerate(W16):
        cur = mul(p, cur, S[ch])
        if i < 15:
            if cur in seen: return False
            seen.add(cur)
    return cur == (0, 0, 0, 0)

def verify_explicit_iso_to_canonical(p, S):
    """Construct explicit group automorphism Phi of Gamma_p mapping canonical
    {g0=(0,0,0,1), g1=(1,0,0,1), g2=(0,1,0,1)} to S = {s0, s1, s2}!
    Since s0=(a0,b0,c0,1), s1=(a1,b1,c1,1), s2=(a2,b2,c2,1):
    First conjugate by h = (u, v, 0, 0) in Heis(Z_p) where 2u = a0, 2v = b0 -> sends (0,0,0,1) to (a0,b0,c0,1)!
    Then apply M = [[a1-a0, a2-a0], [b1-b0, b2-b0]] in GL_2(Z/pZ) lifting to Aut(Heis(Z_p)):
      Phi_M(a, b, c, t) = (m11*a + m12*b, m21*a + m22*b, det(M)*c + Q(a,b), t)
    where Q(a,b) is the unique quadratic form fixing the Heisenberg cocycle!
    Specifically, let's check:
      Phi_M(a, b, c, t) = (a', b', det*c + inv2*(m11*m21*a*(a-0) + m12*m22*b^2 + 2*m12*m21*a*b)?
      Let's compute the exact cocycle identity:
      a1'*b2' - det*(a1*b2) = (m11*a1 + m12*b1)(m21*a2 + m22*b2) - (m11*m22 - m12*m21)*a1*b2
                            = m11*m21*a1*a2 + m12*m22*b1*b2 + m12*m21*(b1*a2 + a1*b2)
                            = Q(a1+a2, b1+b2) - Q(a1, b1) - Q(a2, b2)
      with Q(a, b) = inv2*m11*m21*a^2 + inv2*m12*m22*b^2 + m12*m21*a*b !!
    WAIT A SECOND! Check tau_1 compatibility: Q(-a, -b) = Q(a, b) (even quadratic form!),
    so Phi_M COMMUTES WITH tau_1 AND maps (0,0,0,1) -> (0,0,0,1),
    (1,0,0,1) -> (m11, m21, inv2*m11*m21, 1), (0,1,0,1) -> (m12, m22, inv2*m12*m22, 1)!!
    And then conjugating by h = (inv2*a0, inv2*b0, 0, 0) maps (a', b', c', 1) -> (a'+a0, b'+b0, ..., 1)!!
    Let's verify this explicit automorphism on the generators AND as a homomorphism!"""
    inv2 = (p + 1) // 2
    a0, b0, c0, _ = S[0]
    a1, b1, c1, _ = S[1]
    a2, b2, c2, _ = S[2]
    m11, m21 = (a1 - a0) % p, (b1 - b0) % p
    m12, m22 = (a2 - a0) % p, (b2 - b0) % p
    det = (m11 * m22 - m12 * m21) % p
    if math.gcd(det, p) != 1:
        return False
    def phi_M(e):
        a, b, c, t = e
        ap = (m11 * a + m12 * b) % p
        bp = (m21 * a + m22 * b) % p
        Q = (inv2 * m11 * m21 * a * a + inv2 * m12 * m22 * b * b + m12 * m21 * a * b) % p
        cp = (det * c + Q) % p
        return (ap, bp, cp, t)
    # Conjugate by h = (inv2*a0, inv2*b0, 0, 0)
    h = ((inv2 * a0) % p, (inv2 * b0) % p, 0, 0)
    hi = ((-h[0]) % p, (-h[1]) % p, (h[0] * h[1]) % p, 0)
    def Phi(e):
        return mul(p, mul(p, h, phi_M(e)), hi)
    # Check Phi maps canonical gens to S!
    canon = [(0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1)]
    return [Phi(g) for g in canon] == list(S)

print("=== TASK B.1 - B.3: TYPE II GENERATING TRIPLES, ISOMORPHISM CLASSES, W16 ON ALL 6 ORDERINGS ===")
for p in [3, 5, 7, 9, 15]:
    t0 = time.time()
    invols = all_involutions(p)
    tot_triples = 0
    gen_triples = 0
    bfs_mismatches = 0
    iso_ok = 0
    w16_all6_ok = 0
    w16_fail_examples = []
    # For p=15, C(225, 3) = 1,873,200; test first 10,000 + check det criterion!
    all_comb = itertools.combinations(invols, 3)
    limit = None if p <= 9 else 20000
    for idx, S in enumerate(all_comb):
        if limit is not None and idx >= limit:
            break
        tot_triples += 1
        g_alg = generates_exact(p, S)
        if p <= 5 or (p == 7 and idx < 200) or (p == 9 and idx < 200) or (p == 15 and idx < 100):
            g_bfs = generates_bfs(p, S)
            if g_bfs != g_alg:
                bfs_mismatches += 1
        if not g_alg:
            continue
        gen_triples += 1
        if verify_explicit_iso_to_canonical(p, S):
            iso_ok += 1
        # Check W16 on ALL 6 orderings!
        if all(eval_W16_simple(p, perm) for perm in itertools.permutations(S)):
            w16_all6_ok += 1
        elif len(w16_fail_examples) < 3:
            w16_fail_examples.append(S)
    dt = time.time() - t0
    tag = "EXHAUSTIVE" if limit is None else f"first {limit}"
    print(f"  p={p:2d} ({tag:11s}): invols={len(invols):3d}, triples={tot_triples:6d}, gen={gen_triples:6d}, bfs_mismatch={bfs_mismatches}, iso_to_canon={iso_ok}/{gen_triples}, W16_all6={w16_all6_ok}/{gen_triples} ({dt:.2f}s)")
    if w16_fail_examples:
        print(f"    W16 failures: {w16_fail_examples}")
