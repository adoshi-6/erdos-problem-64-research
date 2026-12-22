import random
from collections import deque

# Independent Python implementation of Gamma_p = Heis(Z_p) x|_{tau1} C_2
# Convention matching lean/agent/HeisenbergNonMetabelian.lean:
#   Elements: (a, b, c, t) with a, b, c in {0..p-1}, t in {0, 1}.
#   tau1(a, b, c) = (-a mod p, -b mod p, c).
#   (a1, b1, c1, t1) * (a2, b2, c2, t2) =
#     ( (a1 + a2') % p, (b1 + b2') % p, (c1 + c2 + a1 * b2') % p, (t1 + t2) % 2 )
#   where (a2', b2') = ((-a2) % p, (-b2) % p) if t1 == 1 else (a2, b2).

def mul(p, e1, e2):
    a1, b1, c1, t1 = e1
    a2, b2, c2, t2 = e2
    if t1 == 1:
        a2p, b2p = (-a2) % p, (-b2) % p
    else:
        a2p, b2p = a2, b2
    return ((a1 + a2p) % p, (b1 + b2p) % p, (c1 + c2 + a1 * b2p) % p, (t1 + t2) % 2)

def inv_elem(p, e):
    a, b, c, t = e
    if t == 1:
        return (a, b, (-c + a * b) % p, 1)
    else:
        return ((-a) % p, (-b) % p, (-c + a * b) % p, 0)

def heis_mul(p, x, y):
    a1, b1, c1 = x; a2, b2, c2 = y
    return ((a1 + a2) % p, (b1 + b2) % p, (c1 + c2 + a1 * b2) % p)

def tau1(p, x):
    a, b, c = x
    return ((-a) % p, (-b) % p, c)

print("=== TASK A.1: GROUP AXIOMS FOR p = 3, 5, 7 ===")
for p in [3, 5, 7]:
    elems = [(a, b, c, t) for a in range(p) for b in range(p) for c in range(p) for t in range(2)]
    id_e = (0, 0, 0, 0)
    # Identity and inverse exhaustively
    id_ok = all(mul(p, id_e, e) == e and mul(p, e, id_e) == e for e in elems)
    inv_ok = all(mul(p, e, inv_elem(p, e)) == id_e and mul(p, inv_elem(p, e), e) == id_e for e in elems)
    if p == 3:
        # Full exhaustive associativity over all 54^3 = 157,464 triples
        assoc_ok = True
        for x in elems:
            for y in elems:
                xy = mul(p, x, y)
                for z in elems:
                    if mul(p, xy, z) != mul(p, x, mul(p, y, z)):
                        assoc_ok = False; break
                if not assoc_ok: break
            if not assoc_ok: break
        mode = f"exhaustive ({len(elems)**3} triples)"
    else:
        rng = random.Random(42 + p)
        trials = 200000
        assoc_ok = True
        for _ in range(trials):
            x = rng.choice(elems); y = rng.choice(elems); z = rng.choice(elems)
            if mul(p, mul(p, x, y), z) != mul(p, x, mul(p, y, z)):
                assoc_ok = False; break
        mode = f"random {trials} triples (symbolic all-p proof in Lean)"
    print(f"  p={p} (|G|={len(elems):3d}): id_ok={id_ok}, inv_ok={inv_ok}, assoc_ok={assoc_ok} [{mode}]")

print("\n=== TASK A.2: AUTOMORPHISM tau_1, INVOLUTIONS, GENERATION, 3-REGULARITY, CONNECTEDNESS (p=3,5,7,11) ===")
for p in [3, 5, 7, 11]:
    heis = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    if p <= 7:
        aut_ok = all(tau1(p, heis_mul(p, x, y)) == heis_mul(p, tau1(p, x), tau1(p, y)) for x in heis for y in heis)
        aut_mode = f"exhaustive ({len(heis)**2} pairs)"
    else:
        rng = random.Random(99)
        aut_ok = all(tau1(p, heis_mul(p, x, y)) == heis_mul(p, tau1(p, x), tau1(p, y))
                     for _ in range(50000) for x, y in [(rng.choice(heis), rng.choice(heis))])
        aut_mode = "50000 pairs"
    aut_invol = all(tau1(p, tau1(p, x)) == x for x in heis)
    id_e = (0, 0, 0, 0)
    gens = [(0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1)]
    invols_ok = all(g != id_e and mul(p, g, g) == id_e for g in gens)
    # BFS from id_e
    seen = {id_e}; q = deque([id_e])
    reg3_ok = True
    while q:
        u = q.popleft()
        nbrs = {mul(p, u, g) for g in gens}
        if len(nbrs) != 3 or u in nbrs:
            reg3_ok = False
        for v in nbrs:
            if v not in seen:
                seen.add(v); q.append(v)
    order = 2 * (p ** 3)
    conn_ok = (len(seen) == order)
    print(f"  p={p:2d} (|G|={order:4d}): tau1_aut={aut_ok} [{aut_mode}], tau1_invol={aut_invol}, gens_invol={invols_ok}, connected={conn_ok} ({len(seen)}/{order}), 3-regular={reg3_ok}")

print("\n=== TASK A.3: EVALUATE W16 FOR p = 3, 5, 7, 11, 13 ===")
W16 = [0, 1, 2, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 2, 1]
for p in [3, 5, 7, 11, 13]:
    gens = [(0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1)]
    cur = (0, 0, 0, 0)
    prefs = [cur]
    for ch in W16:
        cur = mul(p, cur, gens[ch])
        prefs.append(cur)
    closed = (prefs[-1] == (0, 0, 0, 0))
    distinct16 = (len(set(prefs[:16])) == 16)
    print(f"  p={p:2d}: len={len(W16)}, product==id={closed}, 16_prefixes_distinct={distinct16}")
