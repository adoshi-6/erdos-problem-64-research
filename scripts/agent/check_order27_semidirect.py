from collections import deque

# Check non-abelian odd-order O of order 27:
# Group 1: Heisenberg group Heis_3 = {(a, b, c) in Z_3^3} with
#   (a1, b1, c1) * (a2, b2, c2) = (a1+a2, b1+b2, c1+c2 + a1*b2) mod 3.
# Automorphisms of order 2 of Heis_3:
#   tau1(a, b, c) = (-a, -b, c)   [fixes Z(Heis_3), inverts Heis_3/Z]
#   tau2(a, b, c) = (-a, b, -c)   [inverts a and c, fixes b]
#   tau3(a, b, c) = (b, a, -c + a*b) [swaps a, b]
# Group 2: Z_9 x| Z_3 = {(x, y) in Z_9 x Z_3} with
#   (x1, y1) * (x2, y2) = ((x1 + (1 + 3*y1)*x2) % 9, (y1 + y2) % 3)
#   Wait: 4^1 = 4, 4^2 = 7, 4^3 = 1 mod 9! So (1+3*y) = 4^y mod 9!
# Automorphism of order 2: tau(x, y) = (-x % 9, y).

def make_heis3_c2(tau_id):
    elems = [(a, b, c, t) for a in range(3) for b in range(3) for c in range(3) for t in range(2)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    def apply_tau(a, b, c):
        if tau_id == 0: return (a, b, c)
        if tau_id == 1: return ((-a)%3, (-b)%3, c)
        if tau_id == 2: return ((-a)%3, b, (-c)%3)
        if tau_id == 3: return (b, a, (-c + a*b)%3)
    def mul_t(e1, e2):
        a1, b1, c1, t1 = e1
        a2, b2, c2, t2 = e2
        if t1 == 1:
            a2, b2, c2 = apply_tau(a2, b2, c2)
        return ((a1+a2)%3, (b1+b2)%3, (c1+c2+a1*b2)%3, (t1+t2)%2)
    mul = [[idx[mul_t(elems[i], elems[j])] for j in range(n)] for i in range(n)]
    inv = [next(j for j in range(n) if mul[i][j] == 0) for i in range(n)]
    return n, mul, inv

def make_z9z3_c2(twisted):
    elems = [(x, y, t) for x in range(9) for y in range(3) for t in range(2)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    def mul_t(e1, e2):
        x1, y1, t1 = e1
        x2, y2, t2 = e2
        if twisted and t1 == 1:
            x2 = (-x2) % 9
        return ((x1 + pow(4, y1, 9) * x2) % 9, (y1 + y2) % 3, (t1 + t2) % 2)
    mul = [[idx[mul_t(elems[i], elems[j])] for j in range(n)] for i in range(n)]
    inv = [next(j for j in range(n) if mul[i][j] == 0) for i in range(n)]
    return n, mul, inv

def generates(n, mul, S):
    seen = {0}; q = deque([0])
    while q:
        u = q.popleft()
        for s in S:
            v = mul[u][s]
            if v not in seen:
                seen.add(v); q.append(v)
    return len(seen) == n

def has_cycle_0(n, mul, S, L):
    vis = [False]*n; vis[0] = True
    def dfs(u, d):
        if d == L:
            return any(mul[u][s] == 0 for s in S)
        for s in S:
            v = mul[u][s]
            if not vis[v]:
                vis[v] = True
                if dfs(v, d+1): return True
                vis[v] = False
        return False
    return dfs(0, 1)

for name, (n, mul, inv) in [
    ("Heis_3 x C_2", make_heis3_c2(0)),
    ("Heis_3 x|_{tau1} C_2", make_heis3_c2(1)),
    ("Heis_3 x|_{tau2} C_2", make_heis3_c2(2)),
    ("Heis_3 x|_{tau3} C_2", make_heis3_c2(3)),
    ("(Z_9 x| Z_3) x C_2", make_z9z3_c2(False)),
    ("(Z_9 x| Z_3) x|_tau C_2", make_z9z3_c2(True)),
]:
    invols = [i for i in range(1, n) if inv[i] == i]
    pairs = [(i, inv[i]) for i in range(1, n) if i < inv[i]]
    t1 = [0, 0, 0, 0, 0] # tot, c4, c8, c16, none
    for a in invols:
        for b, bi in pairs:
            S = [a, b, bi]
            if not generates(n, mul, S): continue
            t1[0] += 1
            if has_cycle_0(n, mul, S, 4): t1[1] += 1
            elif has_cycle_0(n, mul, S, 8): t1[2] += 1
            elif has_cycle_0(n, mul, S, 16): t1[3] += 1
            else: t1[4] += 1
    t2 = [0, 0, 0, 0, 0]
    for i in range(len(invols)):
        for j in range(i+1, len(invols)):
            for k in range(j+1, len(invols)):
                S = [invols[i], invols[j], invols[k]]
                if not generates(n, mul, S): continue
                t2[0] += 1
                if has_cycle_0(n, mul, S, 4): t2[1] += 1
                elif has_cycle_0(n, mul, S, 8): t2[2] += 1
                elif has_cycle_0(n, mul, S, 16): t2[3] += 1
                else: t2[4] += 1
    print(f"{name:24s}: inv={len(invols):2d} | T1={t1[0]:3d} (C4={t1[1]},C8={t1[2]},C16={t1[3]},N={t1[4]}) | T2={t2[0]:3d} (C4={t2[1]},C8={t2[2]},C16={t2[3]},N={t2[4]})")
