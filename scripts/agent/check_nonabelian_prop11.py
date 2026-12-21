from collections import deque

def make_group(m, twisted):
    """F(7,3) x| C_{2^m}, elements (x, y, t) with x in Z_7, y in Z_3, t in Z_{2^m}.
    F(7,3): (x1, y1)*(x2, y2) = ((x1 + 2^y1 * x2) % 7, (y1 + y2) % 3).
    tau(x, y) = ((-x) % 7, y) if twisted and t is odd, else (x, y)."""
    M = 1 << m
    elems = [(x, y, t) for x in range(7) for y in range(3) for t in range(M)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    def mul_tuple(e1, e2):
        x1, y1, t1 = e1
        x2, y2, t2 = e2
        # Apply tau^{t1} to (x2, y2)
        if twisted and (t1 % 2 == 1):
            x2 = (-x2) % 7
        x = (x1 + (pow(2, y1, 7) * x2)) % 7
        y = (y1 + y2) % 3
        t = (t1 + t2) % M
        return (x, y, t)
    mul = [[idx[mul_tuple(elems[i], elems[j])] for j in range(n)] for i in range(n)]
    inv = [0] * n
    for i in range(n):
        for j in range(n):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return n, mul, inv, elems

def generates(n, mul, S):
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for s in S:
            v = mul[u][s]
            if v not in seen:
                seen.add(v); q.append(v)
    return len(seen) == n

def check_word_simple_cycle(mul, S_map, word):
    """Check if word (list of keys in S_map) gives a simple cycle of length len(word) from 0."""
    cur = 0
    seen = {0}
    L = len(word)
    for step, ch in enumerate(word):
        cur = mul[cur][S_map[ch]]
        if step < L - 1:
            if cur in seen:
                return False
            seen.add(cur)
        else:
            return cur == 0
    return False

def has_simple_cycle_from_0(n, mul, S, L):
    vis = [False] * n
    vis[0] = True
    def dfs(u, depth):
        if depth == L:
            return any(mul[u][s] == 0 for s in S)
        for s in S:
            v = mul[u][s]
            if not vis[v]:
                vis[v] = True
                if dfs(v, depth + 1):
                    return True
                vis[v] = False
        return False
    return dfs(0, 1)

for name, m, tw in [
    ("F(7,3) x C2 (n=42)", 1, False),
    ("F(7,3) x|_tau C2 (n=42)", 1, True),
    ("F(7,3) x C4 (n=84)", 2, False),
    ("F(7,3) x|_tau C4 (n=84)", 2, True),
]:
    n, mul, inv, elems = make_group(m, tw)
    invols = [i for i in range(1, n) if inv[i] == i]
    non_invol_pairs = [(i, inv[i]) for i in range(1, n) if i < inv[i]]
    # Type I: {a, b, b^-1}
    t1_tot = 0
    t1_c4 = t1_c8 = t1_c16 = t1_none = 0
    for a in invols:
        for b, bi in non_invol_pairs:
            S = [a, b, bi]
            if not generates(n, mul, S):
                continue
            t1_tot += 1
            if has_simple_cycle_from_0(n, mul, S, 4): t1_c4 += 1
            elif has_simple_cycle_from_0(n, mul, S, 8): t1_c8 += 1
            elif has_simple_cycle_from_0(n, mul, S, 16): t1_c16 += 1
            else: t1_none += 1
    # Type II: {a, b, c}
    t2_tot = 0
    t2_c4 = t2_c8 = t2_c16 = t2_none = 0
    for i in range(len(invols)):
        for j in range(i+1, len(invols)):
            for k in range(j+1, len(invols)):
                S = [invols[i], invols[j], invols[k]]
                if not generates(n, mul, S):
                    continue
                t2_tot += 1
                if has_simple_cycle_from_0(n, mul, S, 4): t2_c4 += 1
                elif has_simple_cycle_from_0(n, mul, S, 8): t2_c8 += 1
                elif has_simple_cycle_from_0(n, mul, S, 16): t2_c16 += 1
                else: t2_none += 1
    print(f"{name:26s}: invols={len(invols):2d} | TypeI={t1_tot:3d} (C4={t1_c4}, C8={t1_c8}, C16={t1_c16}, NONE={t1_none}) | TypeII={t2_tot:3d} (C4={t2_c4}, C8={t2_c8}, C16={t2_c16}, NONE={t2_none})")
