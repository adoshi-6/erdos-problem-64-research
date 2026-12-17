#!/usr/bin/env python3
"""
Hub-Lift Census for Claude's Hub Equalization Lemma (HE):
Build {C_4, C_8}-free mixed-degree graphs G with an independent degree-4 hub h
(deg(h)=4, all other vertices deg=3, N(h) = {a,b,c,d} pairwise nonadjacent)
from:
  1. Trunc(Petersen) (n = 30 -> 31)
  2. Balaban 10-cage (n = 70 -> 71, bipartite girth 10)
  3. Frobenius Cayley F(13, 6) (n = 78 -> 79, non-bipartite {C_4, C_8}-free)
  4. Frobenius Cayley F(19, 6) (n = 114 -> 115, non-bipartite {C_4, C_8}-free)

For each valid {C_4, C_8}-free hub insertion h (and also checking {C_4, C_8, C_16}-free G if any):
  - Compute K_{P_1}, K_{P_2}, K_{P_3} (exponents k in {2,3,4} for C_{2^k} using exactly 1 pairing edge,
    i.e. simple path of length 2^k - 1 in G - h between a pair in P_i, lifting to a (2^k + 1)-cycle through h).
  - Check whether K_{P_i} intersect K_{P_j} is nonempty.
  - When equal exponent k occurs across two pairings sharing a neighbor x in {a,b,c,d},
    check whether there exist two lifted (2^k + 1)-cycles Z, Z' whose overlap is ONLY the single edge hx
    (forcing a simple C_{2^{k+1}} = Z xor Z' in G!).
"""
import random
from collections import deque

def trunc_petersen():
    # Petersen edges
    pe = []
    for i in range(5):
        pe.append((i, (i+1)%5))
        pe.append((i, i+5))
        pe.append((5+i, 5+(i+2)%5))
    padj = [[] for _ in range(10)]
    for u, v in pe:
        padj[u].append(v); padj[v].append(u)
    n = 30
    adj = [set() for _ in range(n)]
    for u in range(10):
        a, b, c = 3*u, 3*u+1, 3*u+2
        for x, y in ((a,b),(b,c),(c,a)):
            adj[x].add(y); adj[y].add(x)
    for u, v in pe:
        nu = 3*u + padj[u].index(v)
        nv = 3*v + padj[v].index(u)
        adj[nu].add(nv); adj[nv].add(nu)
    return n, adj

def balaban_10_cage():
    lcf = [-9, -25, -19, 29, 13, 35, -13, -29, 19, 25, 9, -29, 29, 17, 33, 21, 9, -13, -31, -9,
           25, 17, 9, -31, 27, -9, 17, -19, -29, 27, -17, -9, -29, 33, -25, 25, -21, 17, -17, 29,
           35, -29, 17, -17, 21, -25, 25, -33, 29, 9, 17, -27, 29, 19, -17, 9, -27, 31, -9, -17,
           -25, 9, 31, 13, -9, -21, -33, -17, -29, 29]
    n = 70
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i+1)%n); adj[(i+1)%n].add(i)
        j = (i + lcf[i]) % n
        adj[i].add(j); adj[j].add(i)
    return n, adj

def frobenius_cayley(p, r):
    # Gamma = Z_p rtimes Z_6 with t: x -> r*x mod p (ord(r)=6), S = {a=(1,3), b=(0,1), b^-1=(0,5)}
    d = 6
    rp = [pow(r, k, p) for k in range(d)]
    n = p * d
    def enc(x, y): return x * d + y
    def mul(g1, g2): return ((g1[0] + rp[g1[1]] * g2[0]) % p, (g1[1] + g2[1]) % d)
    a = (1, 3); b = (0, 1); B = (0, 5)
    adj = [set() for _ in range(n)]
    for x in range(p):
        for y in range(d):
            u = enc(x, y)
            for g in (a, b, B):
                v = enc(*mul((x, y), g))
                adj[u].add(v); adj[v].add(u)
    return n, adj

def bfs_dist(n, adj, s):
    dist = [-1] * n; dist[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1; q.append(v)
    return dist

def has_path_of_len_list(adj, s, t, target_len, max_paths=80):
    # Collect up to max_paths simple s-t paths of exact length target_len (as vertex-set bitmasks excluding s, t)
    # Use BFS distance pruning from t
    n = len(adj)
    d_t = bfs_dist(n, adj, t)
    if d_t[s] == -1 or d_t[s] > target_len:
        return []
    paths = []
    # Recursive DFS with node budget
    nodes = 0
    def dfs(u, rem, vis):
        nonlocal nodes
        nodes += 1
        if nodes > 40000 or len(paths) >= max_paths:
            return
        if rem == 1:
            if t in adj[u]:
                paths.append(vis)
            return
        for v in adj[u]:
            if v != t and not (vis & (1 << v)):
                if d_t[v] != -1 and d_t[v] <= rem - 1:
                    dfs(v, rem - 1, vis | (1 << v))
                    if nodes > 40000 or len(paths) >= max_paths:
                        return
    dfs(s, target_len, 0)
    return paths

def check_hub_is_c4_c8_free(adj_minus_h, nbrs):
    # Check if adding h connected to nbrs={a,b,c,d} creates any C_4 or C_8 through h
    # C_4 through h <-> path of len 2 between two nbrs
    # C_8 through h <-> path of len 6 between two nbrs
    for i in range(4):
        for j in range(i + 1, 4):
            u, v = nbrs[i], nbrs[j]
            if v in adj_minus_h[u]:
                return False  # not independent!
            if has_path_of_len_list(adj_minus_h, u, v, 2, max_paths=1):
                return False
            if has_path_of_len_list(adj_minus_h, u, v, 6, max_paths=1):
                return False
    return True

def run_hub_census(name, n, base_adj, n_samples=25):
    random.seed(42)
    edges = [(u, v) for u in range(n) for v in base_adj[u] if u < v]
    tested = 0
    shared_k_count = 0
    t1_overlap_count = 0
    disjoint_kp_count = 0
    kp_examples = []

    for _ in range(n_samples * 40):
        if tested >= n_samples:
            break
        e1 = random.choice(edges)
        e2 = random.choice(edges)
        u1, v1 = e1; u2, v2 = e2
        if len({u1, v1, u2, v2}) < 4:
            continue
        # Remove e1 and e2
        adj = [set(s) for s in base_adj]
        adj[u1].remove(v1); adj[v1].remove(u1)
        adj[u2].remove(v2); adj[v2].remove(u2)
        nbrs = [u1, v1, u2, v2]
        if not check_hub_is_c4_c8_free(adj, nbrs):
            continue

        tested += 1
        # Pairings: P1 = [(u1,v1), (u2,v2)], P2 = [(u1,u2), (v1,v2)], P3 = [(u1,v2), (v1,u2)]
        pairings = [
            [(u1, v1), (u2, v2)],
            [(u1, u2), (v1, v2)],
            [(u1, v2), (v1, u2)],
        ]
        # For each pair (x, y) among nbrs and k in {2, 3, 4} (path len 3, 7, 15):
        # Store paths_map[(x, y, k)] = list of internal vertex bitmasks
        paths_map = {}
        K_P = [set(), set(), set()]
        for pi, P in enumerate(pairings):
            for x, y in P:
                for k in (2, 3, 4):  # 2^k = 4, 8, 16 -> path len = 3, 7, 15
                    plen = (1 << k) - 1
                    plist = has_path_of_len_list(adj, x, y, plen, max_paths=60)
                    paths_map[(x, y, k)] = plist
                    paths_map[(y, x, k)] = plist
                    if plist:
                        K_P[pi].add(k)

        # Check pairwise intersections of K_P
        has_shared = bool((K_P[0] & K_P[1]) or (K_P[0] & K_P[2]) or (K_P[1] & K_P[2]))
        if has_shared:
            shared_k_count += 1
        else:
            disjoint_kp_count += 1

        # Check exact t=1 overlap (disjoint internal vertices!) across two pairings sharing a vertex x
        found_t1 = False
        for k in (2, 3, 4):
            for x in nbrs:
                others = [y for y in nbrs if y != x]
                for i in range(3):
                    for j in range(i + 1, 3):
                        y1, y2 = others[i], others[j]
                        l1 = paths_map.get((x, y1, k), [])
                        l2 = paths_map.get((x, y2, k), [])
                        if not l1 or not l2:
                            continue
                        # Two lifted (2^k+1)-cycles x-P1-y1-h-x and x-P2-y2-h-x share ONLY edge hx
                        # iff internal(P1) & internal(P2) == 0 and y2 not in internal(P1) and y1 not in internal(P2)
                        b1 = 1 << y1; b2 = 1 << y2
                        for m1 in l1:
                            if m1 & b2: continue
                            for m2 in l2:
                                if (m2 & b1) == 0 and (m1 & m2) == 0:
                                    found_t1 = True
                                    break
                            if found_t1: break
                        if found_t1: break
                    if found_t1: break
                if found_t1: break
            if found_t1: break
        if found_t1:
            t1_overlap_count += 1
        if len(kp_examples) < 3:
            kp_examples.append([sorted(s) for s in K_P])

    print(f"=== {name} (n={n+1}, {tested} valid {{C4,C8}}-free hubs) ===")
    print(f"  K_P pairwise-disjoint: {disjoint_kp_count}/{tested}")
    print(f"  K_P shared exponent:   {shared_k_count}/{tested}")
    print(f"  Exact t=1 overlap (forces C_{{2^(k+1)}}): {t1_overlap_count}/{tested}")
    print(f"  Sample [K_P1, K_P2, K_P3]: {kp_examples}")

def trunc_heawood():
    he = [(i, (i+1)%14) for i in range(14)] + [(i, (i+5)%14) for i in range(0, 14, 2)]
    hadj = [[] for _ in range(14)]
    for u, v in he:
        hadj[u].append(v); hadj[v].append(u)
    adj = [set() for _ in range(42)]
    for u in range(14):
        a, b, c = 3*u, 3*u+1, 3*u+2
        for x, y in ((a, b), (b, c), (c, a)):
            adj[x].add(y); adj[y].add(x)
    for u, v in he:
        nu = 3*u + hadj[u].index(v)
        nv = 3*v + hadj[v].index(u)
        adj[nu].add(nv); adj[nv].add(nu)
    return 42, adj

def f13_6_plus_c3():
    n78, adj78 = frobenius_cayley(13, 4)
    nbr0 = list(adj78[0])
    adj80 = [set(s) for s in adj78] + [set(), set()]
    for idx, nb in enumerate(nbr0):
        adj80[0].remove(nb); adj80[nb].remove(0)
        vnew = 0 if idx == 0 else (78 if idx == 1 else 79)
        adj80[vnew].add(nb); adj80[nb].add(vnew)
    for x, y in ((0, 78), (78, 79), (79, 0)):
        adj80[x].add(y); adj80[y].add(x)
    return 80, adj80

run_hub_census("Trunc(Heawood)+h (NON-BIP)", *trunc_heawood(), n_samples=20)
run_hub_census("F(13,6)+C3+h (NON-BIP)", *f13_6_plus_c3(), n_samples=20)
run_hub_census("F(13,6)+h (BIP)", *frobenius_cayley(13, 4), n_samples=20)
run_hub_census("F(19,6)+h (BIP)", *frobenius_cayley(19, 8), n_samples=15)
