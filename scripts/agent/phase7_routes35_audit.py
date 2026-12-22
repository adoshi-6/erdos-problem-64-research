#!/usr/bin/env python3
"""
Phase 7 Routes 3 & 5 Hostile Audit:
  - Route 3 (Binary Cycle-Space Coding Theory): Exact weight distribution of C(B18) (all 2^10=1024 codewords),
    split into simple cycles (circuits) vs disconnected/Eulerian codewords.
  - Route 5 (Ihara Zeta / Non-Backtracking Matrix B): Exact tr(B^k) and primitive walk counts at k=4,8,16
    vs exact simple cycle counts on B18 (power-of-2-free, n=18, m=27) AND on Markstrom's 24-vertex
    {C4, C8}-free 3-connected cubic graph (if present) AND Petersen graph (n=10, m=15).
"""
from collections import Counter

B18_EDGES = [
    (0,1),(0,2),(0,4),(0,5),(0,11),(0,13),(1,5),(1,6),(1,8),(1,16),
    (2,4),(2,17),(3,10),(3,11),(4,9),(5,7),(5,10),(6,9),(6,17),(7,12),
    (7,14),(8,12),(10,15),(11,13),(12,14),(13,15),(14,16)
]

PETERSEN_EDGES = [
    (0,1),(1,2),(2,3),(3,4),(4,0),
    (5,7),(7,9),(9,6),(6,8),(8,5),
    (0,5),(1,6),(2,7),(3,8),(4,9)
]

def cycle_space_basis(n, edges):
    """Return fundamental cycle basis over GF(2) as list of integer bitmasks."""
    m = len(edges)
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    parent = [-1] * n
    pedge = [-1] * n
    depth = [-1] * n
    depth[0] = 0
    q = [0]
    tree_edges = set()
    while q:
        u = q.pop(0)
        for v, idx in adj[u]:
            if depth[v] == -1:
                depth[v] = depth[u] + 1
                parent[v] = u
                pedge[v] = idx
                tree_edges.add(idx)
                q.append(v)
    basis = []
    for idx, (u, v) in enumerate(edges):
        if idx in tree_edges:
            continue
        mask = 1 << idx
        a, b = u, v
        while depth[a] > depth[b]:
            mask ^= 1 << pedge[a]
            a = parent[a]
        while depth[b] > depth[a]:
            mask ^= 1 << pedge[b]
            b = parent[b]
        while a != b:
            mask ^= 1 << pedge[a]
            mask ^= 1 << pedge[b]
            a = parent[a]
            b = parent[b]
        basis.append(mask)
    return basis

def is_simple_cycle_mask(n, edges, mask):
    if mask == 0:
        return False
    deg = [0] * n
    verts = set()
    adj = {}
    for idx, (u, v) in enumerate(edges):
        if (mask >> idx) & 1:
            deg[u] += 1; deg[v] += 1
            verts.add(u); verts.add(v)
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
    for v in verts:
        if deg[v] != 2:
            return False
    # check connected
    start = next(iter(verts))
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for nb in adj[u]:
            if nb not in seen:
                seen.add(nb); stack.append(nb)
    return len(seen) == len(verts)

def analyze_cycle_space(name, n, edges):
    basis = cycle_space_basis(n, edges)
    dim = len(basis)
    total_wt = Counter()
    simple_wt = Counter()
    non_simple_wt = Counter()
    for bits in range(1 << dim):
        mask = 0
        for i in range(dim):
            if (bits >> i) & 1:
                mask ^= basis[i]
        w = mask.bit_count()
        total_wt[w] += 1
        if w > 0:
            if is_simple_cycle_mask(n, edges, mask):
                simple_wt[w] += 1
            else:
                non_simple_wt[w] += 1
    print(f"=== ROUTE 3: Cycle Space C({name}) [n={n}, m={len(edges)}, dim={dim}] ===")
    for k in (4, 8, 16):
        print(f"  weight {k:2d}: total_codewords={total_wt[k]:4d} | simple_cycles={simple_wt[k]:4d} | disconnected_or_eulerian={non_simple_wt[k]:4d}")
    print(f"  all_simple_weights: {dict(sorted(simple_wt.items()))}")

def matmul(A, B):
    n = len(A)
    res = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ri = res[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    Ri[j] += aik * Bk[j]
    return res

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def hashimoto_matrix(n, edges):
    dir_edges = []
    for u, v in edges:
        dir_edges.append((u, v))
        dir_edges.append((v, u))
    M = len(dir_edges)
    B = [[0] * M for _ in range(M)]
    for i, (u1, v1) in enumerate(dir_edges):
        for j, (u2, v2) in enumerate(dir_edges):
            if v1 == u2 and u1 != v2:
                B[i][j] = 1
    return B

def analyze_ihara(name, n, edges):
    B = hashimoto_matrix(n, edges)
    B2 = matmul(B, B)
    B4 = matmul(B2, B2)
    B8 = matmul(B4, B4)
    B16 = matmul(B8, B8)
    tr1 = trace(B)
    tr2 = trace(B2)
    tr4 = trace(B4)
    tr8 = trace(B8)
    tr16 = trace(B16)
    prim4 = tr4 - tr2
    prim8 = tr8 - tr4
    prim16 = tr16 - tr8
    print(f"=== ROUTE 5: Hashimoto / Ihara Zeta of {name} [n={n}, m={len(edges)}] ===")
    print(f"  tr(B^1)={tr1}, tr(B^2)={tr2}")
    print(f"  k= 4: tr(B^4) ={tr4:10d} | primitive_oriented_walks={prim4:10d}")
    print(f"  k= 8: tr(B^8) ={tr8:10d} | primitive_oriented_walks={prim8:10d}")
    print(f"  k=16: tr(B^16)={tr16:10d} | primitive_oriented_walks={prim16:10d}")

analyze_cycle_space("B18", 18, B18_EDGES)
analyze_ihara("B18", 18, B18_EDGES)
analyze_cycle_space("Petersen", 10, PETERSEN_EDGES)
analyze_ihara("Petersen", 10, PETERSEN_EDGES)
