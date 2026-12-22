import random, time
from collections import deque

def has_pow2_cycle_thru_edge(n, adj, u, v, max_p2):
    """Check if adding edge (u, v) creates any simple cycle of length in {4, 8, 16, 32, ...} <= max_p2.
    Equivalent to: simple u-v path of length in {3, 7, 15, 31, ...} in current graph."""
    targets = set()
    p = 4
    while p <= max_p2 and p <= n:
        targets.add(p - 1)
        p *= 2
    if not targets:
        return False
    max_t = max(targets)
    # Fast BFS check first: if dist(u, v) > max_t, impossible
    vis = [False] * n
    vis[u] = True
    def dfs(curr, depth):
        if depth in targets and curr == v:
            return True
        if depth == max_t:
            return False
        for w in adj[curr]:
            if not vis[w]:
                if w == v:
                    if (depth + 1) in targets:
                        return True
                    continue
                vis[w] = True
                if dfs(w, depth + 1):
                    return True
                vis[w] = False
        return False
    return dfs(u, 0)

def greedy_2deg_pow2_free(target_n, seed=0):
    """Build a 2-degenerate power-of-2-free graph by repeatedly adding a new vertex
    adjacent to 2 existing vertices (u, v) that do not create a C_{2^k}."""
    rng = random.Random(seed)
    # Start with K_3 (3 vertices, 3 edges, 2-degenerate, pow2-free)
    adj = [[1, 2], [0, 2], [0, 1]]
    n = 3
    m = 3
    while n < target_n:
        # Try pairs (u, v) in random order; prefer pairs that maximize edge count (always +2 if found!)
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(pairs)
        added = False
        for u, v in pairs:
            # Adding vertex n with edges (n, u) and (n, v) creates a C_{2^k} iff
            # there is a u-v path of length 2^k - 2 in current graph (i.e. {2, 6, 14, 30})!
            # Check u-v path of length in {2, 6, 14, 30}:
            targets = set()
            p = 4
            while p <= n + 1:
                targets.add(p - 2)
                p *= 2
            max_t = max(targets)
            vis = [False] * n
            vis[u] = True
            hit = False
            def dfs(curr, depth):
                nonlocal hit
                if hit: return
                if depth == max_t: return
                for w in adj[curr]:
                    if not vis[w]:
                        if w == v:
                            if (depth + 1) in targets:
                                hit = True
                            continue
                        vis[w] = True
                        dfs(w, depth + 1)
                        vis[w] = False
            dfs(u, 0)
            if not hit:
                adj.append([u, v])
                adj[u].append(n)
                adj[v].append(n)
                n += 1
                m += 2
                added = True
                break
        if not added:
            # Must add with degree 1 (bridge)
            u = rng.randrange(n)
            adj.append([u])
            adj[u].append(n)
            n += 1
            m += 1
    return n, m, adj

print("=== PROBING 2-DEGENERATE POWER-OF-2-FREE BLOCK DENSITY (Target > 27/17 = 1.5882) ===")
best_ratio = 0.0
best_nm = (0, 0)
for target_n in [15, 20, 25, 30]:
    max_m = 0
    for seed in range(20):
        n, m, adj = greedy_2deg_pow2_free(target_n, seed=seed)
        if m > max_m:
            max_m = m
        # 1-vertex cactus gluing ratio of a block on n vertices, m edges is m / (n - 1)!
        ratio = m / (n - 1)
        if ratio > best_ratio:
            best_ratio = ratio
            best_nm = (n, m)
    print(f"  n={target_n:2d}: max_m={max_m:2d}, m/n={max_m/target_n:.4f}, cactus_ratio m/(n-1)={max_m/(target_n-1):.4f}")
print(f"Best cactus ratio found: {best_nm[1]}/{best_nm[0]-1} = {best_ratio:.4f} (vs Note 2 B_18 = 27/17 = 1.5882)")
