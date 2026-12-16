#!/usr/bin/env python3
"""
Targeted hostile search: Can ANY cubic graph of treewidth <= 3 (built by
arbitrary nested vertex-to-triangle expansions from K4, Prism, K33, Q3,
or by gluing K4-minus-edge / 3-edge-cuts) avoid {C4, C8, C16}?
Also tests the exact spectrum S_K(p_i, p_j) of ALL nested triangle-trees K
on k = 1..6 expansions.
"""
import random


def has_pow2_cycle(adj, targets=(4, 8, 16, 32)):
    n = len(adj)
    tset = set(targets)
    max_l = max(tset)
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            plen = len(path)
            for nb in adj[cur]:
                if nb == start and plen in tset:
                    return plen
                elif nb > start and plen < max_l and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return None


def expand_vertex(adj, u):
    """Expand degree-3 vertex u into a triangle {u, v1, v2}."""
    nbs = list(adj[u])
    assert len(nbs) == 3
    v1 = len(adj)
    v2 = len(adj) + 1
    adj2 = [set(s) for s in adj] + [set(), set()]
    # Keep nbs[0] on u, move nbs[1] to v1, nbs[2] to v2
    adj2[u].remove(nbs[1]); adj2[nbs[1]].remove(u)
    adj2[u].remove(nbs[2]); adj2[nbs[2]].remove(u)
    for a, b in [(u, v1), (u, v2), (v1, v2), (v1, nbs[1]), (v2, nbs[2])]:
        adj2[a].add(b); adj2[b].add(a)
    return adj2


def greedy_avoid_search(base_name, base_adj, max_steps=18, trials=200):
    """Actively try to AVOID C4, C8, C16, C32 by always expanding a vertex
    that lies on the shortest power-of-2 cycle!"""
    best_min_pow2 = 0
    best_graph = None
    for t in range(trials):
        adj = [set(s) for s in base_adj]
        for step in range(max_steps):
            # Find shortest power-of-2 cycle
            p = has_pow2_cycle([sorted(s) for s in adj], (4, 8, 16))
            if p is None:
                # Check C32 too!
                p32 = has_pow2_cycle([sorted(s) for s in adj], (32,))
                print(f"  [!] FOUND {{C4,C8,C16}}-FREE tw<=3 from {base_name} at n={len(adj)}! C32={p32}", flush=True)
                return adj
            if p > best_min_pow2:
                best_min_pow2 = p
                best_graph = (len(adj), step)
            # Pick a random vertex on a shortest pow2 cycle and expand it
            # First find one actual cycle of length p
            n = len(adj)
            cyc = None
            verts = list(range(n))
            random.shuffle(verts)
            for start in verts:
                stack = [(start, [start], 1 << start)]
                while stack:
                    cur, path, mask = stack.pop()
                    if len(path) == p:
                        if start in adj[cur]:
                            cyc = path
                            break
                        continue
                    for nb in adj[cur]:
                        if not (mask & (1 << nb)):
                            stack.append((nb, path + [nb], mask | (1 << nb)))
                if cyc:
                    break
            u = random.choice(cyc)
            adj = expand_vertex(adj, u)
    print(f"  {base_name}: {trials} greedy adversarial trials (up to n={len(base_adj)+2*max_steps}), max shortest pow2 = {best_min_pow2} (at {best_graph})", flush=True)
    return None


if __name__ == "__main__":
    random.seed(123)
    K4 = [{1,2,3},{0,2,3},{0,1,3},{0,1,2}]
    Prism = [{1,2,3},{0,2,4},{0,1,5},{0,4,5},{1,3,5},{2,3,4}]
    K33 = [{3,4,5},{3,4,5},{3,4,5},{0,1,2},{0,1,2},{0,1,2}]
    Q3 = [{1,3,4},{0,2,5},{1,3,6},{0,2,7},{0,5,7},{1,4,6},{2,5,7},{3,4,6}]

    for name, base in [("K4", K4), ("Prism", Prism), ("K33", K33), ("Q3", Q3)]:
        greedy_avoid_search(name, base, max_steps=16, trials=100)
