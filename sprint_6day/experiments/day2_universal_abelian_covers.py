#!/usr/bin/env python3
"""
Test the Universal Abelian Cover B x Z^{beta_1} of small cubic base graphs:
  K4, K3,3, Prism (C3 x K2), Cube (Q3), Petersen.
A simple cycle of length L in B x Z^{beta_1} is a non-backtracking closed walk
of length L in B with net homology 0 in Z^{beta_1} and NO zero-homology sub-walk!
We test L = 4, 8, 16, 32 (using DFS with exact Z^{beta_1} vectors).
"""
import time

def build_spanning_tree_chords(n, adj):
    vis = {0}
    tree_edges = set()
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in vis:
                vis.add(v)
                tree_edges.add((min(u, v), max(u, v)))
                stack.append(v)
    chords = []
    for u in range(n):
        for v in adj[u]:
            if u < v and (u, v) not in tree_edges:
                chords.append((u, v))
    beta = len(chords)
    cmap = {}
    for idx, (u, v) in enumerate(chords):
        # Use a single integer encoding base B=100 (safe for walks up to length 64)
        val = 100 ** idx
        cmap[(u, v)] = val
        cmap[(v, u)] = -val
    return beta, cmap

def find_balanced_simple_cycle(n, adj, cmap, length, max_nodes=3000000):
    """Find a simple cycle of exact length in the universal abelian cover B x Z^{beta_1}."""
    nodes = [0]
    for start in range(n):
        vis = {(start, 0)}
        path = [start]

        def dfs(u, g, step, prev):
            nodes[0] += 1
            if nodes[0] > max_nodes:
                return False
            if step == length - 1:
                for v in adj[u]:
                    if v == prev:
                        continue
                    if v == start and g + cmap.get((u, v), 0) == 0:
                        return True
                return False
            for v in adj[u]:
                if v == prev:
                    continue
                ng = g + cmap.get((u, v), 0)
                st = (v, ng)
                if st not in vis:
                    vis.add(st)
                    path.append(v)
                    if dfs(v, ng, step + 1, u):
                        return True
                    path.pop()
                    vis.remove(st)
            return False

        if dfs(start, 0, 0, -1):
            return path, nodes[0]
        if nodes[0] > max_nodes:
            return "TIMEOUT", nodes[0]
    return None, nodes[0]

def main():
    graphs = {
        "K4": (4, {0:[1,2,3], 1:[0,2,3], 2:[0,1,3], 3:[0,1,2]}),
        "K3,3": (6, {0:[3,4,5], 1:[3,4,5], 2:[3,4,5], 3:[0,1,2], 4:[0,1,2], 5:[0,1,2]}),
        "Prism": (6, {0:[1,2,3], 1:[0,2,4], 2:[0,1,5], 3:[0,4,5], 4:[1,3,5], 5:[2,3,4]}),
        "Cube_Q3": (8, {0:[1,2,4], 1:[0,3,5], 2:[0,3,6], 3:[1,2,7], 4:[0,5,6], 5:[1,4,7], 6:[2,4,7], 7:[3,5,6]}),
        "Petersen": (10, {
            0:[1,4,5], 1:[0,2,6], 2:[1,3,7], 3:[2,4,8], 4:[3,0,9],
            5:[0,7,8], 6:[1,8,9], 7:[2,9,5], 8:[3,5,6], 9:[4,6,7],
        }),
    }
    for name, (n, adj) in graphs.items():
        beta, cmap = build_spanning_tree_chords(n, adj)
        print(f"\n=== Universal Abelian Cover of {name} (n={n}, beta1={beta}) ===")
        for L in [4, 8, 16]:
            t0 = time.time()
            res, cnt = find_balanced_simple_cycle(n, adj, cmap, L)
            dt = time.time() - t0
            if isinstance(res, list):
                print(f"  C_{L}: FOUND in {dt:.3f}s ({cnt} nodes): {res}")
            else:
                print(f"  C_{L}: {res} in {dt:.3f}s ({cnt} nodes)")

if __name__ == "__main__":
    main()
