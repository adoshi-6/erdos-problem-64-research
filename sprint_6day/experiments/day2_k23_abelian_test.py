#!/usr/bin/env python3
"""
Test Candidate Theorem 3: Does EVERY abelian voltage cover of K_{2,3} = Theta(2,2,2)
contain a simple C4, C8, C16, or C32?
K_{2,3}: branch vertices 0, 1; middle vertices 2, 3, 4.
Path P = 0-2-1 (voltage 0), Q = 0-3-1 (voltage x on 3-1), R = 0-4-1 (voltage y on 4-1).
Test all (x, y) in Z_m^2 for m = 1..25 (and Z_2 x Z_2, Z_3 x Z_3, etc.)!
"""
import itertools

ADJ = {0:[2,3,4], 1:[2,3,4], 2:[0,1], 3:[0,1], 4:[0,1]}

def has_pow2_cycle_k23(x, y, m):
    # Graph on {0..4} x Z_m
    adj = {}
    for g in range(m):
        adj[(0, g)] = [(2, g), (3, g), (4, g)]
        adj[(2, g)] = [(0, g), (1, g)]
        adj[(3, g)] = [(0, g), (1, (g + x) % m)]
        adj[(4, g)] = [(0, g), (1, (g + y) % m)]
        adj[(1, g)] = [(2, g), (3, (g - x) % m), (4, (g - y) % m)]
    # Check C4, C8, C16, C32 starting at (0, 0) (all cycles must visit 0!)
    # Even better: contract degree-2 vertices 2,3,4!
    # Every cycle in K_{2,3} x Z_m is a simple cycle in the bipartite multigraph
    # between (0, g) and (1, g') with edges:
    #   (0,g) --[2]--> (1,g),  (0,g) --[3]--> (1,g+x),  (0,g) --[4]--> (1,g+y)
    # A simple cycle of length 2L in K_{2,3} x Z_m is a simple cycle of length L
    # in this 3-regular bipartite multigraph (L = 2 -> C4, L = 4 -> C8, L = 8 -> C16, L = 16 -> C32)!
    # Wait: L=2 means two parallel edges between (0,g) and (1,g'), i.e. x=0, y=0, or x=y!
    if x == 0 or y == 0 or x == y:
        return 4
    # For L = 4, 8, 16: alternating steps: from 0 add s in {0, x, y}, from 1 subtract t in {0, x, y} (t != s)
    # Wait: net step from (0, g) to (0, g + s - t) with s != t in {0, x, y}!
    # So a cycle of length 4k in K_{2,3} x Z_m is a sequence of k steps (s_i, t_i)
    # where s_i != t_i, t_i != s_{i+1}, all (0, g_i) distinct, and all (1, g_i + s_i) distinct!
    steps = [0, x, y]
    for k in [2, 4, 8]:  # k=2 -> C8, k=4 -> C16, k=8 -> C32
        vis0 = {0}
        vis1 = set()
        def dfs(g0, depth, last_t):
            if depth == k:
                return g0 == 0
            for s in steps:
                if s == last_t:
                    continue
                g1 = (g0 + s) % m
                if g1 in vis1:
                    continue
                vis1.add(g1)
                for t in steps:
                    if t == s:
                        continue
                    ng0 = (g1 - t) % m
                    if depth + 1 == k:
                        if ng0 == 0 and t != first_s[0]:
                            vis1.remove(g1)
                            return True
                    elif ng0 not in vis0:
                        vis0.add(ng0)
                        if dfs(ng0, depth + 1, t):
                            vis0.remove(ng0)
                            vis1.remove(g1)
                            return True
                        vis0.remove(ng0)
                vis1.remove(g1)
            return False
        first_s = [0]
        # Start with any first s in steps
        found = False
        for fs in steps:
            first_s[0] = fs
            g1 = fs % m
            vis1.add(g1)
            for t in steps:
                if t == fs: continue
                ng0 = (g1 - t) % m
                if k == 1:
                    continue
                if ng0 not in vis0:
                    vis0.add(ng0)
                    if dfs(ng0, 1, t):
                        found = True
                    vis0.remove(ng0)
                if found: break
            vis1.remove(g1)
            if found: break
        if found:
            return 4 * k
    return None

def main():
    max_len = 0
    for m in range(1, 30):
        misses = []
        dist = {4: 0, 8: 0, 16: 0, 32: 0}
        for x in range(m):
            for y in range(m):
                res = has_pow2_cycle_k23(x, y, m)
                if res is None:
                    misses.append((x, y))
                else:
                    dist[res] += 1
                    if res > max_len:
                        max_len = res
        if misses:
            print(f"Z_{m}: MISSES = {len(misses)}! Sample: {misses[:5]}")
        elif m in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
            print(f"Z_{m}: 0 misses! dist = {dist}")
    print(f"Done m=1..29, max shortest pow2 cycle = {max_len}")

if __name__ == "__main__":
    main()
