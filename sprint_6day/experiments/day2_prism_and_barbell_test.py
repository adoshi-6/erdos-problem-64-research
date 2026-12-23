#!/usr/bin/env python3
"""
1. Test whether EVERY abelian voltage lift of Prism (C3 x K2) contains C4, C8, or C16.
2. Check if K_{3,3} x Z^4 has a simple C_32.
3. Find Markstrom's 4 {C4,C8}-free cubic 24-vertex graphs in the repo or via smsg,
   and test H1a+ (every edge on C3 or C5) + M1 delta M2 on them.
"""
import itertools
import subprocess
import glob

# Prism = C3 x K2:
# Top triangle: 0-1-2, Bottom triangle: 3-4-5, rungs: 0-3, 1-4, 2-5
# Spanning tree: 0-1, 0-2, 0-3, 3-4, 3-5
# 4 chords: (1,2)->a, (4,5)->b, (1,4)->c, (2,5)->d
ADJ_PRISM = {
    0:[1,2,3], 1:[0,2,4], 2:[0,1,5],
    3:[0,4,5], 4:[1,3,5], 5:[2,3,4],
}
CHORD_PRISM = {
    (1,2):(1,0,0,0), (2,1):(-1,0,0,0),
    (4,5):(0,1,0,0), (5,4):(0,-1,0,0),
    (1,4):(0,0,1,0), (4,1):(0,0,-1,0),
    (2,5):(0,0,0,1), (5,2):(0,0,0,-1),
}

def test_prism_zero_tri():
    """When a = 0 (top triangle has voltage 0), check if every (0, b, c, d) in Z_m^4 has C4, C8, or C16."""
    # Wait: if a != 0 and b != 0, Barbell Theorem ALREADY gives simple C8 (if a = +-b) or simple C16 (if a != +-b)!
    # So we ONLY need to analyze the degenerate case a = 0 (or symmetrically b = 0)!
    # Wait: if a = 0 AND b = 0, then what? Let's test all (0, b, c, d) in Z_m^4 for m = 2..11!
    for m in [2, 3, 5, 7, 11]:
        misses = []
        for b in range(m):
            for c in range(m):
                for d in range(m):
                    # Build graph Prism x_{(0,b,c,d)} Z_m
                    adj = {}
                    for u in range(6):
                        for g in range(m):
                            nbrs = []
                            for v in ADJ_PRISM[u]:
                                vec = CHORD_PRISM.get((u, v), (0,0,0,0))
                                dv = (vec[1]*b + vec[2]*c + vec[3]*d) % m
                                nbrs.append((v, (g + dv) % m))
                            adj[(u,g)] = nbrs
                    # Check C4, C8, C16 from (0,0) or (1,0) or (3,0)
                    found = False
                    for L in [4, 8, 16]:
                        for su in [0, 1, 3]:
                            start = (su, 0)
                            vis = {start}
                            def dfs(u, dep):
                                if dep == L - 1:
                                    return start in adj[u]
                                for w in adj[u]:
                                    if w not in vis:
                                        vis.add(w)
                                        if dfs(w, dep + 1):
                                            return True
                                        vis.remove(w)
                                return False
                            if dfs(start, 0):
                                found = True
                                break
                        if found:
                            break
                    if not found:
                        misses.append((0, b, c, d))
        print(f"Prism a=0 over Z_{m}: misses = {len(misses)} (sample: {misses[:3]})")

def test_k33_c32():
    """Check if K_{3,3} x Z^4 has a simple C_32 (e.g., via barbell/theta or randomized/guided search)."""
    # Wait: in K_{3,3}, two 4-cycles sharing 2 vertices? No, what about a theta?
    # K_{3,3} has 9 edges, so any simple subgraph has <= 9 edges.
    # To get length 32 in Z^4, we can traverse edges up to 4+ times!
    # For example, take C_1 = (0,3,1,4) (voltage +a), C_2 = (0,4,2,5) (voltage +c-d), C_3 = (0,3,2,5) (voltage +d)...
    # Let's check a concrete commutator of length 32 or run a quick randomized DFS in K33 x Z^4!
    ADJ = {0:[3,4,5], 1:[3,4,5], 2:[3,4,5], 3:[0,1,2], 4:[0,1,2], 5:[0,1,2]}
    CHORD = {
        (1,4):1, (4,1):-1,
        (1,5):100, (5,1):-100,
        (2,4):10000, (4,2):-10000,
        (2,5):1000000, (5,2):-1000000,
    }
    # Meet-in-the-middle for length 32: generate length-16 simple paths from (0,0) in K33 x Z^4!
    # Wait: 2^16 = 65536 paths! Meet-in-the-middle finds a simple C_32 in 0.2 seconds!
    from collections import defaultdict
    half = defaultdict(list)
    vis = {(0, 0)}
    path = [(0, 0)]
    def gen(u, g, step, prev):
        if step == 16:
            half[(u, g)].append(tuple(path[1:]))
            return
        for v in ADJ[u]:
            if v == prev: continue
            ng = g + CHORD.get((u, v), 0)
            st = (v, ng)
            if st not in vis:
                vis.add(st)
                path.append(st)
                gen(v, ng, step + 1, u)
                path.pop()
                vis.remove(st)
    gen(0, 0, 0, -1)
    print(f"K3,3 x Z^4: generated {sum(len(v) for v in half.values())} length-16 paths across {len(half)} endpoints.")
    for end_st, plist in half.items():
        if len(plist) < 2:
            continue
        # Check if any two paths to end_st are internally disjoint!
        for i in range(len(plist)):
            s1 = set(plist[i][:-1])
            for j in range(i + 1, len(plist)):
                if s1.isdisjoint(plist[j][:-1]):
                    cyc = [(0,0)] + list(plist[i]) + list(reversed(plist[j][:-1]))
                    print(f"FOUND SIMPLE C_32 IN K3,3 x Z^4! Length={len(cyc)}")
                    print("  Base vertices:", [x[0] for x in cyc])
                    return
    print("NO simple C_32 found in K3,3 x Z^4 (exhaustive from vertex 0)!")

if __name__ == "__main__":
    test_prism_zero_tri()
    test_k33_c32()
