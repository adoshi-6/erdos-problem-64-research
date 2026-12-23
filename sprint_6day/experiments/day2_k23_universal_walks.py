#!/usr/bin/env python3
"""
Find a minimal finite set of universal walks (of lengths 4, 8, 16, 32) on K_{2,3} x_{(x,y)} A
that covers 100% of all (x, y) in ANY abelian group A (finite or infinite)!
In the contracted 3-regular bipartite multigraph Bip(A; {0, x, y}):
  Vertex (0, g) --(e in {0,1,2})--> (1, g + v_e) where v_0 = 0, v_1 = x, v_2 = y.
  A cycle of length 2*k in Bip corresponds to a cycle of length 4*k in K_{2,3} x A.
  k = 1 -> C4 (3 parallel-edge cycles: x=0, y=0, x-y=0)
  k = 2 -> C8 (net voltage = 0 mod A, e.g., 2x=0, 2y=0, 2(x-y)=0, x+y=0, 2x-y=0, x-2y=0)
  k = 4 -> C16
  k = 8 -> C32 (universal zero-homology cycle in the hexagonal lattice!)
"""
from collections import defaultdict

# Symbolic vector (a, b) represents a*x + b*y
VECS = [(0, 0), (1, 0), (0, 1)]

def canon(v):
    if v[0] < 0 or (v[0] == 0 and v[1] < 0):
        return (-v[0], -v[1])
    return v

def find_all_cycles_in_bip(k):
    """Find all closed non-backtracking walks of length 2k in Bip starting at (0, (0,0)).
    Returns dict: net_vec -> list of (walk_edges, collision_forms).
    walk_edges is tuple of 2k edge labels in {0,1,2}.
    """
    # Step 2i: from (0, g) choose s in {0,1,2} -> (1, g + VECS[s])
    # Step 2i+1: from (1, g1) choose t != s -> (0, g1 - VECS[t])
    results = defaultdict(list)

    def dfs(step, g0, last_t, edges, pts0, pts1):
        if step == k:
            # Must avoid backtracking at wrap-around: last_t != edges[0]
            if last_t == edges[0]:
                return
            net = g0
            # Check no trivial symbolic self-collision among pts0[:-1] and pts1
            # pts0 has k+1 entries (last is net), pts1 has k entries
            # If net == (0,0), it's a zero-homology walk!
            # Collision forms: any diff between two pts0[i], pts0[j] (0<=i<j<k) or pts1[i], pts1[j] (0<=i<j<k)
            cforms = set()
            for i in range(k):
                for j in range(i + 1, k):
                    d0 = (pts0[j][0] - pts0[i][0], pts0[j][1] - pts0[i][1])
                    if d0 == (0, 0):
                        return
                    cforms.add(canon(d0))
                    d1 = (pts1[j][0] - pts1[i][0], pts1[j][1] - pts1[i][1])
                    if d1 == (0, 0):
                        return
                    cforms.add(canon(d1))
            results[canon(net)].append((tuple(edges), frozenset(cforms)))
            return

        for s in range(3):
            if step > 0 and s == last_t:
                continue
            g1 = (g0[0] + VECS[s][0], g0[1] + VECS[s][1])
            if g1 in pts1:
                continue
            pts1.append(g1)
            edges.append(s)
            for t in range(3):
                if t == s:
                    continue
                ng0 = (g1[0] - VECS[t][0], g1[1] - VECS[t][1])
                if step + 1 < k and ng0 in pts0:
                    continue
                pts0.append(ng0)
                edges.append(t)
                dfs(step + 1, ng0, t, edges, pts0, pts1)
                edges.pop()
                pts0.pop()
            edges.pop()
            pts1.pop()

    dfs(0, (0, 0), -1, [], [(0, 0)], [])
    return results

def main():
    print("Enumerating k=2 (C8) walks...")
    r8 = find_all_cycles_in_bip(2)
    print(f"k=2 (C8) net vectors ({len(r8)}): {sorted(r8.keys())}")
    for nv in sorted(r8.keys()):
        best = min(r8[nv], key=lambda x: len(x[1]))
        print(f"  C8 net={nv}: walk={best[0]}, avoids={sorted(best[1])}")

    print("\nEnumerating k=4 (C16) walks...")
    r16 = find_all_cycles_in_bip(4)
    print(f"k=4 (C16) net vectors ({len(r16)}): {sorted(r16.keys())}")

    print("\nFinding ONE balanced k=8 (C32) walk with minimal collision forms...")
    # Find zero-homology k=8 walks using meet-in-the-middle!
    # Actually let's just check our known C32 from K3,3 x Z^4:
    # Base vertices: [0, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 5, 1, 3, 0, 5, 1, 3, 0, 4, 1, 5, 0, 4, 1, 3, 0, 4, 1, 5]
    # Map middle vertices 3->0, 4->1, 5->2:
    base = [0, 3, 1, 4, 0, 3, 1, 4, 0, 3, 1, 4, 0, 5, 1, 3, 0, 5, 1, 3, 0, 4, 1, 5, 0, 4, 1, 3, 0, 4, 1, 5]
    edges32 = [base[2*i + 1] - 3 for i in range(16)]
    print("Known C32 edge sequence:", edges32)
    # Compute pts0, pts1 and collision forms for edges32
    g0 = (0, 0)
    pts0 = [(0, 0)]
    pts1 = []
    for i in range(8):
        s = edges32[2*i]
        t = edges32[2*i + 1]
        g1 = (g0[0] + VECS[s][0], g0[1] + VECS[s][1])
        pts1.append(g1)
        g0 = (g1[0] - VECS[t][0], g1[1] - VECS[t][1])
        pts0.append(g0)
    print("Net vector of C32:", g0)
    cforms32 = set()
    for i in range(8):
        for j in range(i + 1, 8):
            cforms32.add(canon((pts0[j][0] - pts0[i][0], pts0[j][1] - pts0[i][1])))
            cforms32.add(canon((pts1[j][0] - pts1[i][0], pts1[j][1] - pts1[i][1])))
    print(f"C32 collision forms ({len(cforms32)}): {sorted(cforms32)}")

    # Check if EVERY collision form of C32 is already in C4 U C8 U C16 net vectors!
    c4_nets = {(1, 0), (0, 1), (1, -1)}
    c8_nets = set(r8.keys())
    c16_nets = set(r16.keys())
    uncov = cforms32 - c4_nets - c8_nets - c16_nets
    print(f"C32 collision forms NOT in C4 U C8 U C16 net vectors: {sorted(uncov)}")
    for cf in sorted(cforms32):
        where = "C4" if cf in c4_nets else ("C8" if cf in c8_nets else ("C16" if cf in c16_nets else "NONE!"))
        print(f"  form {cf}: covered by {where}")

if __name__ == "__main__":
    main()
