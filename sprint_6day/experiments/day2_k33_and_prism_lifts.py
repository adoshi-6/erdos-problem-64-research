#!/usr/bin/env python3
"""
Inspect exact C4/C8/C16 cycles in abelian voltage lifts of K_{3,3} and Prism (C3 x K2),
and check whether balanced (zero-homology) 16-walks exist in K_{3,3} (with bug check!)
and in Prism.
"""
import itertools

# K_{3,3}
ADJ_K33 = {0:[3,4,5], 1:[3,4,5], 2:[3,4,5], 3:[0,1,2], 4:[0,1,2], 5:[0,1,2]}
CHORD_K33 = {
    (1,4):(1,0,0,0), (4,1):(-1,0,0,0),
    (1,5):(0,1,0,0), (5,1):(0,-1,0,0),
    (2,4):(0,0,1,0), (4,2):(0,0,-1,0),
    (2,5):(0,0,0,1), (5,2):(0,0,0,-1),
}

def ev(chord_map, u, v, vals, m):
    vec = chord_map.get((u, v), (0,0,0,0))
    s = sum(vec[i]*vals[i] for i in range(len(vals)))
    return s % m

def find_cycle(n_base, adj_base, chord_map, vals, m, k):
    adj = {}
    for u in range(n_base):
        for g in range(m):
            adj[(u,g)] = [(v, (g + ev(chord_map, u, v, vals, m)) % m) for v in adj_base[u]]
    for start_u in range(n_base):
        start = (start_u, 0)
        vis = {start}
        path = [start]
        def dfs(u, d):
            if d == k - 1:
                if start in adj[u]:
                    return True
                return False
            for w in adj[u]:
                if w not in vis:
                    vis.add(w)
                    path.append(w)
                    if dfs(w, d + 1):
                        return True
                    path.pop()
                    vis.remove(w)
            return False
        if dfs(start, 0):
            # compute symbolic homology vector in Z^4
            hvec = [0]*len(vals)
            for i in range(k):
                u = path[i][0]
                v = path[(i+1)%k][0]
                cv = chord_map.get((u, v), (0,)*len(vals))
                for t in range(len(vals)):
                    hvec[t] += cv[t]
            return [p[0] for p in path], tuple(hvec)
    return None

def main():
    print("=== K_{3,3} lift (1, 2, 2, 1) and generic (1, 3, 7, 17) ===")
    for m, vals in [(5, (1,2,2,1)), (7, (1,2,2,1)), (11, (1,2,2,1)), (13, (1,2,2,1)),
                    (101, (1,3,7,17)), (101, (1,5,19,43))]:
        c4 = find_cycle(6, ADJ_K33, CHORD_K33, vals, m, 4)
        c8 = find_cycle(6, ADJ_K33, CHORD_K33, vals, m, 8)
        c16 = find_cycle(6, ADJ_K33, CHORD_K33, vals, m, 16)
        print(f"Z_{m} {vals}:")
        print(f"  C4:  {c4}")
        print(f"  C8:  {c8}")
        print(f"  C16: {c16}")

    # Now check Prism = C3 x K2: vertices 0,1,2 (top tri), 3,4,5 (bot tri)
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
    print("\n=== Prism (C3 x K2) generic lifts ===")
    for m, vals in [(101, (1,3,7,17)), (101, (1,5,19,43)), (101, (2,11,29,53))]:
        c4 = find_cycle(6, ADJ_PRISM, CHORD_PRISM, vals, m, 4)
        c8 = find_cycle(6, ADJ_PRISM, CHORD_PRISM, vals, m, 8)
        c16 = find_cycle(6, ADJ_PRISM, CHORD_PRISM, vals, m, 16)
        print(f"Prism Z_{m} {vals}:")
        print(f"  C4:  {c4}")
        print(f"  C8:  {c8}")
        print(f"  C16: {c16}")

    # Also check Petersen (10 vertices, 15 edges, 6 chords) generic lift!
    ADJ_PET = {
        0:[1,4,5], 1:[0,2,6], 2:[1,3,7], 3:[2,4,8], 4:[3,0,9],
        5:[0,7,8], 6:[1,8,9], 7:[2,9,5], 8:[3,5,6], 9:[4,6,7],
    }
    # Spanning tree: 0-1-2-3-4, 0-5, 1-6, 2-7, 3-8, 4-9 (9 edges)
    # 6 chords: (4,0), (5,7), (5,8), (6,8), (6,9), (7,9)
    chords_p = [(4,0), (5,7), (5,8), (6,8), (6,9), (7,9)]
    CHORD_PET = {}
    for idx, (u, v) in enumerate(chords_p):
        vec = [0]*6
        vec[idx] = 1
        CHORD_PET[(u, v)] = tuple(vec)
        vec[idx] = -1
        CHORD_PET[(v, u)] = tuple(vec)
    print("\n=== Petersen generic lift over Z_101 (independent voltages!) ===")
    vals_pet = (1, 3, 7, 17, 37, 73)
    for k in [4, 8, 16]:
        ck = find_cycle(10, ADJ_PET, CHORD_PET, vals_pet, 101, k)
        print(f"  Petersen Z_101 {vals_pet} C{k}: {ck}")

if __name__ == "__main__":
    main()
