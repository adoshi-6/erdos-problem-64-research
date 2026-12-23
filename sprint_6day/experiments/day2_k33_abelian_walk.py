#!/usr/bin/env python3
"""
Day 2 Experiment: Universal Abelian Voltage-Cover Walks on K_{3,3} (and Prism).
In K_{3,3} with bipartition {0,1,2} and {3,4,5}:
Spanning tree T: 0-3, 0-4, 0-5, 1-3, 2-3 (5 edges, voltage 0).
4 chords with arbitrary voltages (a, b, c, d) in ANY abelian group A:
  (1,4) -> a, (1,5) -> b, (2,4) -> c, (2,5) -> d.
(Reverse direction gets -voltage.)

We search for zero-homology (balanced) non-backtracking closed walks of length 16
in K_{3,3}, and check if a small finite set of {C4, C8, C16} walks covers 100% of
all voltage tuples (a,b,c,d) in Z_m^4 for m = 1..10 (and Z_p^4 for primes).
"""
from collections import defaultdict
import itertools

# K_{3,3} adjacency
ADJ = {
    0: [3, 4, 5],
    1: [3, 4, 5],
    2: [3, 4, 5],
    3: [0, 1, 2],
    4: [0, 1, 2],
    5: [0, 1, 2],
}

# Chord voltage index: 0->a, 1->b, 2->c, 3->d
CHORD_VEC = {
    (1, 4): (1, 0, 0, 0), (4, 1): (-1, 0, 0, 0),
    (1, 5): (0, 1, 0, 0), (5, 1): (0, -1, 0, 0),
    (2, 4): (0, 0, 1, 0), (4, 2): (0, 0, -1, 0),
    (2, 5): (0, 0, 0, 1), (5, 2): (0, 0, 0, -1),
}

def edge_vec(u, v):
    return CHORD_VEC.get((u, v), (0, 0, 0, 0))

def add_vec(v1, v2):
    return (v1[0]+v2[0], v1[1]+v2[1], v1[2]+v2[2], v1[3]+v2[3])

def sub_vec(v1, v2):
    return (v1[0]-v2[0], v1[1]-v2[1], v1[2]-v2[2], v1[3]-v2[3])

def find_all_c4_c8_conditions():
    """Find all simple C4 and C8 walks in K_{3,3} lift that close for some linear condition."""
    # First: C4 in K_{3,3} itself (closed simple 4-cycles in K_{3,3})
    c4_conds = set()
    for a in range(3):
        for b in range(a+1, 3):
            for x in range(3, 6):
                for y in range(x+1, 6):
                    w = [a, x, b, y]
                    vec = (0, 0, 0, 0)
                    for i in range(4):
                        vec = add_vec(vec, edge_vec(w[i], w[(i+1)%4]))
                    # canonical sign
                    for val in vec:
                        if val != 0:
                            if val < 0:
                                vec = tuple(-z for z in vec)
                            break
                    c4_conds.add((vec, tuple(w)))
    print(f"K3,3 base C4s: {len(c4_conds)}")
    for vec, w in sorted(c4_conds):
        print(f"  C4 {w}: voltage {vec} = 0")
    return c4_conds

def find_balanced_walks(length=16, start=0, max_found=5000):
    """DFS for non-backtracking closed walks of given length with net voltage (0,0,0,0)
    and no immediate sub-collision of length 2 or 4 with zero vector."""
    results = []
    # Also check walks of length 8 first!
    path = [start]
    vecs = [(0, 0, 0, 0)]

    def dfs(step, cur_v, cur_vec):
        if len(results) >= max_found:
            return
        rem = length - step
        # L1 bound on vector: each step changes at most 1 coordinate by 1
        if sum(abs(x) for x in cur_vec) > rem:
            return
        if step == length:
            if cur_v == start and cur_vec == (0, 0, 0, 0):
                # check non-backtracking across wrap-around
                if path[1] != path[-2]:
                    results.append((tuple(path[:-1]), tuple(vecs[:-1])))
            return
        prev = path[-2] if step >= 1 else -1
        for nxt in ADJ[cur_v]:
            if nxt == prev:
                continue
            nvec = add_vec(cur_vec, edge_vec(cur_v, nxt))
            # Prune exact trivial self-collision (same vertex AND identical symbolic vector)
            bad = False
            for j in range(step):
                if path[j] == nxt and vecs[j] == nvec:
                    if not (step + 1 == length and j == 0):
                        bad = True
                        break
            if bad:
                continue
            path.append(nxt)
            vecs.append(nvec)
            dfs(step + 1, nxt, nvec)
            path.pop()
            vecs.pop()

    dfs(0, start, (0, 0, 0, 0))
    return results

def walk_collision_forms(walk, vecs):
    """Return the set of non-zero linear forms that cause a prefix collision."""
    L = len(walk)
    forms = set()
    for i in range(L):
        for j in range(i+1, L):
            if walk[i] == walk[j]:
                diff = sub_vec(vecs[j], vecs[i])
                if diff == (0, 0, 0, 0):
                    return None  # always collides!
                for val in diff:
                    if val != 0:
                        if val < 0:
                            diff = tuple(-z for z in diff)
                        break
                forms.add(diff)
    return forms

def eval_form(form, vals, m):
    return (form[0]*vals[0] + form[1]*vals[1] + form[2]*vals[2] + form[3]*vals[3]) % m

def main():
    c4_conds = find_all_c4_c8_conditions()
    c4_forms = [vec for vec, _ in c4_conds]

    print("\nSearching balanced non-backtracking 8-walks in K_{3,3}...")
    w8 = find_balanced_walks(length=8, start=0, max_found=2000)
    print(f"Found {len(w8)} balanced 8-walks.")
    good8 = []
    for w, vs in w8:
        fs = walk_collision_forms(w, vs)
        if fs is not None:
            good8.append((len(fs), fs, w))
    good8.sort(key=lambda x: x[0])
    print(f"Non-trivial balanced 8-walks: {len(good8)}")
    for k, fs, w in good8[:5]:
        print(f"  8-walk {w}: {k} collision forms: {sorted(fs)}")

    # Check if ANY balanced 8-walk is already universal modulo C4!
    # Wait: in K3,3, a C4 has forms: a, b, c, d, a-b, c-d, a-c, b-d, a-b-c+d (9 C4s in K3,3!)
    c4_set = set(c4_forms)
    print(f"\nUnique C4 forms ({len(c4_set)}): {sorted(c4_set)}")
    for k, fs, w in good8:
        extra = fs - c4_set
        if not extra:
            print(f"  JACKPOT 8-WALK! {w} ONLY collides on C4 forms: {sorted(fs)}")
            break

    # Also check ALL simple 8-cycles in the lift with NON-zero net voltage (e.g., 2*v = 0)
    # Wait: first check if balanced 8-walks + C4s already cover Z_m^4!
    unique_w8 = {}
    for k, fs, w in good8:
        key = frozenset(fs)
        if key not in unique_w8:
            unique_w8[key] = w
    print(f"Distinct collision-form sets among balanced 8-walks: {len(unique_w8)}")

    for m in [5, 7, 11]:
        uncovered = 0
        sample = None
        for vals in itertools.product(range(m), repeat=4):
            # check C4
            hit = False
            for f in c4_set:
                if eval_form(f, vals, m) == 0:
                    hit = True
                    break
            if hit:
                continue
            # check balanced 8-walks
            for fs in unique_w8:
                if all(eval_form(f, vals, m) != 0 for f in fs):
                    hit = True
                    break
            if not hit:
                uncovered += 1
                if sample is None:
                    sample = vals
        print(f"  Z_{m}^4: C4 + balanced-8-walks uncovered = {uncovered} (sample: {sample})")

    if uncovered > 0:
        print("\nSearching balanced 16-walks in K_{3,3}...")
        w16 = find_balanced_walks(length=16, start=0, max_found=5000)
        print(f"Found {len(w16)} balanced 16-walks (capped at 5000).")
        good16 = []
        for w, vs in w16:
            fs = walk_collision_forms(w, vs)
            if fs is not None:
                extra = fs - c4_set
                good16.append((len(extra), len(fs), fs, w))
        good16.sort(key=lambda x: (x[0], x[1]))
        for ek, k, fs, w in good16[:10]:
            print(f"  16-walk {w}: {ek} extra forms ({k} total), extra={sorted(fs - c4_set)}")

if __name__ == "__main__":
    main()
