#!/usr/bin/env python3
"""
Test whether a C4-free perfect matching M on P* = (0, 1, ..., n-1)
(representing a Hamiltonian u-v path in a C4-free 2-attachment cubic graph H = K - uv)
can avoid ALL 2-chord u-v paths of length L-2 (where L = n-1).

Forbidden C4 patterns in M:
  - No span 1: (i, i+1)
  - No edge (0, n-1) (that's the deleted edge uv)
  - No span 3: (i, i+3)
  - No parallel/anti-parallel unit pairs: (i,j) & (i+1,j+1), or (i,j+1) & (i+1,j)

2-chord u-v paths of length L-2:
  (A) Two disjoint span-2 chords: (i, i+2) and (j, j+2) with i+2 <= j
      (Wait: if j = i+2, they share vertex i+2, impossible since M is a matching! So i+3 <= j.)
  (B) Two crossing chords (a, c) and (b, d) with a < b < c < d and (b-a) + (d-c) == 4:
      u -> a -> c -> c-1 -> ... -> b -> d -> v has length L - (b-a) - (d-c) + 2 = L - 2!
"""
import sys
from pysat.solvers import Cadical195

def test_n(n, require_3conn=False, forbid_2chord_L2=True, forbid_2chord_L1=False):
    # Variables for pairs (i, j) with 0 <= i < j < n, j - i >= 2, j - i != 3, (i,j) != (0, n-1)
    pairs = []
    idx = {}
    for i in range(n):
        for j in range(i + 2, n):
            if j - i == 3:
                continue
            if i == 0 and j == n - 1:
                continue
            idx[(i, j)] = len(pairs) + 1
            pairs.append((i, j))

    s = Cadical195()
    # Perfect matching: each vertex has exactly 1 incident chord
    for v in range(n):
        inc = [idx[(min(v, u), max(v, u))] for u in range(n) if (min(v, u), max(v, u)) in idx]
        s.add_clause(inc)
        for a in range(len(inc)):
            for b in range(a + 1, len(inc)):
                s.add_clause([-inc[a], -inc[b]])

    # C4-free: no (i, j) & (i+1, j+1), no (i, j+1) & (i+1, j)
    for (i, j), v1 in idx.items():
        if (i + 1, j + 1) in idx:
            s.add_clause([-v1, -idx[(i + 1, j + 1)]])
        if (i + 1, j - 1) in idx:
            s.add_clause([-v1, -idx[(i + 1, j - 1)]])

    if forbid_2chord_L2:
        # (A) Two span-2 chords
        sp2 = [idx[(i, i + 2)] for i in range(n - 2) if (i, i + 2) in idx]
        for a in range(len(sp2)):
            for b in range(a + 1, len(sp2)):
                s.add_clause([-sp2[a], -sp2[b]])
        # (B) Crossing chords (a, c) and (b, d) with a < b < c < d and (b-a)+(d-c) == 4
        for (a, c), v1 in idx.items():
            for d1 in (1, 2, 3):
                d2 = 4 - d1
                b = a + d1
                d = c + d2
                if b < c and d < n and (b, d) in idx:
                    s.add_clause([-v1, -idx[(b, d)]])

    if forbid_2chord_L1:
        # 1-chord span 2 gives L-1!
        for i in range(n - 2):
            if (i, i + 2) in idx:
                s.add_clause([-idx[(i, i + 2)]])
        # Crossing chords with (b-a)+(d-c) == 3 give L-1!
        for (a, c), v1 in idx.items():
            for d1 in (1, 2):
                d2 = 3 - d1
                b = a + d1
                d = c + d2
                if b < c and d < n and (b, d) in idx:
                    s.add_clause([-v1, -idx[(b, d)]])

    sat = s.solve()
    model = None
    if sat:
        m = set(x for x in s.get_model() if x > 0)
        model = [pairs[x - 1] for x in m]
    s.delete()
    return sat, model

if __name__ == "__main__":
    for n in [10, 12, 14, 16, 18, 20]:
        sat, mod = test_n(n, forbid_2chord_L2=True)
        print(f"n={n:2d} (avoid 2-chord L-2): {'SAT' if sat else 'UNSAT'}", mod if sat else "")
    print("---")
    for n in [10, 12, 14, 16, 18, 20]:
        sat, mod = test_n(n, forbid_2chord_L2=False, forbid_2chord_L1=True)
        print(f"n={n:2d} (avoid 1/2-chord L-1): {'SAT' if sat else 'UNSAT'}", mod if sat else "")
