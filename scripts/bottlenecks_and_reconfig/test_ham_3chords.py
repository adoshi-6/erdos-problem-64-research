from pysat.solvers import Cadical153

def test_ham_k_chords(n, max_k=3):
    """
    Variables: x[i][j] (0 <= i < j < n, non-adjacent on H=(0..n-1)) = chord (i,j) present.
    Constraints:
    1. Perfect matching on {0..n-1} using non-H-edges (so G = H + M is cubic!).
    2. No 1-chord C_{2^r} (r >= 2).
    3. No 2-chord C_{2^r}.
    4. If max_k >= 3: no 3-chord C_{2^r}!
    """
    pows = {4, 8, 16, 32, 64}
    vid = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            vid[(i, j)] = nxt
            nxt += 1

    s = Cadical153()
    # 1. Exact matching: every vertex i has exactly 1 incident chord
    for i in range(n):
        inc = [vid[(min(i, j), max(i, j))] for j in range(n) if (min(i, j), max(i, j)) in vid]
        s.add_clause(inc)
        for a in range(len(inc)):
            for b in range(a + 1, len(inc)):
                s.add_clause([-inc[a], -inc[b]])

    # 2. Forbid 1-chord C_{2^r}
    for (i, j), v in vid.items():
        if (j - i + 1) in pows or (n - (j - i) + 1) in pows:
            s.add_clause([-v])

    # 3. Forbid 2-chord C_{2^r}
    chords = list(vid.keys())
    nc = len(chords)
    for a in range(nc):
        i1, j1 = chords[a]
        v1 = vid[(i1, j1)]
        for b in range(a + 1, nc):
            i2, j2 = chords[b]
            if i1 == i2 or i1 == j2 or j1 == i2 or j1 == j2:
                continue
            v2 = vid[(i2, j2)]
            # Order so x1 < x2
            if i1 < i2:
                x1, y1, x2, y2 = i1, j1, i2, j2
            else:
                x1, y1, x2, y2 = i2, j2, i1, j1
            bad = False
            if y1 < x2:
                if (x2 - y1) + (n - y2 + x1) + 2 in pows: bad = True
            elif y2 < y1:
                if (x2 - x1) + (y1 - y2) + 2 in pows: bad = True
            else:
                if (x2 - x1) + (y2 - y1) + 2 in pows or (y1 - x2) + (n - y2 + x1) + 2 in pows:
                    bad = True
            if bad:
                s.add_clause([-v1, -v2])

    # 4. If max_k >= 3: lazily forbid 3-chord C_{2^r} via CEGAR loop!
    #    (Much faster than enumerating O(n^6) triples upfront!)
    cegar_iters = 0
    while True:
        if not s.solve():
            print(f"n={n:2d}, max_k={max_k}: UNSAT (after {cegar_iters} CEGAR rounds)")
            s.delete()
            return False
        model = set(l for l in s.get_model() if l > 0)
        M = [e for e, v in vid.items() if v in model]
        if max_k < 3:
            print(f"n={n:2d}, max_k={max_k}: SAT (|M|={len(M)})")
            s.delete()
            return True
        # Check all 3-chord cycles in H + M!
        # Build graph H + M and check all combinations of 3 chords:
        # 3 chords split H into 6 arcs; there are 8 ways to pick 3 non-adjacent arcs (actually 2^(3) = 8 choices of which 3 arcs to use, wait: 6 vertices -> each vertex has 1 chord, so a 3-chord cycle uses 3 chords + 3 disjoint arcs pairing the 6 endpoints into a single cycle!)
        # For 6 sorted endpoints p0 < p1 < p2 < p3 < p4 < p5 on H:
        # The 6 arcs are A0=(p0,p1), A1=(p1,p2), A2=(p2,p3), A3=(p3,p4), A4=(p4,p5), A5=(p5,p0).
        # Every valid 3-chord simple cycle uses EITHER {A0, A2, A4} OR {A1, A3, A5} (the 2 perfect matchings of the 6-cycle of arcs!),
        # and forms a SINGLE cycle iff the 3 chords + the 3 chosen arcs form a single 6-cycle on {p0..p5}!
        found_bad = []
        nm = len(M)
        for a in range(nm):
            e1 = M[a]
            for b in range(a + 1, nm):
                e2 = M[b]
                for c in range(b + 1, nm):
                    e3 = M[c]
                    pts = sorted([e1[0], e1[1], e2[0], e2[1], e3[0], e3[1]])
                    idx_of = {p: k for k, p in enumerate(pts)}
                    ch_pairs = [(idx_of[u], idx_of[v]) for (u, v) in (e1, e2, e3)]
                    arc_lens = [(pts[(k + 1) % 6] - pts[k]) % n for k in range(6)]
                    for start_parity in (0, 1):
                        # Arcs are (0,1),(2,3),(4,5) or (1,2),(3,4),(5,0)
                        arc_pairs = [(k, (k + 1) % 6) for k in range(start_parity, 6, 2)]
                        # Check if ch_pairs + arc_pairs is a single 6-cycle!
                        adj6 = [[] for _ in range(6)]
                        for u, v in ch_pairs + arc_pairs:
                            adj6[u].append(v); adj6[v].append(u)
                        # Walk from 0
                        vis6 = {0}
                        curr, prev = adj6[0][0], 0
                        while curr not in vis6:
                            vis6.add(curr)
                            nxt6 = adj6[curr][0] if adj6[curr][0] != prev else adj6[curr][1]
                            prev, curr = curr, nxt6
                        if len(vis6) == 6:
                            L = sum(arc_lens[k] for k in range(start_parity, 6, 2)) + 3
                            if L in pows:
                                found_bad.append((e1, e2, e3))
                                break
        if not found_bad:
            print(f"n={n:2d}, max_k={max_k}: SAT! ZERO 1,2,3-chord P2 cycles (after {cegar_iters} CEGAR rounds), M={M[:6]}...")
            s.delete()
            return True
        cegar_iters += 1
        for e1, e2, e3 in found_bad:
            s.add_clause([-vid[e1], -vid[e2], -vid[e3]])
        if cegar_iters > 400:
            print(f"n={n:2d}, max_k={max_k}: TIMEOUT at {cegar_iters} CEGAR rounds")
            s.delete()
            return None

for n in [12, 14, 16, 18, 20, 22, 24]:
    test_ham_k_chords(n, max_k=3)
