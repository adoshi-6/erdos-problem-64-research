from pysat.solvers import Cadical153

def test_acl_ham_pstar(n, max_cegar=600):
    """
    Track 2A (Hamiltonian P*):
    P* = (0, 1, ..., n-1), terminals u=0, v=n-1.
    Every internal vertex 1..n-2 has deg 3 (so 1 chord incident to it);
    terminals 0 and n-1 have deg 2 (so 1 chord incident to each!).
    Thus the chords form a PERFECT MATCHING on {0..n-1} using non-P*-edges (and not (0, n-1))!
    Forbid:
      1. Internal C4, C8, C16 (any cycle of length 4, 8, 16 in H = P* + M)
      2. Mersenne u-v paths of length 3, 7, 15, 31 in H = P* + M
    Run CEGAR with CaDiCaL153. If UNSAT, report exact CEGAR rounds and clause breakdown!
    """
    vid = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            vid[(i, j)] = nxt
            nxt += 1

    s = Cadical153()
    # Exact matching on 0..n-1
    for i in range(n):
        inc = [vid[(min(i, j), max(i, j))] for j in range(n) if (min(i, j), max(i, j)) in vid]
        s.add_clause(inc)
        for a in range(len(inc)):
            for b in range(a + 1, len(inc)):
                s.add_clause([-inc[a], -inc[b]])

    # Upfront: forbid 1-chord C4 (span 3), 1-chord C8 (span 7), 1-chord C16 (span 15)
    # AND forbid 1-chord Mersenne u-v paths: n - 1 - span + 1 in {3, 7, 15, 31} => span in {n-3, n-7, n-15, n-31}
    forb_spans = {3, 7, 15} | {n - m for m in (3, 7, 15, 31) if n - m >= 2}
    for (i, j), v in vid.items():
        if (j - i) in forb_spans:
            s.add_clause([-v])

    pows = {4, 8, 16}
    mers = {3, 7, 15, 31}
    cegar = 0
    block_reasons = {"C4": 0, "C8": 0, "C16": 0, "M3": 0, "M7": 0, "M15": 0}

    while s.solve():
        model = set(l for l in s.get_model() if l > 0)
        M = [e for e, v in vid.items() if v in model]
        adj = [[] for _ in range(n)]
        for i in range(n - 1):
            adj[i].append(i + 1); adj[i + 1].append(i)
        for a, b in M:
            adj[a].append(b); adj[b].append(a)
        M_set = set(M)

        # Find shortest violating cycle (C4, C8, C16) or Mersenne u-v path (3, 7, 15)
        bad_chords = None
        bad_type = None

        # Check C4, C8, C16 first (shortest first -> tightest blocking clause!)
        for target in (4, 8, 16):
            if target > n: continue
            for s0 in range(n):
                st = [(s0, -1, 1 << s0, [s0])]
                while st and bad_chords is None:
                    u, prev, mk, path = st.pop()
                    d = len(path)
                    if d == target:
                        if s0 in adj[u] and prev != s0:
                            used = []
                            for k in range(d):
                                a, b = path[k], path[(k + 1) % d]
                                e = (min(a, b), max(a, b))
                                if e in M_set: used.append(e)
                            bad_chords = used
                            bad_type = f"C{target}"
                        continue
                    for w in adj[u]:
                        if w > s0 and not (mk & (1 << w)):
                            st.append((w, u, mk | (1 << w), path + [w]))
                if bad_chords: break
            if bad_chords: break

        # Check Mersenne u-v paths {3, 7, 15}
        if bad_chords is None:
            for target in (3, 7, 15):
                if target >= n: continue
                st = [(0, 1 << 0, [0])]
                while st and bad_chords is None:
                    u, mk, path = st.pop()
                    d = len(path) - 1
                    if d == target - 1:
                        if (n - 1) in adj[u]:
                            full = path + [n - 1]
                            used = []
                            for k in range(len(full) - 1):
                                a, b = full[k], full[k + 1]
                                e = (min(a, b), max(a, b))
                                if e in M_set: used.append(e)
                            bad_chords = used
                            bad_type = f"M{target}"
                        continue
                    for w in adj[u]:
                        if w != n - 1 and not (mk & (1 << w)):
                            st.append((w, mk | (1 << w), path + [w]))
                if bad_chords: break

        if bad_chords is None:
            print(f"[Ham P*] n={n:2d}: SAT! Found {{C4,C8,C16}}-free & Mersenne-free 2-att graph! M={M}")
            s.delete()
            return True

        cegar += 1
        block_reasons[bad_type] += 1
        s.add_clause([-vid[e] for e in bad_chords])
        if cegar >= max_cegar:
            print(f"[Ham P*] n={n:2d}: TIMEOUT at {cegar} CEGAR rounds, blocks={block_reasons}")
            s.delete()
            return None

    print(f"[Ham P*] n={n:2d}: UNSAT in {cegar} CEGAR rounds! blocks={block_reasons}")
    s.delete()
    return False

for n in [10, 12, 14, 16, 18]:
    test_acl_ham_pstar(n, max_cegar=800)
