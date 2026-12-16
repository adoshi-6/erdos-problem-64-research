#!/usr/bin/env python3
"""
Hostile SAT test of the 1-chord & 2-chord Cycle-Forcing Conjecture on a
Hamiltonian cycle C* of length n (a perfect matching of n/2 chords on C_n):

Can a perfect matching of chords on C_n (n = 14, 18, 20, 22, 24, 26, 28, 30)
avoid ALL 1-chord and 2-chord cycles of length in {4, 8, 16, 32}?
(Pure chord-diagram test: ZERO 3-chord cycles checked! If UNSAT, then 1- and
2-chord cycles ALONE prove Erdos-Gyarfas for all Hamiltonian cubic graphs!)
"""
import time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

POW2 = {4, 8, 16, 32, 64}


def test_cstar_2chord_only(n, timeout=15.0):
    t0 = time.time()
    # Chord variables (i, j) with 0 <= i < j < n, non-adjacent on C_n
    cvar = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            # Check 1-chord cycles: (j - i) + 1 and n - (j - i) + 1
            d = j - i
            if (d + 1) in POW2 or (n - d + 1) in POW2:
                continue  # Immediately forbidden by 1-chord!
            cvar[(i, j)] = nxt
            nxt += 1

    clauses = []
    # Every vertex on C_n has degree exactly 1 in the chord matching
    for i in range(n):
        inc = [v for (a, b), v in cvar.items() if a == i or b == i]
        if not inc:
            return "UNSAT_1CHORD", 0, time.time() - t0, None
        clauses.append(inc)
        enc = CardEnc.atmost(lits=inc, bound=1, top_id=nxt - 1, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nxt = max(nxt, enc.nv + 1)

    # Explicitly forbid ALL 2-chord power-of-2 cycles!
    chords = list(cvar.keys())
    for idx1 in range(len(chords)):
        a, b = chords[idx1]
        v1 = cvar[(a, b)]
        for idx2 in range(idx1 + 1, len(chords)):
            c, d = chords[idx2]
            if a == c or a == d or b == c or b == d:
                continue
            # Sort endpoints on C_n (a < c is guaranteed or swap)
            if a > c:
                a1, b1, c1, d1 = c, d, a, b
            else:
                a1, b1, c1, d1 = a, b, c, d
            bad = False
            if a1 < c1 < b1 < d1:
                # Crossing chords: arcs x1=c1-a1, x2=b1-c1, x3=d1-b1, x4=n-(d1-a1)
                x1 = c1 - a1
                x2 = b1 - c1
                x3 = d1 - b1
                x4 = n - (d1 - a1)
                if (x1 + x3 + 2) in POW2 or (x2 + x4 + 2) in POW2:
                    bad = True
            elif a1 < b1 < c1 < d1:
                # Non-crossing parallel: arcs y2=c1-b1, y4=n-(d1-a1)
                y2 = c1 - b1
                y4 = n - (d1 - a1)
                if (y2 + y4 + 2) in POW2:
                    bad = True
            elif a1 < c1 < d1 < b1:
                # Nested non-crossing: arcs z1=c1-a1, z3=b1-d1
                z1 = c1 - a1
                z3 = b1 - d1
                if (z1 + z3 + 2) in POW2:
                    bad = True
            if bad:
                clauses.append([-v1, -cvar[(c, d)]])

    solver = Cadical195(bootstrap_with=clauses)
    res = solver.solve()
    dt = time.time() - t0
    if res:
        model = set(l for l in solver.get_model() if l > 0)
        chosen = [ch for ch, v in cvar.items() if v in model]
        solver.delete()
        return "SAT", len(clauses), dt, chosen
    else:
        solver.delete()
        return "UNSAT", len(clauses), dt, None


if __name__ == "__main__":
    print("=== Pure 1-chord + 2-chord Power-of-2 Avoidance on Hamiltonian C_n ===")
    for n in [10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36]:
        status, ncl, dt, ch = test_cstar_2chord_only(n)
        print(f"n={n:2d}: {status:12s} (clauses={ncl:6d}, {dt:.3f}s) {ch[:5] if ch else ''}", flush=True)
