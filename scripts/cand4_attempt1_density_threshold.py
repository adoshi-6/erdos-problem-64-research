#!/usr/bin/env python3
"""
Candidate 4, Attempt 1:
Find the exact weakest odd-density threshold alpha in (0, 1] such that
two 2-attachment spectra S1, S2 (with L_i - 2 in S_i, Delta_i = L_i - 2*a_i - 1 >= 1,
and odd density >= alpha in [L_i/2, L_i]) MUST have a power of 2 in S1 + S2 + 2.

Tests both:
  - General (allowing any even/odd elements in S_i)
  - With S_i avoiding powers-of-2 minus 1? No, in a 2-edge-cut G = H1 +_2 H2, u_i v_i is NOT an edge of G,
    so S_i does NOT need to avoid 2^r - 1!
"""
import math
from z3 import *

def check_threshold(alpha, require_delta1=True, require_L2=True, max_L=28):
    # Sweep pairs (L1, L2) with L1 <= L2, L1 in [10..20], L2 in [L1..max_L]
    # Actually, let Z3 pick L1, L2? Easier & faster: sweep fixed (L1, L2) or test a representative grid!
    pows = [4, 8, 16, 32, 64, 128]
    sat_models = []
    tested = 0
    for L1 in range(10, 21):
        for L2 in range(L1, 25):
            # Only test (L1, L2) where L1 + L2 + 2 is NOT a power of 2 (if L1+L2+2 is a pow2, trivial!)
            if (L1 + L2 + 2) in pows:
                continue
            tested += 1
            s = Solver()
            x1 = [Bool(f"x1_{k}") for k in range(L1 + 1)]
            x2 = [Bool(f"x2_{k}") for k in range(L2 + 1)]
            # Must contain L_i and L_i - 2
            s.add(x1[L1], x2[L2])
            if require_L2:
                s.add(x1[L1 - 2], x2[L2 - 2])
            # No lengths < 3
            for k in range(3):
                s.add(Not(x1[k]), Not(x2[k]))
            # Delta_i = L_i - 2*a_i - 1 >= 1  <=>  a_i <= (L_i - 2) // 2
            if require_delta1:
                max_a1 = (L1 - 2) // 2
                max_a2 = (L2 - 2) // 2
                s.add(Or([x1[k] for k in range(3, max_a1 + 1)]))
                s.add(Or([x2[k] for k in range(3, max_a2 + 1)]))

            # Odd density >= alpha in [L_i/2, L_i] (closed interval: k >= ceil(L_i/2))
            odds1 = [k for k in range((L1 + 1) // 2, L1 + 1) if k % 2 == 1]
            odds2 = [k for k in range((L2 + 1) // 2, L2 + 1) if k % 2 == 1]
            need1 = math.ceil(alpha * len(odds1))
            need2 = math.ceil(alpha * len(odds2))
            s.add(Sum([If(x1[k], 1, 0) for k in odds1]) >= need1)
            s.add(Sum([If(x2[k], 1, 0) for k in odds2]) >= need2)

            # Avoid all powers of 2 in S1 + S2 + 2
            for p in pows:
                target = p - 2
                for k1 in range(3, L1 + 1):
                    k2 = target - k1
                    if 3 <= k2 <= L2:
                        s.add(Or(Not(x1[k1]), Not(x2[k2])))

            if s.check() == sat:
                m = s.model()
                S1 = [k for k in range(L1 + 1) if is_true(m.evaluate(x1[k]))]
                S2 = [k for k in range(L2 + 1) if is_true(m.evaluate(x2[k]))]
                sat_models.append((L1, L2, S1, S2))
                if len(sat_models) >= 3:
                    return tested, sat_models
    return tested, sat_models

if __name__ == "__main__":
    for alpha in [0.60, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
        tested, mods = check_threshold(alpha)
        print(f"alpha={alpha:.2f}: tested={tested:3d}, SAT_found={len(mods)}", flush=True)
        if mods:
            L1, L2, S1, S2 = mods[0]
            print(f"   example: L1={L1}, L2={L2}, S1={S1}, S2={S2}", flush=True)
