#!/usr/bin/env python3
"""
Z3 Exact Test for Unblocking Candidate 4 via >50% Odd-Length Density (No Two Consecutive Odd Misses):
Tests whether two sets X1 in [c1, d1] and X2 in [c2, d2] (where X_i = (S_{H_i}^odd + 1) / 2)
satisfying:
  1. d_i >= 2 * c_i (Garcia's Ring Lemma)
  2. c_i, d_i in X_i
  3. Max gap inside X_i is <= 2 (i.e. NO two consecutive odd misses in S_{H_i}^odd!)
  4. Each X_i contains at least one adjacent pair {t, t+1} (Fan 2002 step-2 pair!)
can EVER satisfy (X1 + X2) cap {2^k : k >= 1} = empty!
"""
import z3

POW2 = {2, 4, 8, 16, 32, 64, 128}


def test_no_double_miss(c1, d1, c2, d2, require_fan=True):
    s = z3.Solver()
    x1 = {v: z3.Bool(f"x1_{v}") for v in range(c1, d1 + 1)}
    x2 = {v: z3.Bool(f"x2_{v}") for v in range(c2, d2 + 1)}
    s.add(x1[c1], x1[d1], x2[c2], x2[d2])

    # Max gap <= 2 (no two consecutive misses)
    for v in range(c1, d1):
        s.add(z3.Or(x1[v], x1[v + 1]))
    for v in range(c2, d2):
        s.add(z3.Or(x2[v], x2[v + 1]))

    if require_fan:
        s.add(z3.Or([z3.And(x1[v], x1[v + 1]) for v in range(c1, d1)]))
        s.add(z3.Or([z3.And(x2[v], x2[v + 1]) for v in range(c2, d2)]))

    # Forbid X1 + X2 hitting any power of 2
    for u in range(c1, d1 + 1):
        for p in POW2:
            v = p - u
            if c2 <= v <= d2:
                s.add(z3.Not(z3.And(x1[u], x2[v])))

    if s.check() == z3.sat:
        m = s.model()
        X1 = [v for v in range(c1, d1 + 1) if z3.is_true(m[x1[v]])]
        X2 = [v for v in range(c2, d2 + 1) if z3.is_true(m[x2[v]])]
        return "SAT", X1, X2
    return "UNSAT", None, None


if __name__ == "__main__":
    print("=== Testing d_i = 2*c_i + 2 + max gap <= 2 + Fan pair ===")
    sat2, unsat2 = 0, 0
    for c1 in range(2, 10):
        for c2 in range(c1, 16):
            st, X1, X2 = test_no_double_miss(c1, 2 * c1 + 2, c2, 2 * c2 + 2, require_fan=True)
            if st == "SAT":
                sat2 += 1
                if sat2 <= 5:
                    print(f"  SAT: ({c1},{2*c1+2}) + ({c2},{2*c2+2}) -> X1={X1}, X2={X2}")
            else:
                unsat2 += 1
    print(f"d=2c+2: UNSAT={unsat2}, SAT={sat2}")
