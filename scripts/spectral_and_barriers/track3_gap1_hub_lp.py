#!/usr/bin/env python3
"""
Track 3: Gap 1 Hub-Budget Exact-Rational LP.
Variables (normalized by |H| = 1, i.e., h4 + h5 = 1):
  h4    : |H_4| / |H|
  h5    : |H_{>=5}| / |H|
  t2    : K_2 components / |H|
  t3    : P_3 components / |H|
  t4    : P_4 components / |H|
  t5    : tree components of size >= 5 / |H|
  vt5   : total vertices in tree components of size >= 5 / |H|  (vt5 >= 5 * t5)
  c5    : C_5 components / |H|
  c6    : other non-tree components (size >= 5) / |H|
  vc6   : total vertices in other non-tree components / |H|     (vc6 >= 5 * c6)
  ec6   : H-L edges into other non-tree components / |H|        (2*c6 <= ec6 <= vc6)

Objective: Minimize |L| / |H| = 2*t2 + 3*t3 + 4*t4 + vt5 + 5*c5 + vc6.
"""
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def solve_gap1_lp(extra_name="Baseline (all proved asymptotic bounds)", extra_ub=None):
    # Order: [h4, h5, t2, t3, t4, t5, vt5, c5, c6, vc6, ec6]
    c = [0, 0, 2, 3, 4, 0, 1, 5, 0, 1, 0]
    A_eq = [[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    b_eq = [1]

    A_ub = [
        # 1. Hub-edge budget: 4*h4 + 5*h5 <= 4*t2 + 5*t3 + 6*t4 + vt5 + 2*t5 + 5*c5 + ec6
        [4, 5, -4, -5, -6, -2, -1, -5, 0, 0, -1],
        # 2. Tree-component bound: t2 + t3 + t4 + t5 <= h4 + h5
        [-1, -1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
        # 3. Hub-overload bound: t2 + t3 + t4 + t5 + c5 + c6 <= 2*h4 + h5
        [-2, -1, 1, 1, 1, 1, 0, 1, 1, 0, 0],
        # 4. Small-component hub-degree bound (Cor 1): t2 + t3 + t4 + c5 <= 2*h4
        [-2, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0],
        # 5. No double-K2 hub overload (Thm 3(2)): t2 <= h4
        [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        # 6. vt5 >= 5*t5 -> 5*t5 - vt5 <= 0
        [0, 0, 0, 0, 0, 5, -1, 0, 0, 0, 0],
        # 7. vc6 >= 5*c6 -> 5*c6 - vc6 <= 0
        [0, 0, 0, 0, 0, 0, 0, 0, 5, -1, 0],
        # 8. ec6 <= vc6 -> ec6 - vc6 <= 0
        [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
        # 9. 2*c6 <= ec6 -> 2*c6 - ec6 <= 0
        [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1],
        # 10. Non-K2 hubs: h_other = (h4 - t2) + h5; note every K2 has 2 incoming edges from OTHER hubs,
        #     and every K2-hub h_i has 2 outgoing edges; already captured by e(H, L) unless |E(D)| <= alpha*t2!
    ]
    b_ub = [0] * len(A_ub)
    if extra_ub:
        for row, rhs in extra_ub:
            A_ub.append(row)
            b_ub.append(rhs)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    val = res.fun
    frac_L_over_n = val / (val + 1.0)
    names = ["h4","h5","t2","t3","t4","t5","vt5","c5","c6","vc6","ec6"]
    nonzero = {names[i]: round(res.x[i], 4) for i in range(len(names)) if res.x[i] > 1e-6}
    print(f"=== {extra_name} ===")
    print(f"  min |L|/|H| = {val:.6f}  -->  min |L|/n = {frac_L_over_n:.6f} (vs 2/3 = 0.666667)")
    print(f"  extremal solution: {nonzero}")
    return val, res

solve_gap1_lp()

# Test what happens if t2 = 0 (known: |L| >= (12/17) n -> |L|/|H| >= 12/5 = 2.400!)
solve_gap1_lp("With t2 = 0 (already proved in Thm 3(2))", [([0,0,1,0,0,0,0,0,0,0,0], 0)])

# Test what happens if |E(D)| <= (2 - eps)*t2!
# Recall: each K2-hub sends 2 edges out; at most (2 - eps)*t2 stay inside K2-triangles,
# so at least eps*t2 edges go from H_4(K2) to non-K2 components, AND at least eps*t2 edges
# go from non-K2 hubs to K2 components!
# Wait: total edges from non-K2 hubs = 4*(h4 - t2) + 5*h5 >= eps*t2 -> eps*t2 - 4*h4 + 4*t2 - 5*h5 <= 0!
# AND total edges into non-K2 components = 5*t3 + 6*t4 + vt5 + 2*t5 + 5*c5 + ec6 >= eps*t2!
for eps_name, eps in [("eps = 1/3 (|E(D)| <= 5/3 t2)", 1/3), ("eps = 2/5 (|E(D)| <= 8/5 t2)", 2/5), ("eps = 1/2 (|E(D)| <= 3/2 t2)", 1/2)]:
    extra = [
        ([-4, -5, 4 + eps, 0, 0, 0, 0, 0, 0, 0, 0], 0),
        ([0, 0, eps, -5, -6, -2, -1, -5, 0, 0, -1], 0),
    ]
    solve_gap1_lp(f"Hypothetical K2-quotient density bound {eps_name}", extra)
