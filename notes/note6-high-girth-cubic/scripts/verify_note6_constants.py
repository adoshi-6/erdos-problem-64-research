#!/usr/bin/env python3
"""
Numerical check of the explicit constants and representative log-space asymptotic
inequalities at large n_H for Note 6:
"Exact Even Cycle Lengths and Power-of-2 Cycles in High-Girth Cubic Graphs".

Checks:
  1. Lemma 1 (Komlos-Szemeredi sublinear expander extraction at d(G) = 3):
     delta = 0.01, c_1, eps, k = 41018, x*rho(x) increasing, (k/2)*rho(k/2) >= 10,
     Alon-Hoory-Linial Moore bound for d(H) >= 2.97 (g >= 60) and d(H''') >= 2.844.
  2. Lemmas 2-5 (macro-scale connect, egg, enlarge with residual sets, conexp):
     representative log-space checks of size, radius, and deletion bounds.
  3. Lemma 6 (scale-dependent pigeonhole expansion at alpha_loc = rho(D_1^3)):
     Bernoulli contact bound, union size r_p * D_1 <= D_1^3, buffer 2^(4*ell_0) = n_H^o(1).
  4. Lemma 7 (degree-3-preserving shortcutting + parity adjuster A_0):
     |V(C*) cap V_2(H)| < (1/4) girth(H), |B_H^R(W)| = n_H^o(1),
     Step 2 core bound 68*m^2 <= (1/10)*D*rho(D), and Theorem 1 final cycle interval.
"""

import math


def verify_note6_constants():
    # --- Lemma 1: Komlos-Szemeredi extraction at d(G) = 3 ---
    delta = 0.01
    c1 = delta * math.log(15.0 / 2.0)
    assert math.log(15.0 / 2.0) > 2.0, "Need ln(15/2) > 2 so x*rho(x) is increasing"

    # For n_1 <= 1.5*|U| and |U| >= k/2: ln(15*n_1/k) <= 1.21 * ln(15*|U|/k)
    ratio_max = 1.0 + math.log(1.5) / math.log(7.5)
    assert ratio_max < 1.21, f"ratio_max={ratio_max}"

    eps = (c1 * math.log(4.0 / 3.0)) / (2.0 * (1.21 ** 2))
    assert eps > 0.0019, f"eps={eps}"

    k = math.ceil(20.0 * (math.log(15.0 / 2.0) ** 2) / eps)
    assert k == 41018, f"Expected k=41018, got {k}"

    def rho_from_ln(ln_x: float) -> float:
        denom = math.log(15.0 / k) + ln_x
        assert denom >= math.log(7.5) - 1e-12
        return eps / (denom ** 2)

    # Check (k/2)*rho(k/2) >= 10
    val_k2 = (k / 2.0) * rho_from_ln(math.log(k / 2.0))
    assert val_k2 >= 10.0, f"(k/2)*rho(k/2) = {val_k2} < 10"

    # Check Case 1 vs Case 2 in Lemma 1 expansion proof
    assert (c1 / 2.0) / math.log(7.5) > eps, "Case 1 bound weaker than Case 2"

    # Check Alon-Hoory-Linial Moore bound constants:
    # For H: d(H) >= 3*(1 - delta) = 2.97 and g >= 60 -> ((g-1)/2)*log2(1.97) > 0.48*g and 2^(0.48*60) > k
    d_H = 3.0 * (1.0 - delta)
    assert (59.0 / 120.0) * math.log2(d_H - 1.0) > 0.48
    assert (2.0 ** (0.48 * 60.0)) > k
    assert 2.0 > math.sqrt(d_H - 1.0), "Even-girth AHL bound > (d-1)^((g-1)/2)"

    # For H''': d(H''') >= 2.844 -> 2/log2(1.844) < 2.27 < 3
    d_H3 = 2.844
    assert 2.0 / math.log2(d_H3 - 1.0) < 2.27
    assert 2.0 > math.sqrt(d_H3 - 1.0), "Even-girth AHL bound for H'''"

    # --- Lemmas 2-7 & Theorem 1 in log-space for large n_H ---
    # Representative sweep across orders n_H = 2^(log2_nH)
    for log2_nH in [1e17, 1e20, 1e30, 1e50, 1e80]:
        ln_nH = log2_nH * math.log(2.0)
        ll_nH = math.log2(log2_nH)

        rho_nH = rho_from_ln(ln_nH)
        # Lemma 2 (connect): log2(1 + rho/2) >= rho/2 for rho <= 1 (use log1p for tiny rho)
        assert rho_nH < 0.01
        assert math.log1p(0.5 * rho_nH) / math.log(2.0) >= 0.5 * rho_nH

        # Lemma 3 (egg): (1 + 0.75*rho)^ceil(100/rho) >= 76 > 12.5 (checked via log1p)
        ell_egg = math.ceil(100.0 / rho_nH)
        assert ell_egg * math.log1p(0.75 * rho_nH) >= math.log(76.0)

        # Macro parameters
        log2_m = math.log2(4000.0 / rho_nH) + math.log2(log2_nH)
        ln_m = log2_m * math.log(2.0)
        # Check 2*m_0 <= m/8 (m_0 <= (105/rho_nH)*log2_nH -> 2*m_0 <= 210/4000 * m < m/8)
        assert 210.0 / 4000.0 < 1.0 / 8.0

        rho_m3 = rho_from_ln(3.0 * ln_m)
        log2_D = math.log2(1000.0 / rho_m3) + 2.0 * log2_m
        ln_D = log2_D * math.log(2.0)
        rho_D = rho_from_ln(ln_D)
        assert log2_D < 3.0 * log2_m, "Need D <= m^3 so rho(D) >= rho(m^3)"

        # Lemma 4 (enlarge): 16*n_H/m <= (1/200)*n_H*rho(n_H), and residual-set budget
        # |W_avoid| <= 0.1*D*rho(D) + 33*m^2 <= 0.2*D*rho(D) <= 0.5*(D/2)*rho(D/2) and |W_avoid| <= D/2
        assert (16.0 / 4000.0) / log2_nH < 1.0 / 200.0
        # D*rho(D) >= 1000*m^2 => 33*m^2 <= 0.033*D*rho(D) => 0.1 + 0.033 < 0.2
        assert log2_D + math.log2(rho_D) >= math.log2(1000.0) + 2.0 * log2_m
        assert 0.1 + 33.0 / 1000.0 < 0.2
        assert 0.2 * rho_D < 0.5, "Need |W_avoid| <= D/2"
        # Step 2 core bound: 68*m^2 <= 0.1*D*rho(D)
        assert 68.0 / 1000.0 < 0.1

        # Lemma 6 (scale-dependent pigeonhole)
        log2_D1 = math.log2(10.0) + 2.0 * log2_m + log2_D
        ln_D1 = log2_D1 * math.log(2.0)
        alpha_loc = rho_from_ln(3.0 * ln_D1)

        log2_rp = math.log2(64.0 / alpha_loc) + log2_D
        assert log2_rp + log2_D1 < 3.0 * log2_D1, "Need r_p * D_1 <= D_1^3"

        ell_0 = (10.0 / alpha_loc) * log2_D1
        # Check (1 + alpha_loc/4)^ell_0 > D_1
        assert ell_0 * (math.log1p(0.25 * alpha_loc) / math.log(2.0)) > log2_D1 + 1.0

        # Check Bernoulli contact bound in Lemma 6:
        # 4*(ell + 1) <= (alpha_loc/4)*|A_i|*(1 + alpha_loc/4)^ell for |A_i| >= 100/alpha_loc^2
        # Needs 4 <= (25/alpha_loc) and 4 <= 25/4 = 6.25
        assert 4.0 <= 25.0 / alpha_loc and 4.0 <= 25.0 / 4.0

        # Lemma 7 (degree-3-preserving shortcutting with r_pack for s_0 and r_0 for C_odd)
        s_0 = math.ceil(100.0 / (alpha_loc * alpha_loc))
        ln_s0 = math.log(s_0)
        log2_s0 = math.log2(s_0)
        r_pack = (k / 2.0) + (10.0 / rho_from_ln(ln_s0)) * log2_s0
        r_0 = (k / 2.0) + (10.0 / rho_from_ln(ln_D)) * log2_D
        k_max = math.ceil(math.log(3.0 * log2_nH) / math.log(4.0 / 3.0))
        R_pack = (k_max + 2.0) * (r_pack + 2.0)

        # Buffer |B_H^{R_pack}(W)| = n_H^o(1) << 0.001 * n_H
        assert 4.0 * ell_0 + R_pack < 0.001 * log2_nH

        # Girth conditions:
        # Bipartite: g > max(4*k_max*(2*r_pack + 2), 10*r_pack + 12) = O((log log n)(log log log n)^3)
        # Non-bipartite: also g > 10*r_0 + 12 = O((log log n)^3)
        g_bip = max(4.0 * k_max * (2.0 * r_pack + 2.0), 10.0 * r_pack + 12.0)
        g_gen = max(g_bip, 10.0 * r_0 + 12.0)
        lll_nH = math.log2(ll_nH)
        assert g_bip / (ll_nH * (lll_nH ** 3)) < 6e7
        assert g_gen / (ll_nH ** 3) < 1e7

        # Final cycle interval [64*m^2 + 16*m, (1/10)*D'*rho(D')] is wide
        log2_low = math.log2(65.0) + 2.0 * log2_m
        log2_high = log2_nH - 2.0 * log2_m + math.log2(0.1 * rho_nH)
        assert log2_high - log2_low > 1000.0

    print(f"EXTRACTION_PARAMS delta={delta} c1={c1:.6f} eps={eps:.6f} k={k}")
    print("ALL_NOTE6_INEQUALITIES_VERIFIED")
    print("ALL_NOTE6_CHECKS_PASSED")


if __name__ == "__main__":
    verify_note6_constants()
