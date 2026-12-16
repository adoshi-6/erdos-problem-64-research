#!/usr/bin/env python3
"""
Deterministic verification of all constant inequalities in Note 5
(Exact Even Cycle Lengths and Power-of-2 Cycles in Cubic Expanders with Packed Adjusters)
plus empirical cycle-spectrum checks on vertex-transitive cubic graphs.
"""

import math


def verify_inequalities():
    # 0. Lemma 1 (Deletion stability): |X| + (1 + alpha/2)|Y| < (alpha/4)*n for |X| <= alpha^2/16 * n
    for a_int in range(1, 334):
        alpha = a_int / 1000.0
        x_frac = (alpha * alpha) / 16.0
        y_frac = (2.0 / alpha) * x_frac
        assert x_frac + (1.0 + alpha / 2.0) * y_frac < alpha / 4.0, f"Lemma 1 failed at alpha={alpha}"
        assert 1.0 - x_frac - y_frac >= 0.75, f"Lemma 1 n' bound failed at alpha={alpha}"

    # 1. Lemma 2 (Short connection): log2(1 + alpha/2) > 0.6 * alpha for 0 < alpha <= 1/3
    for a_int in range(1, 334):
        alpha = a_int / 1000.0
        lhs = math.log2(1.0 + alpha / 2.0)
        rhs = 0.6 * alpha
        assert lhs > rhs, f"Lemma 1 log2 bound failed at alpha={alpha}: {lhs} <= {rhs}"

    # 2. Lemma 2 (cl-egg): (1 + 3*alpha/4)^ceil(100/alpha) > 25/2 and averaging step
    for alpha in [0.001, 0.01, 0.05, 0.1, 0.2, 1.0 / 3.0]:
        ell_egg = math.ceil(100.0 / alpha)
        growth = (1.0 + 0.75 * alpha) ** ell_egg
        assert growth > 12.5, f"Lemma 2 growth failed at alpha={alpha}: {growth}"
        assert 2 * ell_egg <= (210.0 / alpha) + 2, f"Lemma 2 m0 bound failed at alpha={alpha}"

    # 3. Lemma 5 (Pigeonhole expansion): 4*(ell + 1) <= (alpha/4)*|A|*(1 + alpha/4)^ell
    for alpha in [0.001, 0.01, 0.05, 0.1, 0.2, 1.0 / 3.0]:
        A_min = math.ceil(100.0 / (alpha * alpha))
        for ell in [0, 1, 2, 5, 10, 50, 200]:
            lhs = 4 * (ell + 1)
            rhs = (alpha / 4.0) * A_min * ((1.0 + alpha / 4.0) ** ell)
            assert lhs <= rhs, f"Lemma 5 Bernoulli bound failed at alpha={alpha}, ell={ell}"

    # 4. Theorem 1 parameter budget check (asymptotic large n)
    for alpha in [0.05, 0.1, 0.2, 1.0 / 3.0]:
        K0 = 60.0 / alpha
        logn = 1000.0
        m0 = math.ceil(100.0 / alpha) * math.ceil(logn)
        m = math.ceil(4000.0 / alpha * logn)
        D = math.ceil(1000.0 / alpha * m * m)
        assert 2 * K0 * logn < m, f"2*K0*logn >= m at alpha={alpha}"
        assert 2 * m0 <= m / 8.0, f"2*m0={2*m0} > m/8={m/8.0} at alpha={alpha}"
        assert (4.0 / alpha) * logn <= m / 8.0, f"connect bound failed at alpha={alpha}"
        assert 64 * m * m <= (alpha / 10.0) * D, f"core budget failed at alpha={alpha}"
        # Check girth threshold 10*r0 + 12 < 25 * log2(log2(n)) for large n
        r0 = math.ceil(math.log2(D + 1))
        log2log2n = math.log2(logn)
        # For sufficiently large n (log2(n) = 1e35), verify asymptotic coefficient 20 < 25
        logn_big = 1e35
        m_big = 4000.0 / alpha * logn_big
        D_big = 1000.0 / alpha * m_big * m_big
        r0_big = math.ceil(math.log2(D_big + 1))
        assert 10 * r0_big + 12 < 25 * math.log2(logn_big), f"girth bound failed at alpha={alpha}"

    print("ALL_NOTE5_INEQUALITIES_VERIFIED")


def check_generalized_petersen_pow2(n_ring: int, k_step: int):
    """Build GP(n_ring, k_step) (3-regular, vertex-transitive for many (n, k)) and check power-of-2 cycle."""
    n = 2 * n_ring
    adj = [set() for _ in range(n)]
    for i in range(n_ring):
        adj[i].add((i + 1) % n_ring)
        adj[(i + 1) % n_ring].add(i)
        adj[i].add(n_ring + i)
        adj[n_ring + i].add(i)
        j = (i + k_step) % n_ring
        adj[n_ring + i].add(n_ring + j)
        adj[n_ring + j].add(n_ring + i)
    assert all(len(nb) == 3 for nb in adj)
    # Find shortest power-of-2 cycle via bounded DFS from vertex 0
    for target in [4, 8, 16, 32]:
        if target > n:
            break
        found = False
        vis = [False] * n
        vis[0] = True

        def dfs(u, depth):
            nonlocal found
            if found:
                return
            if depth == target - 1:
                if 0 in adj[u]:
                    found = True
                return
            for v in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    dfs(v, depth + 1)
                    vis[v] = False
                    if found:
                        return

        dfs(0, 0)
        if found:
            return target
    return None


def main():
    verify_inequalities()
    # Vertex-transitive C4-free cubic examples: Petersen GP(5,2), GP(10,3), GP(12,5), GP(15,4)
    for nr, ks in [(5, 2), (10, 3), (12, 5), (15, 4)]:
        hit = check_generalized_petersen_pow2(nr, ks)
        assert hit is not None, f"GP({nr},{ks}) missed power-of-2 cycle!"
        print(f"VT_EXAMPLE GP({nr},{ks}) n={2*nr} first_pow2_cycle=C_{hit}")
    print("ALL_NOTE5_CHECKS_PASSED")


if __name__ == "__main__":
    main()
