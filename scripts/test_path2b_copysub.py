from z3 import *

def test_necklace_copy_sub(t, max_val=48, max_gap=2):
    """
    Test whether t beads (W_1, ..., W_t) with sizes n_1 <= n_2 <= ... <= n_t
    can satisfy ALL minimal-counterexample necklace constraints:
    1. Each W_j subset [4, max_val], non-empty, contains 2^{r_j} and 2^{m_j}+1 (dual parity)
    2. Internal gap <= max_gap? (Test both max_gap=2 and unrestricted!)
    3. Full sum W_1 + ... + W_t avoids all powers of 2
    4. Every proper subset sum sum_{j in I} W_j (1 <= |I| < t) contains a power of 2
    5. Copy-substitution: for every c = (c_1, ..., c_t) with sum c_j >= 2 and sum c_j n_j < sum n_j,
       sum c_j W_j contains a power of 2.
    For small t, test equal sizes (n_1 = ... = n_t = 1) vs strictly asymmetric (n_1 < n_2 < ... < n_t)!
    """
    pows = [4, 8, 16, 32, 64, 128, 256]
    # First test equal sizes n_j = 1 (so copy-sub adds: any multiset of size 2..t-1 contains a power of 2!)
    # Wait: for t = 3, size-2 multisets are 2*W_i (already automatic since 2^r in W_i => 2^{r+1} in 2*W_i!)
    # For t = 4, size-3 multisets include 3*W_i, 2*W_i + W_j!
    # For asymmetric n_1 < n_2 <= ... <= n_t: even t*W_1 must contain a power of 2!
    for mode in ["equal", "asymmetric"]:
        s = Solver()
        s.set("timeout", 15000)
        W = [[Bool(f"w_{j}_{v}") for v in range(max_val + 1)] for j in range(t)]
        for j in range(t):
            for v in range(4):
                s.add(Not(W[j][v]))
            # Dual parity: exists 2^r in W_j and 2^m + 1 in W_j
            s.add(Or([W[j][p] for p in pows if p <= max_val]))
            s.add(Or([W[j][p + 1] for p in [2, 4, 8, 16, 32] if p + 1 <= max_val]))
            # GHLM-like: at least two values within 2 (exists v: W[j][v] and (W[j][v+1] or W[j][v+2]))
            s.add(Or([And(W[j][v], Or(W[j][v+1], W[j][v+2])) for v in range(4, max_val - 1)]))
            # Garcia-like: max W_j >= 2 * min W_j
            # (Encode: for every v, if W[j][v] then exists u >= 2v with W[j][u], wait only needed for min W_j)
            for v in range(4, max_val // 2 + 1):
                is_min = And(W[j][v], *[Not(W[j][u]) for u in range(4, v)])
                s.add(Implies(is_min, Or([W[j][u] for u in range(2 * v, max_val + 1)])))
            for v in range(max_val // 2 + 1, max_val + 1):
                is_min = And(W[j][v], *[Not(W[j][u]) for u in range(4, v)])
                s.add(Not(is_min))

        # Helper to compute sumset variables for a multiset tuple counts
        sum_cache = {}
        def get_sum(counts):
            if counts in sum_cache:
                return sum_cache[counts]
            total_k = sum(counts)
            if total_k == 1:
                j = [i for i, c in enumerate(counts) if c == 1][0]
                sum_cache[counts] = W[j]
                return W[j]
            # Split off one element
            j = [i for i, c in enumerate(counts) if c > 0][0]
            rem = list(counts)
            rem[j] -= 1
            prev = get_sum(tuple(rem))
            max_s = total_k * max_val
            cur = [Bool(f"s_{counts}_{v}") for v in range(max_s + 1)]
            for v in range(max_s + 1):
                lo = max(4, v - (total_k - 1) * max_val)
                hi = min(max_val, v - 4 * (total_k - 1))
                if lo > hi:
                    s.add(Not(cur[v]))
                else:
                    s.add(cur[v] == Or([And(W[j][a], prev[v - a]) for a in range(lo, hi + 1)]))
            sum_cache[counts] = cur
            return cur

        # Full sum avoids all powers of 2
        full = get_sum(tuple([1] * t))
        for p in pows:
            if p < len(full):
                s.add(Not(full[p]))

        # Every proper subset of size 2..t-1 contains a power of 2
        from itertools import product
        for c in product(range(t + 1), repeat=t):
            tot = sum(c)
            if tot < 2:
                continue
            if mode == "equal":
                # Strict smaller size: tot < t
                if tot >= t:
                    continue
            else:
                # Asymmetric n_j = 10 + j (so n_0 < n_1 < ... < n_{t-1})
                # sum c_j (10 + j) < sum (10 + j)
                if sum(c[j] * (10 + j) for j in range(t)) >= sum(10 + j for j in range(t)):
                    continue
                if tot > t:
                    continue
            arr = get_sum(c)
            s.add(Or([arr[p] for p in pows if p < len(arr)]))

        res = s.check()
        print(f"t={t} ({mode}, max_val={max_val}): {res}")
        if res == sat:
            m = s.model()
            for j in range(t):
                vals = [v for v in range(4, max_val + 1) if is_true(m[W[j][v]])]
                print(f"  W_{j+1} = {vals}")

for t in [3, 4]:
    test_necklace_copy_sub(t, max_val=36)
