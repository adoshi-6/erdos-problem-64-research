from z3 import *

def test_constrained_additive(max_L=64):
    """
    Track 2C: Test the graph-constrained additive spectrum model for a single
    2-connected power-of-2-free 2-attachment cubic graph H (closure H + uv power-of-2-free):
    Constraints on S = S_H(u, v) subset [2, max_L]:
    1. Mersenne-free: S cap {3, 7, 15, 31, 63} = empty (closure H + uv has no C_{2^r})
    2. Non-bipartite: S has both odd and even elements
    3. GHLM (k=2): exists a in S with a+1 in S or a+2 in S
    4. Chen-Saito (mod 3): S cannot be contained in a single residue class mod 3 (not subset of 3Z+2!)
    5. Garcia growth: max S >= 2 * min S + 1
    6. Power-of-2-free sum of disjoint pairs? (At least two elements a, b in S with a + b not a power of 2 - weaker)
       Wait: what if EVERY pair (a, b) in S with a != b had a + b != 2^k? (That's TOO strong, since non-disjoint paths CAN sum to 2^k!)
       Let's test BOTH:
       (Mode A) Without forbidding a+b = 2^k (only forbidding S cap {3,7,15,31,63} = empty + mod3 + GHLM + Garcia)
       (Mode B) Also forbidding ALL pairwise sums a + b = 2^k (strongest possible additive constraint!)
    """
    mers = {3, 7, 15, 31, 63}
    pows = {4, 8, 16, 32, 64, 128}
    for mode in ["ModeA_standard", "ModeB_no_pair_sum_pow2"]:
        s = Solver()
        S = [Bool(f"s_{x}") for x in range(max_L + 1)]
        for x in range(2):
            s.add(Not(S[x]))
        for m in mers:
            if m <= max_L:
                s.add(Not(S[m]))
        # Non-bipartite
        s.add(Or([S[x] for x in range(2, max_L + 1, 2)]))
        s.add(Or([S[x] for x in range(3, max_L + 1, 2)]))
        # GHLM: exists consecutive or step-2 pair
        s.add(Or([And(S[x], Or(S[x+1], S[x+2])) for x in range(2, max_L - 1)]))
        # Chen-Saito: at least two residues mod 3 represented (kills 3k+2!)
        has_r = [Or([S[x] for x in range(2, max_L + 1) if x % 3 == r]) for r in range(3)]
        s.add(Or(And(has_r[0], has_r[1]), And(has_r[0], has_r[2]), And(has_r[1], has_r[2])))
        # Also force |S| >= 10 (non-trivial spectrum)
        s.add(Sum([If(S[x], 1, 0) for x in range(2, max_L + 1)]) >= 10)
        # Garcia: max S >= 2 * min S + 1
        for a in range(2, max_L // 2):
            is_min = And(S[a], *[Not(S[u]) for u in range(2, a)])
            s.add(Implies(is_min, Or([S[b] for b in range(2 * a + 1, max_L + 1)])))
        for a in range(max_L // 2, max_L + 1):
            is_min = And(S[a], *[Not(S[u]) for u in range(2, a)])
            s.add(Not(is_min))
        if mode == "ModeB_no_pair_sum_pow2":
            for a in range(2, max_L + 1):
                for b in range(a + 1, max_L + 1):
                    if (a + b) in pows:
                        s.add(Or(Not(S[a]), Not(S[b])))
        res = s.check()
        print(f"{mode} (max_L={max_L}): {res}")
        if res == sat:
            m = s.model()
            vals = [x for x in range(2, max_L + 1) if is_true(m[S[x]])]
            print(f"   SAT model (|S|={len(vals)}): {vals}")

test_constrained_additive(64)
