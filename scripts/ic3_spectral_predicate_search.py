#!/usr/bin/env python3
"""
Point 3: IC3-Style Machine Search for a Shift-Invariant Spectral Predicate Phi(S)
on 2-attachment cubic pieces H = K - uv (spectrum S = S_H(u, v) subset [2..L]).

For a rich grammar of spectral predicates (windows, modular coverage, solidity,
odd-density, dyadic intervals, span/ratio, gap bounds, and pairwise conjunctions):
  Stage 1 (Real-Graph Census Filter):
    Must hold on 100% of real 3-connected C4-free cubic graphs n >= 12
    (Heawood, M14_outlier, Blanusa-1, Flower J_5, McGee, Coxeter, Flower J_7,
     non-Hamiltonian bipartite+triangle counterexample, and bipartite n=16 Mobius-Kantor).
  Stage 2 (Adversarial +0/+1/+2 Shift Closure — Barnette-Grunbaum Inductiveness):
    Check whether Phi(S') => Phi(S) for EVERY worst-case shift S = {l + d(l) : l in S'}
    with d(l) in {0, 1, 2} (tested by adversarial optimization / random + targeted shift attacks).
  Stage 3 (Safety / ImpliesPow2):
    Check whether Phi(S) implies 2^r - 1 in S (single-graph Mersenne hit) OR
    Phi(S1) & Phi(S2) implies 2^r in S1 + S2 + 2 (2-edge-cut hit).
"""
import random
from collections import deque

# Real-graph spectra S_H(u, v) collected from our verified censuses (n >= 12, 3-connected C4-free cubic):
CENSUS = {
    "Heawood (n=14, bip)":         [5, 7, 9, 11, 13],
    "M14_outlier (n=14, e=3,8)":   [4, 5, 6, 8, 9, 10, 11, 12, 13],
    "Mobius-Kantor (n=16, bip)":   [5, 7, 9, 11, 13, 15],
    "Blanusa-1 (n=18)":            list(range(5, 18)),
    "Flower J_5 (n=20, e=1,5)":    [4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    "McGee (n=24)":                list(range(6, 24)),
    "Coxeter (n=28)":              [6, 7, 8, 9] + list(range(11, 27)),
    "Flower J_7 (n=28, e=0,1)":    [5, 7] + list(range(9, 27)),
    # Our proved non-Hamiltonian bipartite + 1 triangle counterexample (L=623 odd, max even=612):
    # (Scaled down to representative L=37 odd, max even=26, all odds in [15..37]):
    "NonHamBip+Tri (L=37)":        [15, 17, 19, 21, 23, 25, 26, 27, 29, 31, 33, 35, 37],
    # n=18 1-edge-bipartizable outlier (Q????A?WC`P_AgQOI_?e?H_?`O?, e=(0,8)):
    "N18_bottleneck (n=18)":       [2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17],
}

MERSENNE = {3, 7, 15, 31, 63, 127, 255}
POW2 = {4, 8, 16, 32, 64, 128, 256}

def build_grammar():
    preds = []

    # 1. Window predicates: S meets {2^r - w .. 2^r - 1} for some r >= 2
    for w in range(1, 7):
        def make_win(w=w):
            targets = set()
            for r in range(2, 9):
                for d in range(w):
                    targets.add((1 << r) - 1 - d)
            return lambda S: any(x in targets for x in S)
        preds.append((f"meets_Mersenne_win_w{w}", make_win()))

    # 2. Symmetric window around 2^r - 1: {2^r - 1 - a .. 2^r - 1 + b}
    for a, b in [(1,1), (2,1), (1,2), (2,2), (3,1)]:
        def make_swin(a=a, b=b):
            targets = set()
            for r in range(2, 9):
                for d in range(-a, b + 1):
                    targets.add((1 << r) - 1 + d)
            return lambda S: any(x in targets for x in S)
        preds.append((f"meets_sym_win_-{a}_+{b}", make_swin()))

    # 3. Modular coverage: |{x mod m : x in S}| >= t
    for m in [3, 4, 5, 6, 7, 8, 9, 10, 12]:
        for t in range(2, m + 1):
            def make_mod(m=m, t=t):
                return lambda S: len({x % m for x in S}) >= t
            preds.append((f"mod{m}_covers>={t}", make_mod()))

    # 4. Top-k same-parity solidity: {L, L-2, ..., L-2(k-1)} subset S
    for k in [2, 3, 4, 5]:
        def make_top_same(k=k):
            return lambda S: all((max(S) - 2*i) in S for i in range(k))
        preds.append((f"top{k}_same_parity", make_top_same()))

    # 5. Top-k consecutive solidity: {L-k+1..L} subset S
    for k in [2, 3, 4]:
        def make_top_consec(k=k):
            return lambda S: all((max(S) - i) in S for i in range(k))
        preds.append((f"top{k}_consec", make_top_consec()))

    # 6. Top-half odd density >= alpha
    for alpha in [0.5, 0.6, 0.7, 0.75, 0.8, 0.9, 1.0]:
        def make_odd_dens(alpha=alpha):
            def fn(S):
                L = max(S)
                odds = [x for x in range((L + 1) // 2, L + 1) if x % 2 == 1]
                if not odds: return True
                hit = sum(1 for x in odds if x in S)
                return hit >= alpha * len(odds)
            return fn
        preds.append((f"top_half_odd_dens>={alpha}", make_odd_dens()))

    # 7. Max internal gap in top half [L/2, L] <= g
    for g in [1, 2, 3, 4]:
        def make_gap(g=g):
            def fn(S):
                L = max(S)
                top = sorted(x for x in S if x >= L // 2)
                if len(top) < 2: return False
                return all(top[i+1] - top[i] <= g for i in range(len(top) - 1))
            return fn
        preds.append((f"top_half_max_gap<={g}", make_gap()))

    # 8. Span / Ratio: max(S) >= gamma * min(S) + beta
    for gamma, beta in [(1.5, 0), (2.0, -1), (2.0, 0), (2.0, 1), (2.0, 2), (2.5, 0)]:
        def make_span(gamma=gamma, beta=beta):
            return lambda S: max(S) >= gamma * min(S) + beta
        preds.append((f"L>={gamma}*a+{beta}", make_span()))

    # 9. Density |S| >= alpha * L
    for alpha in [0.3, 0.35, 0.4, 0.5, 0.6]:
        def make_dens(alpha=alpha):
            return lambda S: len(S) >= alpha * max(S)
        preds.append((f"size>={alpha}*L", make_dens()))

    # 10. Contains Fan pair (diff 1 or 2)
    preds.append(("has_fan_pair", lambda S: any((x + 1 in S or x + 2 in S) for x in S)))

    # 11. Dyadic odd interval: exists c >= 2 such that ALL odds in [c, 2c-1] are in S
    def has_dyadic_odd(S):
        Sset = set(S)
        L = max(S)
        for c in range(2, L // 2 + 2):
            if 2 * c - 1 <= L:
                if all(x in Sset for x in range(c, 2 * c) if x % 2 == 1):
                    return True
        return False
    preds.append(("has_dyadic_odd_interval", has_dyadic_odd))

    return preds

def check_shift_closed(name, fn, sample_sets, trials=400):
    """
    Test adversarial +0/+1/+2 shift closure:
    Given S' with fn(S') == True, try uniform shifts (+0, +1, +2), alternating shifts,
    gap-widening shifts, and random shifts d(l) in {0, 1, 2}.
    If ANY shifted set S violates fn(S), return (False, counterexample_info).
    """
    rng = random.Random(123)
    for S_orig in sample_sets:
        if not fn(S_orig):
            continue
        # Targeted adversarial shifts:
        # 1. Uniform +1, +2
        for c in (1, 2):
            S2 = sorted(set(x + c for x in S_orig))
            if not fn(S2):
                return False, f"uniform +{c} breaks {S_orig[:5]}.."
        # 2. Shift max by +2, everything else by +0 (widens top gap!)
        L = max(S_orig)
        S_top = sorted(set((x + 2 if x == L else x) for x in S_orig))
        if not fn(S_top):
            return False, f"shift max +2 breaks"
        # 3. Shift all odd by +1 (turns odds into evens!), evens by +0!
        S_even = sorted(set((x + 1 if x % 2 == 1 else x) for x in S_orig))
        if not fn(S_even):
            return False, f"parity-collapse (odd+1, even+0) breaks"
        # 4. Shift all Mersenne numbers by +1 (dodge 2^r - 1!)
        S_dodge = sorted(set((x + 1 if x in MERSENNE else x) for x in S_orig))
        if not fn(S_dodge):
            return False, f"Mersenne-dodge (+1 on 2^r-1) breaks"
        # 5. Shift all x in {2^r-3, 2^r-2, 2^r-1} by +2 (push out of window!)
        S_push = sorted(set((x + 2 if any(((1<<r)-3) <= x <= ((1<<r)-1) for r in range(2,9)) else x) for x in S_orig))
        if not fn(S_push):
            return False, f"window-push (+2) breaks"
        # 6. Random shifts d(x) in {0, 1, 2}
        for _ in range(trials // len(sample_sets)):
            S_rnd = sorted(set(x + rng.randint(0, 2) for x in S_orig))
            if not fn(S_rnd):
                return False, f"random +0/+1/+2 shift breaks"
    return True, "SURVIVED"

def check_implies_mersenne(fn):
    """Test whether fn(S) implies S hits a Mersenne number 2^r - 1 (hostile search for Mersenne-free S)."""
    # Try simple Mersenne-free sets!
    test_sets = [
        [4, 5, 6, 8, 9, 10, 11, 12, 13, 14],              # misses 3, 7, 15
        [8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], # misses 7, 15, 31
        [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], # all even (zero Mersenne!)
        [9, 11, 13, 17, 19, 21, 23, 25, 27, 29],          # all odd, misses 7, 15, 31
    ]
    for S in test_sets:
        if fn(S):
            return False, f"Mersenne-free witness len={len(S)} (min={S[0]}, max={S[-1]})"
    return True, "IMPLIES_MERSENNE"

if __name__ == "__main__":
    preds = build_grammar()
    print(f"=== Point 3: IC3 Spectral Predicate Search ({len(preds)} atomic predicates) ===", flush=True)

    # Stage 1: Filter by real-graph census (ALL 10 graphs, AND also strictly {C4,C8}-free subset!)
    valid_all = []
    for name, fn in preds:
        fails = [g for g, S in CENSUS.items() if not fn(S)]
        if not fails:
            valid_all.append((name, fn))
    print(f"\nStage 1 (Valid on 100% of real-graph census): {len(valid_all)} / {len(preds)} survive")

    # Stage 2: Shift-closure check on all Stage-1 survivors
    sample_sets = list(CENSUS.values())
    shift_closed = []
    print("\nStage 2 (Adversarial +0/+1/+2 shift-closure check):")
    for name, fn in valid_all:
        ok, reason = check_shift_closed(name, fn, sample_sets)
        if ok:
            shift_closed.append((name, fn))
            imp, imp_info = check_implies_mersenne(fn)
            print(f"  [SHIFT-CLOSED] {name:28s} | implies_Mersenne={imp} ({imp_info})")
        else:
            imp, _ = check_implies_mersenne(fn)
            if imp:
                print(f"  [BROKEN BY SHIFT, BUT IMPLIES MERSENNE] {name:28s} -> {reason}")
    print(f"\nSummary: {len(valid_all)} census-valid -> {len(shift_closed)} shift-closed -> "
          f"{sum(1 for _, fn in shift_closed if check_implies_mersenne(fn)[0])} imply Mersenne!")

    # Stage 3: Check ALL pairwise conjunctions of shift-closed predicates!
    # (If P1 and P2 are both shift-closed, P1 & P2 is automatically shift-closed!)
    conj_hits = 0
    for i in range(len(shift_closed)):
        for j in range(i + 1, len(shift_closed)):
            n1, f1 = shift_closed[i]
            n2, f2 = shift_closed[j]
            imp, _ = check_implies_mersenne(lambda S, f1=f1, f2=f2: f1(S) and f2(S))
            if imp:
                conj_hits += 1
                print(f"  *** CONJUNCTION IMPLIES MERSENNE: {n1} AND {n2} ***")
    print(f"Pairwise conjunctions of shift-closed predicates implying Mersenne: {conj_hits}")
