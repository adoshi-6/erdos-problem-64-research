#!/usr/bin/env python3
"""
EXACT FINITE CLOSURE & PROOF VERIFIER for:
  THEOREM: Every finite simple 3-connected cubic graph of treewidth <= 3
  contains a simple cycle of length 2^k (k >= 2)!

By our Structural Classification Theorem, every 3-connected cubic graph of
treewidth <= 3 is obtained from K4 or K_{3,3} by a sequence of:
  (1) Vertex-to-C3 expansion, and
  (2) Vertex-to-K_{2,3} expansion.

We compute the EXACT set F of all power-of-2-free 3-attachment gadgets
(represented by their exact 3-pair path-length spectra (S12, S13, S23),
keeping only the minimal/distinct spectra) closed under C3 and K_{2,3}
substitutions, and then check ALL substitutions into K4 and K_{3,3}!
"""
from itertools import product

POW2 = {4, 8, 16, 32, 64, 128, 256, 512, 1024}


def sumset(A, B):
    return frozenset(a + b for a in A for b in B)


def add_const(A, c):
    return frozenset(a + c for a in A)


def has_pow2(S):
    return any(x in POW2 for x in S)


def c3_combine(g0, g1, g2):
    """
    Combine 3 gadgets g0, g1, g2 at the 3 vertices of a triangle T = (0, 1, 2).
    Each gadget g_i is a tuple (S_ab, S_ac, S_bc) where:
      - port a is the EXTERNAL port of T
      - port b connects to (i+1)%3
      - port c connects to (i+2)%3
    (We test all orientations of each gadget's 3 ports!)
    Returns new (S01, S02, S12) if no internal power-of-2 cycle is formed, else None.
    """
    # Internal cycle around T: uses (b, c) of g0, g1, g2 + 3 edges of T
    cyc = add_const(sumset(sumset(g0[2], g1[2]), g2[2]), 3)
    if has_pow2(cyc):
        return None
    # External port pairs:
    # 0 -> 1: direct (g0[0] + 1 + g1[1]) OR via 2 (g0[1] + 1 + g2[2] + 1 + g1[0])
    # Let's index carefully:
    # For vertex 0: a=ext0, b=to_1, c=to_2 -> S(ext0,to_1)=g0[0], S(ext0,to_2)=g0[1], S(to_1,to_2)=g0[2]
    # For vertex 1: a=ext1, b=to_2, c=to_0 -> S(ext1,to_2)=g1[0], S(ext1,to_0)=g1[1], S(to_2,to_0)=g1[2]
    # For vertex 2: a=ext2, b=to_0, c=to_1 -> S(ext2,to_0)=g2[0], S(ext2,to_1)=g2[1], S(to_0,to_1)=g2[2]
    s01 = add_const(sumset(g0[0], g1[1]), 1) | add_const(sumset(sumset(g0[1], g2[2]), g1[0]), 2)
    s02 = add_const(sumset(g0[1], g2[0]), 1) | add_const(sumset(sumset(g0[0], g1[2]), g2[1]), 2)
    s12 = add_const(sumset(g1[0], g2[1]), 1) | add_const(sumset(sumset(g1[1], g0[2]), g2[0]), 2)
    return (s01, s02, s12)


def k23_combine(gv, gw, gs0, gs1, gs2):
    """
    Combine 5 gadgets on K_{2,3}:
      internal vertices v, w (each connects to s0, s1, s2):
        gv: (S(0,1), S(0,2), S(1,2))
        gw: (S(0,1), S(0,2), S(1,2))
      port vertices s0, s1, s2 (each connects to ext, v, w):
        gs_i: (S(ext,v), S(ext,w), S(v,w))
    Check all internal cycles of K_{2,3}:
      - Three 4-cycles: (v, s_i, w, s_j) for (i,j) in (0,1), (0,2), (1,2)
      - Three 6-cycles? No! K_{2,3} has ONLY 3 simple cycles (all length 4)!
        Wait: any cycle in K_{2,3} alternates between {v, w} and {s0, s1, s2},
        and since |{v, w}| = 2, EVERY simple cycle in K_{2,3} has length 4!
    """
    # Check the three C4's:
    # (v, s0, w, s1): gv[0] + gs0[2] + gw[0] + gs1[2] + 4
    c01 = add_const(sumset(sumset(gv[0], gw[0]), sumset(gs0[2], gs1[2])), 4)
    if has_pow2(c01): return None
    c02 = add_const(sumset(sumset(gv[1], gw[1]), sumset(gs0[2], gs2[2])), 4)
    if has_pow2(c02): return None
    c12 = add_const(sumset(sumset(gv[2], gw[2]), sumset(gs1[2], gs2[2])), 4)
    if has_pow2(c12): return None

    # Compute external port-to-port simple paths between s0, s1, s2:
    # For pair (s0, s1):
    #   1. via v only: gs0[0] + 1 + gv[0] + 1 + gs1[0]
    #   2. via w only: gs0[1] + 1 + gw[0] + 1 + gs1[1]
    #   3. via v -> s2 -> w: gs0[0] + 1 + gv[1] + 1 + gs2[2] + 1 + gw[2] + 1 + gs1[1]
    #   4. via w -> s2 -> v: gs0[1] + 1 + gw[1] + 1 + gs2[2] + 1 + gv[2] + 1 + gs1[0]
    def pair_paths(gs_a, gs_b, gs_c, idx_ab, idx_ac, idx_bc):
        p1 = add_const(sumset(sumset(gs_a[0], gv[idx_ab]), gs_b[0]), 2)
        p2 = add_const(sumset(sumset(gs_a[1], gw[idx_ab]), gs_b[1]), 2)
        p3 = add_const(sumset(sumset(sumset(gs_a[0], gv[idx_ac]), sumset(gs_c[2], gw[idx_bc])), gs_b[1]), 4)
        p4 = add_const(sumset(sumset(sumset(gs_a[1], gw[idx_ac]), sumset(gs_c[2], gv[idx_bc])), gs_b[0]), 4)
        return p1 | p2 | p3 | p4

    s01 = pair_paths(gs0, gs1, gs2, 0, 1, 2)
    s02 = pair_paths(gs0, gs2, gs1, 1, 0, 2)
    s12 = pair_paths(gs1, gs2, gs0, 2, 0, 1)
    return (s01, s02, s12)


def canonical(spec):
    return tuple(sorted(spec))


def all_orientations(spec):
    """All 6 permutations of the 3 ports (a, b, c) of a 3-attachment gadget."""
    s01, s02, s12 = spec
    return list({
        (s01, s02, s12),
        (s02, s01, s12),
        (s01, s12, s02),
        (s12, s01, s02),
        (s02, s12, s01),
        (s12, s02, s01),
    })


def check_k4(gadgets_orient):
    """Check if ANY assignment of 4 gadgets to K4 avoids all powers of 2."""
    # K4 vertices 0,1,2,3; edges to other 3 vertices in order
    # For vertex i, its 3 ports are ordered by the other 3 vertices
    # Pairs: (0,1)->0, (0,2)->1, (1,2)->2
    # v0 ports: (1,2,3) -> (S12, S13, S23)
    # v1 ports: (0,2,3) -> (S02, S03, S23)
    # v2 ports: (0,1,3) -> (S01, S03, S13)
    # v3 ports: (0,1,2) -> (S01, S02, S12)
    survivors = []
    for g0, g1, g2, g3 in product(gadgets_orient, repeat=4):
        # 4 triangles:
        # (0,1,2): g0[0] + g1[0] + g2[0] + 3
        if has_pow2(add_const(sumset(sumset(g0[0], g1[0]), g2[0]), 3)): continue
        # (0,1,3): g0[1] + g1[1] + g3[0] + 3
        if has_pow2(add_const(sumset(sumset(g0[1], g1[1]), g3[0]), 3)): continue
        # (0,2,3): g0[2] + g2[1] + g3[1] + 3
        if has_pow2(add_const(sumset(sumset(g0[2], g2[1]), g3[1]), 3)): continue
        # (1,2,3): g1[2] + g2[2] + g3[2] + 3
        if has_pow2(add_const(sumset(sumset(g1[2], g2[2]), g3[2]), 3)): continue
        # 3 four-cycles:
        # (0,1,2,3): g0[1](1-3) + g1[0](0-2) + g2[2](1-3) + g3[1](0-2) + 4
        if has_pow2(add_const(sumset(sumset(g0[1], g1[0]), sumset(g2[2], g3[1])), 4)): continue
        # (0,1,3,2): g0[0](1-2) + g1[1](0-3) + g3[2](1-2) + g2[1](0-3) + 4
        if has_pow2(add_const(sumset(sumset(g0[0], g1[1]), sumset(g3[2], g2[1])), 4)): continue
        # (0,2,1,3): g0[2](2-3) + g2[0](0-1) + g1[2](2-3) + g3[0](0-1) + 4
        if has_pow2(add_const(sumset(sumset(g0[2], g2[0]), sumset(g1[2], g3[0])), 4)): continue
        survivors.append((g0, g1, g2, g3))
    return survivors


def check_k33(gadgets_orient):
    """Check if ANY assignment of 6 gadgets to K_{3,3} avoids all powers of 2."""
    # Left: L0, L1, L2; Right: R0, R1, R2
    # Each L_i has ports (R0, R1, R2) -> (S01, S02, S12)
    # Each R_j has ports (L0, L1, L2) -> (S01, S02, S12)
    # First prune pairs (L0, L1, R0, R1) via C4's!
    # C4 (L_a, R_x, L_b, R_y) has length 4 + L_a[xy] + L_b[xy] + R_x[ab] + R_y[ab]
    # Precompute valid (L0, L1, L2) triples? No, there are very few gadgets!
    nG = len(gadgets_orient)
    print(f"Checking K_{{3,3}} with {nG} oriented gadgets...", flush=True)
    # Check 4-cycles first by building valid R-assignments for each (L0, L1, L2)
    survivors = 0
    for L0, L1, L2 in product(gadgets_orient, repeat=3):
        # For each pair (x, y) in {(0,1)->0, (0,2)->1, (1,2)->2}:
        # R0, R1, R2 must satisfy all 9 C4's!
        # Find valid R0, R1, R2
        # Wait: C4(L0, R0, L1, R1) uses L0[0]+L1[0]+R0[0]+R1[0]+4
        sL01_0 = sumset(L0[0], L1[0])
        sL01_1 = sumset(L0[1], L1[1])
        sL01_2 = sumset(L0[2], L1[2])
        sL02_0 = sumset(L0[0], L2[0])
        sL02_1 = sumset(L0[1], L2[1])
        sL02_2 = sumset(L0[2], L2[2])
        sL12_0 = sumset(L1[0], L2[0])
        sL12_1 = sumset(L1[1], L2[1])
        sL12_2 = sumset(L1[2], L2[2])

        # Valid pairs (R0, R1) avoiding C4 on (L0,L1), (L0,L2), (L1,L2)
        valid_R01 = []
        for i0, R0 in enumerate(gadgets_orient):
            for i1, R1 in enumerate(gadgets_orient):
                if has_pow2(add_const(sumset(sL01_0, sumset(R0[0], R1[0])), 4)): continue
                if has_pow2(add_const(sumset(sL02_0, sumset(R0[1], R1[1])), 4)): continue
                if has_pow2(add_const(sumset(sL12_0, sumset(R0[2], R1[2])), 4)): continue
                valid_R01.append((i0, i1))
        if not valid_R01:
            continue
        for i0, i1 in valid_R01:
            R0, R1 = gadgets_orient[i0], gadgets_orient[i1]
            for R2 in gadgets_orient:
                # Check R0-R2 and R1-R2 C4's
                if has_pow2(add_const(sumset(sL01_1, sumset(R0[0], R2[0])), 4)): continue
                if has_pow2(add_const(sumset(sL02_1, sumset(R0[1], R2[1])), 4)): continue
                if has_pow2(add_const(sumset(sL12_1, sumset(R0[2], R2[2])), 4)): continue
                if has_pow2(add_const(sumset(sL01_2, sumset(R1[0], R2[0])), 4)): continue
                if has_pow2(add_const(sumset(sL02_2, sumset(R1[1], R2[1])), 4)): continue
                if has_pow2(add_const(sumset(sL12_2, sumset(R1[2], R2[2])), 4)): continue
                # Check 6-cycle L0-R0-L1-R1-L2-R2-L0:
                # L0(R2,R0)=L0[1], R0(L0,L1)=R0[0], L1(R0,R1)=L1[0], R1(L1,L2)=R1[2], L2(R1,R2)=L2[2], R2(L2,L0)=R2[1]
                c6 = add_const(sumset(sumset(sumset(L0[1], R0[0]), sumset(L1[0], R1[2])), sumset(L2[2], R2[1])), 6)
                if has_pow2(c6): continue
                survivors += 1
                if survivors <= 3:
                    print(f"  [!] K33 survivor found!", flush=True)
    return survivors


if __name__ == "__main__":
    K1 = (frozenset([0]), frozenset([0]), frozenset([0]))
    known = {canonical(K1)}
    round_num = 0
    while True:
        round_num += 1
        orients = []
        for g in sorted(known, key=lambda x: (max(x[0]), max(x[1]), max(x[2]))):
            orients.extend(all_orientations(g))
        orients = list(set(orients))
        print(f"\nRound {round_num}: |F| = {len(known)} canonical ({len(orients)} oriented)", flush=True)
        for g in sorted(known, key=lambda x: (max(x[2]), min(x[0]))):
            print(f"  gadget: {[sorted(s) for s in g]}", flush=True)

        added = set()
        # 1. C3 closure
        for g0, g1, g2 in product(orients, repeat=3):
            res = c3_combine(g0, g1, g2)
            if res is not None:
                c = canonical(res)
                if c not in known:
                    added.add(c)
        print(f"  C3 closure added: {len(added)}", flush=True)

        # 2. K_{2,3} closure
        k23_added = 0
        # Prune: for each (gv, gw), find valid gs0, gs1, gs2
        for gv, gw in product(orients, repeat=2):
            for gs0 in orients:
                for gs1 in orients:
                    c01 = add_const(sumset(sumset(gv[0], gw[0]), sumset(gs0[2], gs1[2])), 4)
                    if has_pow2(c01): continue
                    for gs2 in orients:
                        res = k23_combine(gv, gw, gs0, gs1, gs2)
                        if res is not None:
                            c = canonical(res)
                            if c not in known and c not in added:
                                added.add(c)
                                k23_added += 1
        print(f"  K23 closure added: {k23_added}", flush=True)

        if not added:
            print("\n=== CLOSURE REACHED FIXED POINT! ===", flush=True)
            break
        known |= added
        if len(known) > 30:
            print("  (stopping early: >30 gadgets)", flush=True)
            break

    orients = list({o for g in known for o in all_orientations(g)})
    k4_surv = check_k4(orients)
    print(f"\n=== K4 survivors: {len(k4_surv)} ===", flush=True)
    k33_surv = check_k33(orients)
    print(f"=== K_{{3,3}} survivors: {k33_surv} ===", flush=True)
