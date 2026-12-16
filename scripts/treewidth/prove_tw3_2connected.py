#!/usr/bin/env python3
"""
Compute ALL {C4, C8, C16, C32}-free 2-attachment spectra S_{K - e}(u, v)
where K is a 3-connected cubic graph of treewidth <= 3 (expanded from K4, K33, Q3
by the 5 canonical gadgets F = {K1, C3, G7_sym, G7_tri, G15}) and e = uv is an edge of K!
"""
from itertools import product
from prove_tw3_cubic_erdos_gyarfas import (
    sumset, add_const, c3_combine, k23_combine, canonical, all_orientations
)

POW2 = {4, 8, 16, 32}

def has_p2(S):
    return any(x in POW2 for x in S)

def build_F():
    K1 = (frozenset([0]), frozenset([0]), frozenset([0]))
    known = {canonical(K1)}
    while True:
        o = list({x for g in known for x in all_orientations(g)})
        a = set()
        for g0, g1, g2 in product(o, repeat=3):
            r = c3_combine(g0, g1, g2)
            if r is not None and not has_p2(add_const(sumset(sumset(g0[2], g1[2]), g2[2]), 3)):
                # Note c3_combine uses module POW2, so recheck
                if canonical(r) not in known:
                    a.add(canonical(r))
        for gv, gw in product(o, repeat=2):
            for gs0 in o:
                for gs1 in o:
                    if has_p2(add_const(sumset(sumset(gv[0], gw[0]), sumset(gs0[2], gs1[2])), 4)):
                        continue
                    for gs2 in o:
                        r = k23_combine(gv, gw, gs0, gs1, gs2)
                        if r is not None and canonical(r) not in known:
                            a.add(canonical(r))
        if not a:
            break
        known |= a
    return list({x for g in known for x in all_orientations(g)})


def check_k4_minus_e(orients):
    """K4 minus edge (0, 1).
    Remaining cycles in K4 - (0,1):
      T_023 = (0,2,3): g0[2] + g2[1] + g3[1] + 3
      T_123 = (1,2,3): g1[2] + g2[2] + g3[2] + 3
      C_0213 = (0,2,1,3): g0[2] + g2[0] + g1[2] + g3[0] + 4  (WAIT: does (0,2,1,3) use (0,1)? NO!)
    Wait: in K4 - (0,1), edge (0,1) is deleted, so v0 has ports (2,3) -> internal S(2,3)=g0[2]
    Wait: v0's external port is port 1 (the deleted edge (0,1)), so its internal ports are 2 and 3!
    Paths from 0 to 1 in K4 - (0,1):
      0 -> 2 -> 1: g0[0](1-2) + 1 + g2[0](0-1) + 1 + g1[0](0-2)  ... wait: let's index carefully!
      v0 ports: (to_1=ext0, to_2, to_3) -> g0 = (S(ext0,2), S(ext0,3), S(2,3))
      v1 ports: (to_0=ext1, to_2, to_3) -> g1 = (S(ext1,2), S(ext1,3), S(2,3))
      v2 ports: (to_0, to_1, to_3)      -> g2 = (S(0,1), S(0,3), S(1,3))
      v3 ports: (to_0, to_1, to_2)      -> g3 = (S(0,1), S(0,2), S(1,2))
    Cycles avoiding edge (0,1):
      (0,2,3): g0[2] + g2[1] + g3[1] + 3
      (1,2,3): g1[2] + g2[2] + g3[2] + 3
      (0,2,1,3): g0[2] + g2[0] + g1[2] + g3[0] + 4
    Paths from ext0 to ext1:
      0-2-1: g0[0] + g2[0] + g1[0] + 2
      0-3-1: g0[1] + g3[0] + g1[1] + 2
      0-2-3-1: g0[0] + g2[1] + g3[2] + g1[1] + 3
      0-3-2-1: g0[1] + g3[1] + g2[2] + g1[0] + 3
    """
    specs = set()
    fail_ratio2 = 0
    for g0, g1, g2, g3 in product(orients, repeat=4):
        if has_p2(add_const(sumset(sumset(g0[2], g2[1]), g3[1]), 3)): continue
        if has_p2(add_const(sumset(sumset(g1[2], g2[2]), g3[2]), 3)): continue
        if has_p2(add_const(sumset(sumset(g0[2], g2[0]), sumset(g1[2], g3[0])), 4)): continue
        p1 = add_const(sumset(sumset(g0[0], g2[0]), g1[0]), 2)
        p2 = add_const(sumset(sumset(g0[1], g3[0]), g1[1]), 2)
        p3 = add_const(sumset(sumset(g0[0], g2[1]), sumset(g3[2], g1[1])), 3)
        p4 = add_const(sumset(sumset(g0[1], g3[1]), sumset(g2[2], g1[0])), 3)
        S = sorted(p1 | p2 | p3 | p4)
        # Check if S contains a solid interval [c, d] with d >= 2c
        c = S[0]; prev = S[0]; ok = False
        for x in S[1:] + [None]:
            if x == prev + 1:
                prev = x
            else:
                if prev >= 2 * c:
                    ok = True
                if x is not None:
                    c = prev = x
        if not ok:
            fail_ratio2 += 1
        specs.add((tuple(S), ok))
    print(f"K4 - e: {len(specs)} distinct {POW2}-free 2-att spectra, fail(solid d>=2c) = {fail_ratio2}")
    for S, ok in sorted(specs)[:10]:
        print(f"  ok={ok}: S={list(S)}")


def check_k33_minus_e(orients):
    """K_{3,3} minus edge (L0, R0).
    Remaining 4-cycles (all 9 except the 4 using (L0, R0)):
      Uses (L0, R0): (L0,R0,L1,R1), (L0,R0,L1,R2), (L0,R0,L2,R1), (L0,R0,L2,R2).
      Avoids (L0, R0) (5 four-cycles!):
        (L0,R1,L1,R2), (L0,R1,L2,R2),
        (L1,R0,L2,R1), (L1,R0,L2,R2), (L1,R1,L2,R2).
      Also 6-cycles avoiding (L0, R0):
        (L0,R1,L1,R0,L2,R2) and (L0,R2,L1,R0,L2,R1)!
    """
    surv = 0
    for L0, L1, L2 in product(orients, repeat=3):
        # First check R1, R2 on (L0,L1), (L0,L2), (L1,L2)
        s01_2 = sumset(L0[2], L1[2])
        s02_2 = sumset(L0[2], L2[2])
        s12_2 = sumset(L1[2], L2[2])
        ok_R12 = []
        for R1 in orients:
            for R2 in orients:
                if has_p2(add_const(sumset(s01_2, sumset(R1[0], R2[0])), 4)): continue
                if has_p2(add_const(sumset(s02_2, sumset(R1[1], R2[1])), 4)): continue
                if has_p2(add_const(sumset(s12_2, sumset(R1[2], R2[2])), 4)): continue
                ok_R12.append((R1, R2))
        if not ok_R12:
            continue
        s12_0 = sumset(L1[0], L2[0])
        s12_1 = sumset(L1[1], L2[1])
        for R1, R2 in ok_R12:
            for R0 in orients:
                if has_p2(add_const(sumset(s12_0, sumset(R0[2], R1[2])), 4)): continue
                if has_p2(add_const(sumset(s12_1, sumset(R0[2], R2[2])), 4)): continue
                # 6-cycle (L0,R1,L1,R0,L2,R2): L0(R2,R1)=L0[2], R1(L0,L1)=R1[0], L1(R1,R0)=L1[0], R0(L1,L2)=R0[2], L2(R0,R2)=L2[1], R2(L2,L0)=R2[1]
                c6a = add_const(sumset(sumset(sumset(L0[2], R1[0]), sumset(L1[0], R0[2])), sumset(L2[1], R2[1])), 6)
                if has_p2(c6a): continue
                c6b = add_const(sumset(sumset(sumset(L0[2], R2[0]), sumset(L1[1], R0[2])), sumset(L2[0], R1[1])), 6)
                if has_p2(c6b): continue
                surv += 1
    print(f"K33 - e: {surv} {POW2}-free survivors")


if __name__ == "__main__":
    o = build_F()
    print(f"|F| oriented = {len(o)}")
    check_k4_minus_e(o)
    check_k33_minus_e(o)
