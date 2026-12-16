#!/usr/bin/env python3
"""
COMPLETE EXACT CLOSURE & BASE CHECK for ALL 3-connected cubic graphs of treewidth <= 3!
Operations:
  1. C3-expansion (+2 vertices)
  2. K_{2,3}-expansion (+4 vertices)
  3. (Q3 - v)-expansion (+6 vertices)
Base graphs:
  K4, K_{3,3}, Q3.
"""
from itertools import product
from prove_tw3_cubic_erdos_gyarfas import (
    POW2, sumset, add_const, has_pow2, c3_combine, k23_combine,
    canonical, all_orientations, check_k4, check_k33
)


def q3_minus_v_check(orients):
    """
    Q3 - v has 7 vertices:
      center s1 (deg 3): neighbors v1, v2, v3
      v1 (deg 3): neighbors s1, s2, s3
      v2 (deg 3): neighbors s1, s2, x
      v3 (deg 3): neighbors s1, s3, x
      ports s2 (ext0, v1, v2), s3 (ext1, v1, v3), x (ext2, v2, v3)
    Check if ANY assignment of 7 gadgets from `orients` avoids all powers of 2
    on the three C4's and three C6's of Q3 - v!
    Notice:
      C4_12 = (s1, v1, s2, v2): s1(v1,v2)=gs1[0], v1(s1,s2)=gv1[0], s2(v1,v2)=gs2[2], v2(s1,s2)=gv2[0]
      C4_13 = (s1, v1, s3, v3): s1(v1,v3)=gs1[1], v1(s1,s3)=gv1[1], s3(v1,v3)=gs3[2], v3(s1,s3)=gv3[0]
      C4_23 = (s1, v2, x,  v3): s1(v2,v3)=gs1[2], v2(s1,x )=gv2[1], x (v2,v3)=gx [2], v3(s1,x )=gv3[1]
      C6_outer = (v1, s2, v2, x, v3, s3): v1(s2,s3)=gv1[2], s2(v1,v2)=gs2[2], v2(s2,x)=gv2[2],
                                          x(v2,v3)=gx[2], v3(s3,x)=gv3[2], s3(v1,v3)=gs3[2]
    """
    # Precompute valid (gs1, gv1, gv2, gs2) for C4_12
    # Actually let's filter step by step:
    # For each gs1, find valid (gv1, gv2, gv3) such that there exist gs2, gs3, gx avoiding C4_12, C4_13, C4_23, and C6_outer!
    survivors = []
    # For fast pruning, precompute for each pair (a, b) of frozensets whether there exists g in orients with 4 + a + b + g[2] avoiding POW2
    # Wait: |orients| = 9, so 9^4 = 6561! Super tiny!
    for gs1 in orients:
        # Build valid pairs (gv1, gv2) -> list of valid gs2
        valid_12 = {}
        for i1, gv1 in enumerate(orients):
            for i2, gv2 in enumerate(orients):
                base = add_const(sumset(gs1[0], sumset(gv1[0], gv2[0])), 4)
                ok_s2 = [gs2 for gs2 in orients if not has_pow2(sumset(base, gs2[2]))]
                if ok_s2:
                    valid_12[(i1, i2)] = ok_s2
        valid_13 = {}
        for i1, gv1 in enumerate(orients):
            for i3, gv3 in enumerate(orients):
                base = add_const(sumset(gs1[1], sumset(gv1[1], gv3[0])), 4)
                ok_s3 = [gs3 for gs3 in orients if not has_pow2(sumset(base, gs3[2]))]
                if ok_s3:
                    valid_13[(i1, i3)] = ok_s3
        valid_23 = {}
        for i2, gv2 in enumerate(orients):
            for i3, gv3 in enumerate(orients):
                base = add_const(sumset(gs1[2], sumset(gv2[1], gv3[1])), 4)
                ok_x = [gx for gx in orients if not has_pow2(sumset(base, gx[2]))]
                if ok_x:
                    valid_23[(i2, i3)] = ok_x

        for (i1, i2), ok_s2 in valid_12.items():
            for i3 in range(len(orients)):
                if (i1, i3) not in valid_13 or (i2, i3) not in valid_23:
                    continue
                gv1, gv2, gv3 = orients[i1], orients[i2], orients[i3]
                # Check C6_outer and the three C6's through s1!
                # Actually C6_outer = 6 + gv1[2] + gv2[2] + gv3[2] + gs2[2] + gs3[2] + gx[2]
                v_sum = add_const(sumset(sumset(gv1[2], gv2[2]), gv3[2]), 6)
                for gs2 in ok_s2:
                    s_a = sumset(v_sum, gs2[2])
                    for gs3 in valid_13[(i1, i3)]:
                        s_b = sumset(s_a, gs3[2])
                        for gx in valid_23[(i2, i3)]:
                            if has_pow2(sumset(s_b, gx[2])):
                                continue
                            # Also check the 3 C6's of Q3-v passing through s1?
                            # Wait: (s1, v1, s2, v2, x, v3) has length 6!
                            # s1(v1,v3)=gs1[1], v1(s1,s2)=gv1[0], s2(v1,v2)=gs2[2], v2(s2,x)=gv2[2], x(v2,v3)=gx[2], v3(s1,x)=gv3[1]
                            c6_1 = add_const(sumset(sumset(sumset(gs1[1], gv1[0]), sumset(gs2[2], gv2[2])), sumset(gx[2], gv3[1])), 6)
                            if has_pow2(c6_1): continue
                            # (s1, v1, s3, v3, x, v2):
                            c6_2 = add_const(sumset(sumset(sumset(gs1[0], gv1[1]), sumset(gs3[2], gv3[2])), sumset(gx[2], gv2[1])), 6)
                            if has_pow2(c6_2): continue
                            # (s1, v2, s2, v1, s3, v3):
                            c6_3 = add_const(sumset(sumset(sumset(gs1[2], gv2[0]), sumset(gs2[2], gv1[2])), sumset(gs3[2], gv3[0])), 6)
                            if has_pow2(c6_3): continue
                            survivors.append((gs1, gv1, gv2, gv3, gs2, gs3, gx))
    return survivors


if __name__ == "__main__":
    # Start from the 5 canonical gadgets of C3 + K_{2,3} closure
    K1 = (frozenset([0]), frozenset([0]), frozenset([0]))
    known = {canonical(K1)}
    while True:
        orients = list({o for g in known for o in all_orientations(g)})
        added = set()
        for g0, g1, g2 in product(orients, repeat=3):
            res = c3_combine(g0, g1, g2)
            if res is not None and canonical(res) not in known:
                added.add(canonical(res))
        for gv, gw in product(orients, repeat=2):
            for gs0 in orients:
                for gs1 in orients:
                    if has_pow2(add_const(sumset(sumset(gv[0], gw[0]), sumset(gs0[2], gs1[2])), 4)):
                        continue
                    for gs2 in orients:
                        res = k23_combine(gv, gw, gs0, gs1, gs2)
                        if res is not None and canonical(res) not in known:
                            added.add(canonical(res))
        if not added:
            break
        known |= added

    orients = list({o for g in known for o in all_orientations(g)})
    print(f"|F| = {len(known)} canonical ({len(orients)} oriented)", flush=True)
    q3mv_surv = q3_minus_v_check(orients)
    print(f"=== (Q3 - v) survivors (hence ALSO Q3 base survivors!): {len(q3mv_surv)} ===", flush=True)

    # Also test with ONLY {4, 8, 16, 32} and ONLY {4, 8, 16}
    import prove_tw3_cubic_erdos_gyarfas as base_mod
    for label, pset in [("{4, 8, 16, 32}", {4, 8, 16, 32}), ("{4, 8, 16}", {4, 8, 16})]:
        base_mod.POW2 = pset
        POW2.clear(); POW2.update(pset)
        known2 = {canonical(K1)}
        while True:
            o2 = list({o for g in known2 for o in all_orientations(g)})
            a2 = set()
            for g0, g1, g2 in product(o2, repeat=3):
                r = c3_combine(g0, g1, g2)
                if r is not None and canonical(r) not in known2:
                    a2.add(canonical(r))
            for gv, gw in product(o2, repeat=2):
                for gs0 in o2:
                    for gs1 in o2:
                        if has_pow2(add_const(sumset(sumset(gv[0], gw[0]), sumset(gs0[2], gs1[2])), 4)):
                            continue
                        for gs2 in o2:
                            r = k23_combine(gv, gw, gs0, gs1, gs2)
                            if r is not None and canonical(r) not in known2:
                                a2.add(canonical(r))
            if not a2 or len(known2) > 20:
                break
            known2 |= a2
        o2 = list({o for g in known2 for o in all_orientations(g)})
        k4s = len(check_k4(o2))
        k33s = check_k33(o2)
        q3s = len(q3_minus_v_check(o2))
        print(f"POW2={label}: |F|={len(known2)} (oriented={len(o2)}), K4={k4s}, K33={k33s}, Q3-v={q3s}", flush=True)
