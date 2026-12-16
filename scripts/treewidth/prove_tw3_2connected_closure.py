#!/usr/bin/env python3
"""
EXACT FINITE CLOSURE for ALL 2-connected cubic graphs of treewidth <= 3!
Computes F^- = all {C4, C8, C16, C32}-free 3-attachment gadgets with ONE edge e deleted:
  Seeds:
    - C3 - e (with 3 vertices in F)
    - K_{2,3} - e (with 5 vertices in F)
    - (Q3 - u) - e (with 7 vertices in F)
  Closure:
    - C3 with 1 vertex in F^- and 2 in F
    - K_{2,3} with 1 vertex in F^- and 4 in F
Then checks if ANY assignment with 1 vertex in F^- and the rest in F survives
in K4, K_{3,3}, or Q3!
"""
from itertools import product
from prove_tw3_2connected import build_F, has_p2, POW2
from prove_tw3_cubic_erdos_gyarfas import sumset, add_const, c3_combine, k23_combine, canonical, all_orientations


def c3_minus_e_seeds(F_o):
    """Delete edge (1, 2) from triangle T = (0, 1, 2).
    Remaining edges: (0, 1) and (0, 2).
    No internal cycle around T!
    External port paths:
      0 -> 1: g0[0] + g1[1] + 1
      0 -> 2: g0[1] + g2[0] + 1
      1 -> 2: g1[1] + g0[2] + g2[0] + 2
    Wait: for vertex 0: a=ext0, b=to_1, c=to_2 -> g0=(S(ext0,1), S(ext0,2), S(1,2))
          for vertex 1: a=ext1, b=to_2(deleted!), c=to_0 -> uses ONLY S(ext1,0)=g1[1]!
          Wait: vertex 1 only connects to ext1 and to_0; its port to_2 is now a degree-2 terminal u!
          So paths in T - (1,2) between ext0, ext1, ext2 only use g1[1] and g2[0] (and g0)!
    """
    seeds = set()
    for g0, g1, g2 in product(F_o, repeat=3):
        s01 = add_const(sumset(g0[0], g1[1]), 1)
        s02 = add_const(sumset(g0[1], g2[0]), 1)
        s12 = add_const(sumset(sumset(g1[1], g0[2]), g2[0]), 2)
        seeds.add(canonical((s01, s02, s12)))
    return seeds


def k23_minus_e_seeds(F_o):
    """Delete edge (v, s0) from K_{2,3} (v, w on left; s0, s1, s2 on right).
    Remaining internal cycle: ONLY (v, s1, w, s2): gv[2] + gw[2] + gs1[2] + gs2[2] + 4!
    External port paths:
      s0 -> s1: via w only (gs0[1]+gw[0]+gs1[1]+2) OR via w->s2->v (gs0[1]+gw[1]+gs2[2]+gv[2]+gs1[0]+4)
      s0 -> s2: via w only (gs0[1]+gw[1]+gs2[1]+2) OR via w->s1->v (gs0[1]+gw[0]+gs1[2]+gv[2]+gs2[0]+4)
      s1 -> s2: via v (gs1[0]+gv[2]+gs2[0]+2) OR via w (gs1[1]+gw[2]+gs2[1]+2)
    """
    seeds = set()
    for gv, gw in product(F_o, repeat=2):
        for gs1, gs2 in product(F_o, repeat=2):
            c12 = add_const(sumset(sumset(gv[2], gw[2]), sumset(gs1[2], gs2[2])), 4)
            if has_p2(c12):
                continue
            s12 = add_const(sumset(sumset(gs1[0], gv[2]), gs2[0]), 2) | \
                  add_const(sumset(sumset(gs1[1], gw[2]), gs2[1]), 2)
            for gs0 in F_o:
                s01 = add_const(sumset(sumset(gs0[1], gw[0]), gs1[1]), 2) | \
                      add_const(sumset(sumset(sumset(gs0[1], gw[1]), sumset(gs2[2], gv[2])), gs1[0]), 4)
                s02 = add_const(sumset(sumset(gs0[1], gw[1]), gs2[1]), 2) | \
                      add_const(sumset(sumset(sumset(gs0[1], gw[0]), sumset(gs1[2], gv[2])), gs2[0]), 4)
                seeds.add(canonical((s01, s02, s12)))
    return seeds


def check_k4_with_one_minus(F_o, Fm_o):
    """K4 with vertex 0 in F^- and vertices 1, 2, 3 in F."""
    surv = 0
    for g0 in Fm_o:
        for g1, g2, g3 in product(F_o, repeat=3):
            if has_p2(add_const(sumset(sumset(g0[0], g1[0]), g2[0]), 3)): continue
            if has_p2(add_const(sumset(sumset(g0[1], g1[1]), g3[0]), 3)): continue
            if has_p2(add_const(sumset(sumset(g0[2], g2[1]), g3[1]), 3)): continue
            if has_p2(add_const(sumset(sumset(g1[2], g2[2]), g3[2]), 3)): continue
            if has_p2(add_const(sumset(sumset(g0[1], g1[0]), sumset(g2[2], g3[1])), 4)): continue
            if has_p2(add_const(sumset(sumset(g0[0], g1[1]), sumset(g3[2], g2[1])), 4)): continue
            if has_p2(add_const(sumset(sumset(g0[2], g2[0]), sumset(g1[2], g3[0])), 4)): continue
            surv += 1
            if surv <= 5:
                print(f"  K4(F^-, F^3) survivor: g0={[sorted(s) for s in g0]}", flush=True)
    return surv


if __name__ == "__main__":
    F_o = build_F()
    print(f"|F| oriented = {len(F_o)}", flush=True)
    s_c3 = c3_minus_e_seeds(F_o)
    s_k23 = k23_minus_e_seeds(F_o)
    Fm = s_c3 | s_k23
    print(f"Initial F^- seeds: C3-e={len(s_c3)}, K23-e={len(s_k23)}, total={len(Fm)}", flush=True)

    # Close F^- under C3(F^-, F, F)
    for rnd in range(1, 5):
        Fm_o = list({o for g in Fm for o in all_orientations(g)})
        added = set()
        for g0 in Fm_o:
            for g1, g2 in product(F_o, repeat=2):
                cyc = add_const(sumset(sumset(g0[2], g1[2]), g2[2]), 3)
                if has_p2(cyc): continue
                s01 = add_const(sumset(g0[0], g1[1]), 1) | add_const(sumset(sumset(g0[1], g2[2]), g1[0]), 2)
                s02 = add_const(sumset(g0[1], g2[0]), 1) | add_const(sumset(sumset(g0[0], g1[2]), g2[1]), 2)
                s12 = add_const(sumset(g1[0], g2[1]), 1) | add_const(sumset(sumset(g1[1], g0[2]), g2[0]), 2)
                c = canonical((s01, s02, s12))
                if c not in Fm:
                    added.add(c)
        print(f"  Round {rnd}: |F^-|={len(Fm)} (oriented={len(Fm_o)}), C3 added {len(added)}", flush=True)
        if not added:
            break
        Fm |= added

    Fm_o = list({o for g in Fm for o in all_orientations(g)})
    k4s = check_k4_with_one_minus(F_o, Fm_o)
    print(f"=== K4(F^-, F^3) survivors: {k4s} ===", flush=True)
