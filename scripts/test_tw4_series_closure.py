#!/usr/bin/env python3
"""
Inspect the 7 canonical 4-attachment {C4, C8, C16, C32}-free states from test_tw4_closure.py,
AND test:
1. Closing any state (or gluing two states across all 4 ports): does EVERY 4-port closure hit {4, 8, 16, 32}?
2. Adding SERIES composition of two 4-attachment gadgets (gluing ports 2,3 of G1 to ports 0,1 of G2):
   does the closure STILL converge to a finite fixed point F_4?!
"""
from test_tw4_closure import POW2_MASK, MASK32, add_masks, canonical_state, apply_edge_op
from itertools import permutations

def permute_state(st, p):
    s_cur, d_cur = st
    pair_idx = {(0,1):0,(1,0):0,(0,2):1,(2,0):1,(0,3):2,(3,0):2,
                (1,2):3,(2,1):3,(1,3):4,(3,1):4,(2,3):5,(3,2):5}
    ps = tuple(s_cur[pair_idx[(p[a], p[b])]] for a, b in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
    def d_idx(a, b):
        if (a == 0 and b == 1) or (a == 1 and b == 0) or (a == 2 and b == 3) or (a == 3 and b == 2): return 0
        if (a == 0 and b == 2) or (a == 2 and b == 0) or (a == 1 and b == 3) or (a == 3 and b == 1): return 1
        return 2
    pd = (d_cur[d_idx(p[0], p[1])], d_cur[d_idx(p[0], p[2])], d_cur[d_idx(p[0], p[3])])
    return ps, pd

def series_compose(st1, st2):
    """
    Glue ports (2, 3) of G1 to ports (0, 1) of G2 via 2 bridge edges (length +1 each):
    New ports are (0, 1) from G1 and (2', 3') = (2, 3) from G2!
    Check internal cycles created: s23(G1) + s01(G2) + 2!
    """
    a01, a02, a03, a12, a13, a23 = st1[0]
    da01_23, da02_13, da03_12 = st1[1]
    b01, b02, b03, b12, b13, b23 = st2[0]
    db01_23, db02_13, db03_12 = st2[1]

    # Internal cycle across the 2 glued edges:
    cyc = add_masks(a23, b01, shift=2)
    if (cyc & POW2_MASK) != 0:
        return None

    # New single-path masks:
    # 0-1: stays in G1 (a01) OR crosses into G2 via 2-0..1-3 (da02_13 + b01 + 2, da03_12 + b01 + 2)
    ns01 = (a01 | add_masks(da02_13 | da03_12, b01, shift=2)) & MASK32
    # 2'-3': stays in G2 (b23) OR crosses into G1 via 0-2..3-1
    ns23 = (b23 | add_masks(db02_13 | db03_12, a23, shift=2)) & MASK32
    # 0-2': 0->2 (G1) + 1 + 0->2 (G2), OR 0->3 (G1) + 1 + 1->2 (G2)
    ns02 = (add_masks(a02, b02, shift=1) | add_masks(a03, b12, shift=1)) & MASK32
    ns03 = (add_masks(a02, b03, shift=1) | add_masks(a03, b13, shift=1)) & MASK32
    ns12 = (add_masks(a12, b02, shift=1) | add_masks(a13, b12, shift=1)) & MASK32
    ns13 = (add_masks(a12, b03, shift=1) | add_masks(a13, b13, shift=1)) & MASK32

    # New double-path masks:
    # (01 | 2'3'): independent (a01 + b23)
    nd01_23 = add_masks(a01, b23, shift=0) & MASK32
    # (02' | 13'): (02|13 in G1) + (02|13 in G2) + 2, OR (03|12 in G1) + (03|12 in G2) + 2
    nd02_13 = (add_masks(da02_13, db02_13, shift=2) | add_masks(da03_12, db03_12, shift=2)) & MASK32
    # (03' | 12'): (02|13 in G1) + (03|12 in G2) + 2, OR (03|12 in G1) + (02|13 in G2) + 2
    nd03_12 = (add_masks(da02_13, db03_12, shift=2) | add_masks(da03_12, db02_13, shift=2)) & MASK32

    return (ns01, ns02, ns03, ns12, ns13, ns23), (nd01_23, nd02_13, nd03_12)

def glue_all4_hits_pow2(st1, st2):
    """Glue ports 0,1,2,3 of G1 to 0,1,2,3 of G2 (4 bridge edges, +1 each). Check if ANY cycle hits {4,8,16,32}."""
    s1, d1 = st1
    s2, d2 = st2
    # Single-pair cycles: s1[i] + s2[i] + 2
    for i in range(6):
        if (add_masks(s1[i], s2[i], shift=2) & POW2_MASK) != 0:
            return True
    # Double-pair cycles: (01|23 in G1) with (02|13 or 03|12 in G2) + 4!
    for i in range(3):
        for j in range(3):
            if i != j:
                if (add_masks(d1[i], d2[j], shift=4) & POW2_MASK) != 0:
                    return True
    return False

if __name__ == "__main__":
    # Start from single edge (u, v) with 2 half-edges at u and 2 at v
    base_s = (1 << 0, 1 << 1, 1 << 1, 1 << 1, 1 << 1, 1 << 0)
    base_d = (1 << 0, 0, 0)
    states = {canonical_state(base_s, base_d)}

    # Also test adding rungs AND series composition!
    for rnd in range(1, 6):
        cur_list = list(states)
        new_states = set()
        # 1. Rung op on all states
        for st in cur_list:
            for p in [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)]:
                res = apply_edge_op(*permute_state(st, p))
                if res is not None:
                    cst = canonical_state(*res)
                    if cst not in states: new_states.add(cst)
        # 2. Series compose pairs (cap if growing fast)
        if len(cur_list) <= 80:
            # Generate 6 distinct (2,3)-pair orientations of each state
            orients = []
            for st in cur_list:
                seen_o = set()
                for p in permutations(range(4)):
                    pst = permute_state(st, p)
                    if pst not in seen_o:
                        seen_o.add(pst); orients.append(pst)
            for i in range(min(len(orients), 120)):
                for j in range(i, min(len(orients), 120)):
                    res = series_compose(orients[i], orients[j])
                    if res is not None:
                        cst = canonical_state(*res)
                        if cst not in states: new_states.add(cst)
        states |= new_states
        print(f"Round {rnd} (rung + series): +{len(new_states)} -> total {len(states)} canonical 4-att states", flush=True)
        if not new_states or len(states) > 1000:
            break

    # Check 4-port closure on the rung-only 7 states!
    rung_states = {canonical_state(base_s, base_d)}
    front = list(rung_states)
    while front:
        ns = set()
        for st in front:
            for p in [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)]:
                res = apply_edge_op(*permute_state(st, p))
                if res is not None:
                    cst = canonical_state(*res)
                    if cst not in rung_states: ns.add(cst)
        rung_states |= ns; front = list(ns)
    print(f"\nChecking 4-port closure of ALL pairs of the {len(rung_states)} rung-closed states:")
    rung_list = list(rung_states)
    survivors = 0
    total_pairs = 0
    for i in range(len(rung_list)):
        for j in range(i, len(rung_list)):
            for p in permutations(range(4)):
                total_pairs += 1
                if not glue_all4_hits_pow2(rung_list[i], permute_state(rung_list[j], p)):
                    survivors += 1
    print(f"  4-port closures tested: {total_pairs}, survivors avoiding {{4,8,16,32}}: {survivors}")
