#!/usr/bin/env python3
"""
Task 2: Test whether the {C4, C8, C16, C32}-free 4-attachment cubic gadget spectrum closure
(the tw=4 analogue of Proposition 5's 9-gadget tw<=3 closure!) stays finite or explodes!

A 4-attachment cubic gadget G has 4 boundary ports {0, 1, 2, 3} of degree 1 (so attaching them
to external edges makes a cubic graph; equivalently 4 degree-2 ports if they have 1 internal edge each —
actually in a 4-edge-cut, each boundary vertex has 1 external edge and 2 internal edges!).
Wait: in a 4-edge-cut of a cubic graph, there are 4 half-edges leaving the gadget:
  - A simple cycle entering and leaving the gadget ONCE uses 2 of the 4 half-edges (6 pairs: ab, ac, ad, bc, bd, cd).
  - A simple cycle entering and leaving the gadget TWICE uses ALL 4 half-edges in 2 vertex-disjoint paths
    (3 pairings: ab|cd, ac|bd, ad|bc), contributing the SUM of the two path lengths!
For each gadget, track its exact 6 single-path bitmasks (lengths 0..32) + 3 double-path sum bitmasks (lengths 0..32),
forbidding internal C4, C8, C16, C32.

Test closure under the elementary tw=4 cubic extension:
  - Glue a single degree-3 vertex v to 2 of the 4 half-edges (say 0 and 1), creating a new half-edge 0'
    and leaving 2, 3 unchanged (wait: that reduces 4 half-edges to 3! To stay at 4 half-edges,
    glue a 2-vertex K_2 (edge uv) where u connects to 0, 1 and v has 2 new half-edges? No, u has deg 3 -> 0,1,v,
    and v has deg 3 -> u, new0, new1! That's a 2-vertex 4-to-4 operation: a K_2-bridge!).
  - Also glue two 4-attachment gadgets across 2 half-edges (series composition)!
Measure the exact number of canonical {C4, C8, C16, C32}-free 4-attachment states at each round!
"""

POW2_MASK = (1 << 4) | (1 << 8) | (1 << 16) | (1 << 32)
MASK32 = (1 << 33) - 1

def add_masks(m1, m2, shift=0):
    res = 0
    for l1 in range(33):
        if (m1 >> l1) & 1:
            res |= (m2 << (l1 + shift))
    return res & MASK32

def canonical_state(single, double):
    """Canonicalize (6 single masks, 3 double masks) under S_4 port permutations."""
    # single indexed by (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
    # double indexed by (01|23), (02|13), (03|12)
    from itertools import permutations
    pair_idx = {(0,1):0,(1,0):0,(0,2):1,(2,0):1,(0,3):2,(3,0):2,
                (1,2):3,(2,1):3,(1,3):4,(3,1):4,(2,3):5,(3,2):5}
    best = None
    for p in permutations(range(4)):
        ns = tuple(single[pair_idx[(p[a], p[b])]] for a, b in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
        # Double pairings: (p[0],p[1])|(p[2],p[3]) -> identify which of 0,1,2 it is
        def d_idx(a, b):
            if (a == 0 and b == 1) or (a == 1 and b == 0) or (a == 2 and b == 3) or (a == 3 and b == 2): return 0
            if (a == 0 and b == 2) or (a == 2 and b == 0) or (a == 1 and b == 3) or (a == 3 and b == 1): return 1
            return 2
        nd = (double[d_idx(p[0], p[1])], double[d_idx(p[0], p[2])], double[d_idx(p[0], p[3])])
        st = (ns, nd)
        if best is None or st < best:
            best = st
    return best

def apply_edge_op(single, double):
    """
    Attach a new edge (u, v) to ports 0 and 1 of the gadget:
    - Wait: in a cubic graph, attaching a single vertex u to ports 0 and 1 leaves 1 new half-edge from u (3-att).
    - Attaching a K_2 = (u, v) where u attaches to port 0, v attaches to port 1, and u, v each expose 1 new port (0', 1')
      is literally adding a rung (0', 1') across ports 0 and 1! (A ladder rung!)
    Let's compute the exact new state after adding a rung (0' -- 1') attached to old ports 0 and 1:
      - Old port 0 connects to 0' (edge of length 1); old port 1 connects to 1' (edge of length 1); edge (0', 1') of length 1!
      - Internal cycles created: any path between old 0 and old 1 of length L creates a cycle of length L + 3!
        Wait: if old 0 and old 1 have a path of length L, then 0' - 0 - ... - 1 - 1' - 0' has length L + 3!
    """
    s01, s02, s03, s12, s13, s23 = single
    d01_23, d02_13, d03_12 = double
    # Check internal pow2 cycle: s01 shifted by +3!
    if ((s01 << 3) & POW2_MASK) != 0:
        return None
    # New single-path masks between {0', 1', 2, 3}:
    # 0'-1': direct edge (len 1) OR 0'-0-...-1-1' (s01 + 2)
    ns01 = (1 << 1) | ((s01 << 2) & MASK32)
    # 0'-2: 0'-0-...-2 (s02 + 1) OR 0'-1'-1-...-2 (s12 + 2)
    ns02 = ((s02 << 1) | (s12 << 2)) & MASK32
    ns03 = ((s03 << 1) | (s13 << 2)) & MASK32
    ns12 = ((s12 << 1) | (s02 << 2)) & MASK32
    ns13 = ((s13 << 1) | (s03 << 2)) & MASK32
    # 2-3: stays inside G (s23) OR goes 2-...-0-0'-1'-1-...-3 (d02_13 + 3) OR 2-...-1-1'-0'-0-...-3 (d03_12 + 3)
    ns23 = (s23 | (d02_13 << 3) | (d03_12 << 3)) & MASK32

    # New double-path masks:
    # (0'1' | 23): direct edge (0'1', len 1) + s23, OR (0'-0-...-1-1' + 2-...-3) = d01_23 + 2
    nd01_23 = ((s23 << 1) | (d01_23 << 2)) & MASK32
    # (0'2 | 1'3): (0'-0-...-2 + 1'-1-...-3) = d02_13 + 2 (cannot use rung 0'-1' since both 0' and 1' are endpoints!)
    nd02_13 = (d02_13 << 2) & MASK32
    # (0'3 | 1'2): d03_12 + 2
    nd03_12 = (d03_12 << 2) & MASK32

    return (ns01, ns02, ns03, ns12, ns13, ns23), (nd01_23, nd02_13, nd03_12)

if __name__ == "__main__":
    # Base state: two disjoint edges (0--1) and (2--3)? No, 4 isolated ports = 2 disjoint K_1's?
    # Start from K_2 x K_2? Start from 2 disjoint edges: 0--1 (len 1) and 2--3 (len 1), d01_23 = len 2!
    # Wait: even simpler, start from 4 half-edges of two disjoint vertices:
    # Actually start from a single edge e=(u,v) with 2 half-edges at u (0,1) and 2 half-edges at v (2,3):
    # Path lengths (vertex-disjoint): 0-1: len 0 (same vertex u!), 2-3: len 0 (same vertex v!),
    # 0-2, 0-3, 1-2, 1-3: len 1! d01_23 = len 0 (0-1 at u, 2-3 at v), d02_13 = 0, d03_12 = 0!
    base_s = (1 << 0, 1 << 1, 1 << 1, 1 << 1, 1 << 1, 1 << 0)
    base_d = (1 << 0, 0, 0)
    from itertools import permutations

    states = {canonical_state(base_s, base_d)}
    frontier = list(states)
    print(f"Round 0: {len(states)} canonical 4-att states", flush=True)
    for rnd in range(1, 10):
        new_states = set()
        for st in frontier:
            s_cur, d_cur = st
            # Apply rung across ALL 6 pairs of ports (by permuting)
            pair_idx = {(0,1):0,(1,0):0,(0,2):1,(2,0):1,(0,3):2,(3,0):2,
                        (1,2):3,(2,1):3,(1,3):4,(3,1):4,(2,3):5,(3,2):5}
            for p in [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)]:
                ps = tuple(s_cur[pair_idx[(p[a], p[b])]] for a, b in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
                def d_idx(a, b):
                    if (a == 0 and b == 1) or (a == 1 and b == 0) or (a == 2 and b == 3) or (a == 3 and b == 2): return 0
                    if (a == 0 and b == 2) or (a == 2 and b == 0) or (a == 1 and b == 3) or (a == 3 and b == 1): return 1
                    return 2
                pd = (d_cur[d_idx(p[0], p[1])], d_cur[d_idx(p[0], p[2])], d_cur[d_idx(p[0], p[3])])
                res = apply_edge_op(ps, pd)
                if res is not None:
                    cst = canonical_state(*res)
                    if cst not in states:
                        new_states.add(cst)
        states |= new_states
        frontier = list(new_states)
        print(f"Round {rnd}: +{len(new_states)} new -> total {len(states)} canonical 4-att states", flush=True)
        if not frontier or len(states) > 5000:
            break
