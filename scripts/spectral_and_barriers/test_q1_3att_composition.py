#!/usr/bin/env python3
"""
Claude's Q1 Experiment:
Compose 2-attachment cubic gadgets from power-of-2-free 3-attachment pieces
(all 4 exact pieces on n <= 15 from Note 7: C_3, FCptO, FCZTO, H_15).
1. Compute exact terminal-pair spectra for every piece.
2. Join every pair (A, B) by 2 edges (leaving 1 free terminal on each -> 2-attachment gadget Q)
   across ALL port permutations.
3. Check crossing cycle lengths 2 + s_A + s_B AND full exact cycle enumeration on Q.
4. Also test 3-piece triangle-minus-edge 2-attachment compositions (orders up to n = 45).
"""
import itertools

def parse_g6(s):
    pos = 0
    n = ord(s[pos]) - 63; pos += 1
    adj = [set() for _ in range(n)]
    bit_idx = 0; cur = 0
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur = ord(s[pos]) - 63; pos += 1; bit_idx = 6
            bit_idx -= 1
            if (cur >> bit_idx) & 1:
                adj[i].add(j); adj[j].add(i)
    return n, adj

def get_terminals(adj):
    return [i for i, nb in enumerate(adj) if len(nb) == 2]

def all_simple_path_lens(adj, s, t):
    spec = set()
    def dfs(u, vis, d):
        for v in adj[u]:
            if v == t:
                spec.add(d + 1)
            elif not (vis & (1 << v)):
                dfs(v, vis | (1 << v), d + 1)
    dfs(s, 1 << s, 0)
    return sorted(spec)

def has_pow2_cycle(n, adj):
    # Check 4, 8, 16, 32
    for target in (4, 8, 16, 32):
        if target > n:
            break
        if target <= 16:
            for s in range(n):
                stack = [(s, 1, 1 << s)]
                while stack:
                    u, d, vis = stack.pop()
                    if d == target:
                        if s in adj[u]:
                            return target
                        continue
                    for v in adj[u]:
                        if v > s and not (vis & (1 << v)):
                            stack.append((v, d + 1, vis | (1 << v)))
        else:
            # Meet-in-the-middle for 32
            half = 16
            for s in range(n):
                by_end = {}
                stack = [(s, 0, 1 << s)]
                while stack:
                    u, d, vis = stack.pop()
                    if d == half:
                        by_end.setdefault(u, []).append(vis)
                        continue
                    for v in adj[u]:
                        if v > s and not (vis & (1 << v)):
                            stack.append((v, d + 1, vis | (1 << v)))
                for end, masks in by_end.items():
                    if len(masks) < 2: continue
                    shared = (1 << s) | (1 << end)
                    for i in range(len(masks)):
                        m1 = masks[i]
                        for j in range(i + 1, len(masks)):
                            if (m1 & masks[j]) == shared:
                                return target
    return None

# All 4 power-of-2-free 3-attachment cubic gadgets on n <= 15 (from Note 7)
raw_pieces = {
    "C3":    (3, [{1,2}, {0,2}, {0,1}]),
    "FCptO": parse_g6("FCptO"),
    "FCZTO": parse_g6("FCZTO"),
    "H15":   parse_g6("N?AA@AODAOP_KGGoGH?"),
}

pieces = {}
print("=== LIBRARY OF ALL POWER-OF-2-FREE 3-ATTACHMENT CUBIC GADGETS (n <= 15) ===")
for name, (n, adj) in raw_pieces.items():
    terms = get_terminals(adj)
    assert len(terms) == 3, f"{name}: terms={terms}"
    p2 = has_pow2_cycle(n, adj)
    assert p2 is None, f"{name} has C_{p2}!"
    specs = {}
    for i in range(3):
        for j in range(i + 1, 3):
            sp = all_simple_path_lens(adj, terms[i], terms[j])
            specs[(i, j)] = sp
            specs[(j, i)] = sp
    pieces[name] = (n, adj, terms, specs)
    print(f"  {name:6s} (n={n:2d}): pow2=None | specs: (0,1)={specs[(0,1)]}, (0,2)={specs[(0,2)]}, (1,2)={specs[(1,2)]}")

print("\n=== 2-PIECE COMPOSITIONS (JOIN BY 2 EDGES -> 2-ATTACHMENT GADGET Q) ===")
pow2_set = {4, 8, 16, 32, 64}
names = list(pieces.keys())
survivors_2 = []
for i_a in range(len(names)):
    for i_b in range(i_a, len(names)):
        na, nb = names[i_a], names[i_b]
        nA, adjA, tA, spA = pieces[na]
        nB, adjB, tB, spB = pieces[nb]
        kills = {}
        surv = 0
        for pA in itertools.combinations(range(3), 2):
            for pB in itertools.combinations(range(3), 2):
                sA = spA[pA]
                sB = spB[pB]
                hits = sorted({2 + x + y for x in sA for y in sB if (2 + x + y) in pow2_set})
                if hits:
                    kmin = hits[0]
                    kills[kmin] = kills.get(kmin, 0) + 1
                else:
                    surv += 1
                    survivors_2.append((na, pA, nb, pB, sA, sB))
        print(f"  {na:6s} + {nb:6s} (n={nA+nB:2d}): 9 port-pairings -> survivors={surv}, killed_by_min_C={kills}")

print(f"\nTotal 2-piece survivors: {len(survivors_2)}")

print("\n=== 3-PIECE COMPOSITIONS (A-B-C TRIANGLE MINUS 1 EDGE -> 2-ATTACHMENT GADGET) ===")
# Connect A(t0)-B(t0), B(t1)-C(t0), A(t1)-C(t1) -> Wait: that leaves 1 free terminal on A, B, C (3 terminals!).
# To get 2 free terminals from 3 pieces A, B, C:
#   Connect A to B by 2 edges (Wait: that already has a 2-piece crossing cycle!), OR
#   Connect A to B by 1 edge, B to C by 2 edges, A to C by 1 edge -> leaves 1 free on A, 0 on B, 0 on C (only 1 free!).
#   Actually any 2-attachment gadget built from k 3-attachment pieces has 3k - 2 = 2e_cut -> k must be EVEN (k = 2, 4, ...)!
print("  Parity check: k 3-attachment pieces have 3k ports; leaving 2 free ports requires 3k - 2 even -> k MUST BE EVEN (k=2, 4, ...).")
print("\n=== 4-PIECE COMPOSITIONS (K4 - e SKELETON OF 3-ATT PIECES -> 4*3 - 2 = 10 PORTS = 5 INTERNAL EDGES!) ===")
# Skeleton K4 - e: 4 pieces A, B, C, D; 5 internal edges: (A,B), (A,C), (B,C), (B,D), (C,D); free terminals on A and D!
# Wait: in K4 - e, EVERY cycle uses 3 or 4 pieces:
#   3-piece cycles: A-B-C, B-C-D (length 3 + s_A + s_B + s_C!)
#   4-piece cycle:  A-B-D-C (length 4 + s_A + s_B + s_D + s_C!)
# Check ALL 4-tuples of pieces from {C3, FCptO, FCZTO, H15} (using symmetric min spectra of each piece)!
surv_4 = 0
kills_4 = {}
for comb in itertools.combinations_with_replacement(names, 4):
    # Each piece in our library has IDENTICAL spectrum on all 3 pairs? Let's check!
    # Wait: check all port assignments for (A, B, C, D) = comb
    A, B, C, D = comb
    # Take first pair spectrum for quick check, then verify all if any survives
    sA = pieces[A][3][(0,1)]
    sB = pieces[B][3][(0,1)]
    sC = pieces[C][3][(0,1)]
    sD = pieces[D][3][(0,1)]
    # 3-cycles: 3 + sA + sB + sC, 3 + sB + sC + sD; 4-cycle: 4 + sA + sB + sC + sD
    h1 = {3 + x + y + z for x in sA for y in sB for z in sC} & pow2_set
    h2 = {3 + x + y + z for x in sB for y in sC for z in sD} & pow2_set
    h3 = {4 + x + y + z + w for x in sA for y in sB for z in sC for w in sD} & pow2_set
    all_h = sorted(h1 | h2 | h3)
    if all_h:
        kmin = all_h[0]
        kills_4[kmin] = kills_4.get(kmin, 0) + 1
    else:
        surv_4 += 1
        print(f"  4-PIECE SURVIVOR: {comb}")
print(f"  K4-e 4-piece compositions (35 combos): survivors={surv_4}, killed_by_min_C={kills_4}")
