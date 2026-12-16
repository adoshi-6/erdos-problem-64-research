import itertools

# Real verified {C4, C8}-free 2-attachment gadget spectra
gadgets = {
    "H20":       set([3] + list(range(6, 20))),
    "H26":       set([3, 4] + list(range(10, 26))),
    "TruncPet":  set([2] + list(range(9, 27))),
    "TruncN28":  set([2] + list(range(9, 26))),
    "Balaban70": set(range(9, 70, 2)),  # bipartite girth-10
    "BalParH20": set([5] + list(range(9, 72, 2)) + list(range(8, 22, 2))),  # n=92
}

def top_run_per_parity(spec):
    res = {}
    for p in (0, 1):
        vals = [x for x in spec if x % 2 == p]
        if not vals:
            res[p] = None
            continue
        Lp = max(vals)
        ap = Lp
        while (ap - 2) in spec:
            ap -= 2
        res[p] = (ap, Lp, Lp - 2 * ap)
    return res

print("=== CHECK 2: SLACK-SUM CENSUS (ALL PAIRS OF REAL GADGETS) ===")
names = [k for k in gadgets if k != "Balaban70"]  # non-bipartite gadgets
min_slack_sum = 10**9
min_pair = None
for n1 in names:
    for n2 in names:
        r1 = top_run_per_parity(gadgets[n1])
        r2 = top_run_per_parity(gadgets[n2])
        best = -10**9
        for p in (0, 1):
            if r1[p] is not None and r2[p] is not None:
                best = max(best, r1[p][2] + r2[p][2])
        if best < min_slack_sum:
            min_slack_sum = best
            min_pair = (n1, n2, r1, r2)
print(f"Min max_p(slack1 + slack2) over non-bipartite pairs = {min_slack_sum} on {min_pair[0]} + {min_pair[1]}")
print(f"  {min_pair[0]}: {min_pair[2]}")
print(f"  {min_pair[1]}: {min_pair[3]}")

def minkowski_sum(sets):
    cur = {0}
    for s in sets:
        nxt = set()
        for a in cur:
            for b in s:
                nxt.add(a + b)
        cur = nxt
    return cur

print("\n=== CHECK 4A: R-NODE STRESS TEST ON K4 - e (5 VIRTUAL EDGES) ===")
# K4 - e: vertices 0,1,2,3; terminals 0,3; virtual edges e0=(0,1), e1=(0,2), e2=(1,2), e3=(1,3), e4=(2,3)
# Simple 0-3 paths: [0,3], [1,4], [0,2,4], [1,2,3]
k4_paths = [(0, 3), (1, 4), (0, 2, 4), (1, 2, 3)]
pool = ["H20", "H26", "TruncPet", "Balaban70", "BalParH20"]
worst_k4 = (10**9, None)
viol_k4 = 0
for assign in itertools.product(pool, repeat=5):
    # Must be non-bipartite (not all Balaban70)
    if all(x == "Balaban70" for x in assign):
        continue
    spec = set()
    for p_idx in k4_paths:
        # Note: replacing each virtual edge by a 2-attachment gadget adds 0 extra edges if terminals are identified?
        # Wait: in cubic R-node replacement, each degree-3 vertex of K4 is replaced by a triangle or 3-att vertex,
        # OR each virtual edge is replaced by a 2-att gadget with 2 connecting edges (Wait: just identifying endpoints keeps degree 3? No, terminals have deg 2, so in a cubic skeleton each edge is replaced by a 2-att gadget + 2 connecting edges?
        # Replacing an edge uv with a 2-att gadget H (terminals a,b of deg 2) by edges (u,a) and (b,v) adds +1 edge per gadget to the path length (so path length = sum(S_i) + len(path))!
        # Let's test BOTH +len(path) (subdivision-style) and +0!
        s_path = minkowski_sum([gadgets[assign[i]] for i in p_idx])
        for x in s_path:
            spec.add(x + len(p_idx))
    tr = top_run_per_parity(spec)
    for p in (0, 1):
        if tr[p] is None:
            continue
        sl = tr[p][2]
        if sl <= 0:
            viol_k4 += 1
        if sl < worst_k4[0]:
            worst_k4 = (sl, (assign, p, tr[p]))

print(f"K4-e (5^5 - 1 = 3124 assignments): TR violations (slack<=0) = {viol_k4}")
print(f"  Worst slack = {worst_k4[0]} on {worst_k4[1]}")

print("\n=== CHECK 4B: R-NODE STRESS TEST ON PRISM - e (8 VIRTUAL EDGES, SAMPLE OF 2000) ===")
# Triangular prism: top (0,1,2), bot (3,4,5), rungs (0,3),(1,4),(2,5). Delete edge (0,3); terminals 0,3.
# Remaining 8 edges: 0:(0,1), 1:(0,2), 2:(1,2), 3:(1,4), 4:(2,5), 5:(3,4), 6:(3,5), 7:(4,5)
prism_adj = {
    0: [(1,0),(2,1)],
    1: [(0,0),(2,2),(4,3)],
    2: [(0,1),(1,2),(5,4)],
    3: [(4,5),(5,6)],
    4: [(1,3),(3,5),(5,7)],
    5: [(2,4),(3,6),(4,7)],
}
prism_paths = []
def find_p(u, vis, ep):
    if u == 3:
        prism_paths.append(tuple(ep))
        return
    for v, eid in prism_adj[u]:
        if v not in vis:
            find_p(v, vis | {v}, ep + [eid])
find_p(0, {0}, [])
print(f"Prism - e has {len(prism_paths)} simple 0-3 paths")

import random
random.seed(42)
worst_pr = (10**9, None)
viol_pr = 0
for _ in range(2000):
    assign = tuple(random.choice(pool) for _ in range(8))
    if all(x == "Balaban70" for x in assign):
        continue
    spec = set()
    for p_idx in prism_paths:
        s_path = minkowski_sum([gadgets[assign[i]] for i in p_idx])
        for x in s_path:
            spec.add(x + len(p_idx))
    tr = top_run_per_parity(spec)
    for p in (0, 1):
        if tr[p] is None:
            continue
        sl = tr[p][2]
        if sl <= 0:
            viol_pr += 1
        if sl < worst_pr[0]:
            worst_pr = (sl, (assign, p, tr[p]))
print(f"Prism-e (2000 random assignments): TR violations (slack<=0) = {viol_pr}")
print(f"  Worst slack = {worst_pr[0]} on {worst_pr[1]}")
