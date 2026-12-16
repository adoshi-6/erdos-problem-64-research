import json
import random
import networkx as nx

BASES = {
    "cubic_b6_prism": (6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]),
    "cubic_b10_petersen": (10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
}

def mul(a, b, p, q, r):
    return ((a[0] + pow(r, a[1], p) * b[0]) % p, (a[1] + b[1]) % q)

def build_lift(base_name, p, q, r, vs, vf):
    b, edges = BASES[base_name]
    fiber = p * q
    adj = [set() for _ in range(b * fiber)]
    for idx, (u, v) in enumerate(edges):
        vol = (vs[idx], vf[idx])
        for f in range(q):
            for s in range(p):
                a = u * fiber + f * p + s
                ns, nf = mul((s, f), vol, p, q, r)
                c = v * fiber + nf * p + ns
                adj[a].add(c)
                adj[c].add(a)
    return [list(nb) for nb in adj]

def find_ham_cycle_posa(adj, seed=0, max_iters=200000):
    """Posa rotation-extension heuristic to find a Hamiltonian cycle."""
    rng = random.Random(seed)
    n = len(adj)
    path = [0]
    in_path = {0}
    pos = {0: 0}

    def rebuild_pos():
        pos.clear()
        for i, v in enumerate(path):
            pos[v] = i

    for it in range(max_iters):
        # Try to extend from either end
        extended = True
        while extended:
            extended = False
            for end in (0, 1):
                u = path[-1] if end == 1 else path[0]
                cands = [w for w in adj[u] if w not in in_path]
                if cands:
                    w = rng.choice(cands)
                    if end == 1:
                        path.append(w)
                    else:
                        path.insert(0, w)
                    in_path.add(w)
                    extended = True
        if len(path) == n:
            if path[0] in adj[path[-1]]:
                return path
            # Rotate until path[0] in adj[path[-1]]
            rebuild_pos()
            for _ in range(5000):
                u = path[-1]
                nbs = [w for w in adj[u] if w != path[-2]]
                if not nbs:
                    break
                w = rng.choice(nbs)
                i = pos[w]
                # Reverse suffix path[i+1:]
                path[i+1:] = reversed(path[i+1:])
                rebuild_pos()
                if path[0] in adj[path[-1]]:
                    return path
            return None
        # Posa rotation on an endpoint
        rebuild_pos()
        if rng.random() < 0.5:
            path.reverse()
            rebuild_pos()
        u = path[-1]
        nbs = [w for w in adj[u] if w in in_path and w != path[-2]]
        if not nbs:
            break
        w = rng.choice(nbs)
        i = pos[w]
        path[i+1:] = reversed(path[i+1:])
    return None

def analyze_ham_chords(adj, H):
    n = len(H)
    pos = {v: i for i, v in enumerate(H)}
    chords = []
    seen = set()
    for i, u in enumerate(H):
        for v in adj[u]:
            j = pos[v]
            if (j - i) % n not in (1, n - 1):
                a, b = (i, j) if i < j else (j, i)
                if (a, b) not in seen:
                    seen.add((a, b))
                    chords.append((a, b))
    pows = {4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048}

    # 1-chord cycles
    c1_pows = set()
    for a, b in chords:
        d1 = (b - a) + 1
        d2 = (n - (b - a)) + 1
        if d1 in pows: c1_pows.add(d1)
        if d2 in pows: c1_pows.add(d2)

    # 2-chord cycles (check all pairs of chords!)
    # Two chords (a,b) and (c,d) with a < c:
    # - Non-crossing (a < b < c < d or a < c < d < b):
    #   If a < b < c < d: arcs (b..c) and (d..a) + 2 chords => (c - b) + (n - d + a) + 2;
    #   Wait: also (a..b) and (c..d)? No, that's two disjoint cycles!
    #   If a < c < d < b: arcs (a..c) and (d..b) + 2 chords => (c - a) + (b - d) + 2;
    #                     arcs (c..d) and (b..a) + 2 chords => (d - c) + (n - b + a) + 2 (Wait: a->b->a is one, c->d->c is two? No: a->c->d->b->a uses (a..c), (c,d), (d..b), (b,a) => (c-a)+(b-d)+2; and a->b->...->a? Wait:
    #   Let's compute BOTH valid 2-chord simple cycles for non-crossing and crossing pairs!
    #   Case 1 (nested: a < c < d < b):
    #     Cycle 1: a --(H)--> c --(chord)--> d --(H)--> b --(chord)--> a : len = (c - a) + (b - d) + 2
    #     Cycle 2: a --(H backward)--> b --(chord)--> ... wait: a -> (H back to b) -> (b,a) is 1 chord!
    #     Only 1 simple 2-chord cycle for nested (a < c < d < b) using both chords:
    #       a ->(H fwd)-> c ->(ch)-> d ->(H fwd)-> b ->(ch)-> a : len = (c-a) + (b-d) + 2
    #       OR a ->(H back)-> b ->(H back)-> d ->(ch)-> c ->(H fwd)-> ... no, that's the same!
    #       Wait: a ->(H back through 0)-> b ->(ch)-> a is 1-chord. What about:
    #       a ->(H back)-> d? No, passes b!
    #       Wait: for a < c < d < b, the 4 arcs on H are A=(a,c), B=(c,d), C=(d,b), D=(b,a).
    #       Using chords (a,b) and (c,d):
    #         - A + C + 2 chords: (a..c) + (c,d) + (d..b) + (b,a) -> single cycle! len = |A| + |C| + 2
    #         - B + D + 2 chords: (c..d) + (d,c) is 1 cycle, (b..a) + (a,b) is 2nd cycle -> DISJOINT!
    #   Case 2 (disjoint: a < b < c < d): arcs A=(a,b), B=(b,c), C=(c,d), D=(d,a).
    #     - B + D + 2 chords: (b..c) + (c,d) + (d..a) + (a,b) -> single cycle! len = |B| + |D| + 2
    #     - A + C + 2 chords -> DISJOINT!
    #   Case 3 (crossing: a < c < b < d): arcs A=(a,c), B=(c,b), C=(b,d), D=(d,a).
    #     - A + C + 2 chords: (a..c) + (c,d) + (d..b) + (b,a) -> single cycle! len = |A| + |C| + 2
    #     - B + D + 2 chords: (c..b) + (b,a) + (a..d) + (d,c) -> single cycle! len = |B| + |D| + 2
    c2_pows = set()
    nc = len(chords)
    for i in range(nc):
        a, b = chords[i]
        for j in range(i + 1, nc):
            c, d = chords[j]
            if a < c:
                x1, y1, x2, y2 = a, b, c, d
            else:
                x1, y1, x2, y2 = c, d, a, b
            # Now x1 < x2
            if y1 < x2: # disjoint: x1 < y1 < x2 < y2
                L = (x2 - y1) + (n - y2 + x1) + 2
                if L in pows: c2_pows.add(L)
            elif y2 < y1: # nested: x1 < x2 < y2 < y1
                L = (x2 - x1) + (y1 - y2) + 2
                if L in pows: c2_pows.add(L)
            else: # crossing: x1 < x2 < y1 < y2
                L1 = (x2 - x1) + (y2 - y1) + 2
                L2 = (y1 - x2) + (n - y2 + x1) + 2
                if L1 in pows: c2_pows.add(L1)
                if L2 in pows: c2_pows.add(L2)
    return len(chords), sorted(c1_pows), sorted(c2_pows)

# Test on 5 distinct v4 cubic_b6_prism (n=330) hits + 1 v5 Petersen (n=2030) hit!
v4_hits = [json.loads(l) for l in open(r"C:\Temp\voltage_hunt_hits_v4_frob.jsonl") if l.strip()]
seen = set()
prism_samples = []
for h in v4_hits:
    if h["base"] != "cubic_b6_prism": continue
    k = (tuple(h["vs"]), tuple(h["vf"]))
    if k not in seen:
        seen.add(k)
        prism_samples.append(h)
        if len(prism_samples) == 5: break

print("=== Hamiltonian Chord-Depth on 5 verified {C4,C8,C16}-free cubic_b6_prism (n=330) ===")
for idx, h in enumerate(prism_samples):
    adj = build_lift("cubic_b6_prism", 11, 5, 3, h["vs"], h["vf"])
    H = find_ham_cycle_posa(adj, seed=idx)
    if H is None:
        print(f"  Hit #{idx+1}: No Ham cycle found in 200k Posa steps")
    else:
        nc, c1, c2 = analyze_ham_chords(adj, H)
        print(f"  Hit #{idx+1} (n=330): HAM=True, chords={nc}, 1-chord P2={c1}, 2-chord P2={c2}")

# Test on v5 Petersen (n=2030) hit!
v5_hits = [json.loads(l) for l in open(r"C:\Temp\voltage_hunt_hits_v5_frob.jsonl") if l.strip()]
pet = [h for h in v5_hits if h["base"] == "cubic_b10_petersen"][:2]
print("\n=== Hamiltonian Chord-Depth on v5 {C4,C8,C16}-free Petersen lifts ===")
for idx, h in enumerate(pet):
    grp = h["group"][2:-1].split(",")
    p, q, r = map(int, grp)
    adj = build_lift("cubic_b10_petersen", p, q, r, h["vs"], h["vf"])
    H = find_ham_cycle_posa(adj, seed=idx, max_iters=300000)
    if H is None:
        print(f"  Petersen #{idx+1} (n={h['n']}): No Ham cycle found")
    else:
        nc, c1, c2 = analyze_ham_chords(adj, H)
        print(f"  Petersen #{idx+1} (n={h['n']}): HAM=True, chords={nc}, 1-chord P2={c1}, 2-chord P2={c2}")
