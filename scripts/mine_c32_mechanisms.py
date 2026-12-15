import json
from collections import deque, Counter

BASES = {
    "cubic_b16_2ec_neck": (16, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(7,0),(7,3),(7,5),(1,4),
        (8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,8),(15,8),(15,11),(15,13),(9,12),
        (2,10),(6,14),
    ]),
    "cubic_b10_petersen": (10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
    "cubic_b8_mobius": (8, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
        (0,4),(1,5),(2,6),(3,7),
    ]),
}

def build_frob(h):
    b, edges = BASES[h["base"]]
    p, q, r = map(int, h["group"][2:-1].split(","))
    pow_r = [pow(r, f, p) for f in range(q)]
    fiber = p * q
    adj = [set() for _ in range(b * fiber)]
    for (u, v), ws, wf in zip(edges, h["vs"], h["vf"]):
        for fl in range(q):
            for sh in range(p):
                a = u * fiber + fl * p + sh
                nsh = (sh + pow_r[fl] * ws) % p
                nfl = (fl + wf) % q
                c = v * fiber + nfl * p + nsh
                adj[a].add(c); adj[c].add(a)
    return [list(s) for s in adj], b, fiber

def canon_psl(a, b, c, d, p):
    a %= p; b %= p; c %= p; d %= p
    half = p // 2
    if a > half or (a == 0 and b > half):
        a = (p - a) % p; b = (p - b) % p; c = (p - c) % p; d = (p - d) % p
    return (a, b, c, d)

def mul_psl(m1, m2, p):
    a1, b1, c1, d1 = m1; a2, b2, c2, d2 = m2
    return canon_psl(a1*a2 + b1*c2, a1*b2 + b1*d2, c1*a2 + d1*c2, c1*b2 + d1*d2, p)

def build_psl(h):
    b, edges = BASES[h["base"]]
    p = int(h["group"].split(",")[1][:-1])
    elems = []; seen = {}
    for a in range(p):
        for b_ in range(p):
            for c in range(p):
                for d in range(p):
                    if (a*d - b_*c) % p == 1:
                        g = canon_psl(a, b_, c, d, p)
                        if g not in seen:
                            seen[g] = len(elems); elems.append(g)
    fiber = len(elems)
    adj = [set() for _ in range(b * fiber)]
    for (u, v), mat in zip(edges, h["mats"]):
        ge = tuple(int(x) for x in mat)
        for gid, g in enumerate(elems):
            ngid = seen[mul_psl(g, ge, p)]
            x = u * fiber + gid; y = v * fiber + ngid
            adj[x].add(y); adj[y].add(x)
    return [list(s) for s in adj], b, fiber

def analyze_graph(adj, b, fiber, label):
    n = len(adj)
    adj_set = [set(nb) for nb in adj]
    # 1. BFS from vertex 0: eccentricity (approx diam) & girth through 0
    dist = {0: 0}; par = {0: -1}; q = deque([0])
    girth0 = 999
    while q:
        u = q.popleft()
        du = dist[u]
        for w in adj[u]:
            if w not in dist:
                dist[w] = du + 1; par[w] = u; q.append(w)
            elif par[u] != w:
                girth0 = min(girth0, du + dist[w] + 1)
    ecc0 = max(dist.values())
    comp_sz = len(dist)

    # 2. Short cycle lengths <= 15 through vertex 0
    short_lens = set()
    st = [(0, {0}, 0)]
    while st:
        u, vis, d = st.pop()
        if d >= 15: continue
        for w in adj[u]:
            if w == 0 and d >= 2:
                short_lens.add(d + 1)
            elif w not in vis and d + 1 < 15:
                st.append((w, vis | {w}, d + 1))

    # 3. Sample up to 20 distinct C32 cycles through vertex 0 via Meet-in-the-Middle (16 + 16)!
    by_end = {}
    st = [(0, (0,))]
    while st:
        u, path = st.pop()
        d = len(path) - 1
        if d == 16:
            by_end.setdefault(u, []).append(path)
            continue
        for w in adj[u]:
            if w not in path:
                st.append((w, path + (w,)))

    c32_samples = []
    c32_chords = Counter()
    c32_theta_pairs = Counter()
    total_c32_found = 0
    for end_v, plist in by_end.items():
        if len(plist) < 2: continue
        # Check pairs
        for i in range(len(plist)):
            p1 = plist[i]
            s1 = frozenset(p1[1:-1])
            for j in range(i + 1, len(plist)):
                p2 = plist[j]
                if s1.isdisjoint(p2[1:-1]):
                    total_c32_found += 1
                    if len(c32_samples) < 30:
                        cyc = list(p1) + list(reversed(p2[1:-1]))
                        c32_samples.append(cyc)
                        # Count chords of this C32!
                        pos = {v: k for k, v in enumerate(cyc)}
                        n_chords = 0
                        min_sub_cyc = 999
                        for k, u in enumerate(cyc):
                            for w in adj[u]:
                                if w in pos:
                                    k2 = pos[w]
                                    diff = (k2 - k) % 32
                                    if diff not in (1, 31):
                                        n_chords += 1
                                        sub1 = diff + 1
                                        sub2 = 32 - diff + 1
                                        min_sub_cyc = min(min_sub_cyc, sub1, sub2)
                        n_chords //= 2
                        c32_chords[n_chords] += 1
                        if n_chords > 0:
                            c32_theta_pairs[min_sub_cyc] += 1
                    if total_c32_found >= 500:
                        break
            if total_c32_found >= 500:
                break
        if total_c32_found >= 500:
            break

    print(f"{label}: n={n}, comp={comp_sz}, girth0={girth0}, ecc0={ecc0} (2*ecc={2*ecc0}), lens<=15={sorted(short_lens)}")
    print(f"   C32_through_0>={total_c32_found} | sampled={len(c32_samples)} | #chords_on_C32={dict(sorted(c32_chords.items()))} | min_theta_subcyc={dict(sorted(c32_theta_pairs.items()))}")

print("=== MINING v5 TRIANGLE-FREE FROBENIUS HITS ===")
v5 = [json.loads(l) for l in open(r"C:\Temp\voltage_hunt_hits_v5_frob.jsonl") if l.strip()]
for bname in ["cubic_b10_petersen", "cubic_b16_2ec_neck", "cubic_b8_mobius"]:
    sub = [h for h in v5 if h["base"] == bname][:2]
    for idx, h in enumerate(sub):
        adj, b, fib = build_frob(h)
        analyze_graph(adj, b, fib, f"v5 {bname} {h['group']} #{idx+1}")

print("\n=== MINING v7 NON-SOLVABLE PSL(2,17) HITS ===")
v7 = [json.loads(l) for l in open(r"C:\Temp\voltage_hunt_hits_v7_psl2.jsonl") if l.strip()]
for idx, h in enumerate(v7[:3]):
    adj, b, fib = build_psl(h)
    analyze_graph(adj, b, fib, f"v7 {h['base']} {h['group']} #{idx+1}")
