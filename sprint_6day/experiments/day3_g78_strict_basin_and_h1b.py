#!/usr/bin/env python3
"""
Day 3 Experiment:
1. Reconstruct Exoo/Garcia G_78 (n=78, cubic, {C4,C8,C16}-free), verify exact C4=C8=C16=0,
   export to /tmp/g78_edges.txt for C basin-preserving surgery, and test M1 delta M2 on G_78!
2. Also test H1b (every edge on C5 or C9) r=2 local patch with symmetry-broken SAT!
"""
import itertools
import random
import time

def make_H7():
    u, v, w, a, b, c, d = 0, 1, 2, 3, 4, 5, 6
    edges = [(v, a), (a, b), (b, w), (c, v), (w, d), (a, c), (c, u), (u, d), (d, b)]
    return 7, (u, v, w), edges

def build_petersen():
    adj = {i: set() for i in range(10)}
    for i in range(5):
        adj[i].add((i + 1) % 5); adj[(i + 1) % 5].add(i)
        adj[5 + i].add(5 + (i + 2) % 5); adj[5 + (i + 2) % 5].add(5 + i)
        adj[i].add(5 + i); adj[5 + i].add(i)
    return adj

def expand_cubic(base_adj, replace_map):
    n7, (u, v, w), e7 = make_H7()
    port_of = {}
    next_id = 0
    edges = []
    for x in sorted(base_adj.keys()):
        kind, u_nb = replace_map[x]
        nbs = sorted(base_adj[x])
        if kind == "vertex":
            gid = next_id; next_id += 1
            for nb in nbs: port_of[(x, nb)] = gid
        else:
            base_id = next_id; next_id += 7
            for a, b in e7: edges.append((base_id + a, base_id + b))
            others = [nb for nb in nbs if nb != u_nb]
            port_of[(x, u_nb)] = base_id + u
            port_of[(x, others[0])] = base_id + v
            port_of[(x, others[1])] = base_id + w
    for x in base_adj:
        for y in base_adj[x]:
            if x < y:
                edges.append((port_of[(x, y)], port_of[(y, x)]))
    adj = [[] for _ in range(next_id)]
    for a, b in edges:
        adj[a].append(b); adj[b].append(a)
    return next_id, [sorted(a) for a in adj]

def has_cycle_len(n, adj, L):
    adj_set = [set(a) for a in adj]
    for s in range(n):
        vis = {s}
        def dfs(u, d):
            if d == L - 1:
                return s in adj_set[u]
            for w in adj[u]:
                if w > s and w not in vis:
                    vis.add(w)
                    if dfs(w, d + 1):
                        return True
                    vis.remove(w)
            return False
        if dfs(s, 0):
            return True
    return False

def build_G78_exact():
    # Petersen with vertex 0 expanded to triangle {0, 10, 11}, keep vertex 0 unreplaced,
    # orient the 11 H_7 gadgets so NO base cycle of length <= 7 can sum to 8 or 16!
    pet = build_petersen()
    base = {i: set(pet[i]) for i in range(1, 10)}
    for nb in (1, 4, 5): base[nb].remove(0)
    base[0] = {1, 10, 11}; base[1].add(0)
    base[10] = {4, 0, 11}; base[4].add(10)
    base[11] = {5, 0, 10}; base[5].add(11)

    # Enumerate all base cycles of length <= 7
    base_cycles = []
    for s in range(12):
        def dfs(u, path, vis):
            for nb in base[u]:
                if nb == s and len(path) >= 3:
                    if path[1] < path[-1]:
                        base_cycles.append(tuple(path))
                elif nb > s and nb not in vis and len(path) < 7:
                    vis.add(nb); path.append(nb)
                    dfs(nb, path, vis)
                    path.pop(); vis.remove(nb)
        dfs(s, [s], {s})

    # Find u-orientation for vertices 1..11 (vertex 0 is kept as single vertex)
    # Using Garcia Lemma 3.2: on H_7, u-to-{v,w} has min=2, max=6; v-to-w has min=3, max=6.
    # A base cycle of length L with k replaced vertices, r of which enter/exit via {v,w} (min 3),
    # has lifted cycle lengths in [L + 2*k + r, L + 6*k] (Wait: each replaced vertex replaces 0 edges with [2..6] or [3..6], plus L connecting edges!).
    # Wait: if L=3 (triangle 0-10-11, k=2 replaced: 10 and 11), min is 3 + 2*2 + r = 7 + r.
    # If BOTH 10 and 11 have r=1 (i.e. u faces external neighbor 4 and 5!), then min = 3 + 3 + 3 = 9 > 8!
    # And max = 3 + 6 + 6 = 15 < 16! So the triangle 0-10-11 avoids BOTH 8 AND 16!
    # For a 5-cycle in Petersen not containing 0 (k=5 replaced): min = 5 + 10 + r = 15 + r!
    # So we just need r >= 2 on EVERY 5-cycle (min >= 17 > 16!), and on every 4/6-cycle through triangle!
    nbs_list = {x: sorted(base[x]) for x in range(1, 12)}
    rng = random.Random(42)
    # Backtracking search for valid orientation of 1..11 (u_10 = 4, u_11 = 5 fixed!)
    fixed = {10: 4, 11: 5}
    verts = [1, 2, 3, 4, 5, 6, 7, 8, 9]

    def check_orient(u_map):
        for cyc in base_cycles:
            L = len(cyc)
            lo = L
            hi = L
            for idx, v in enumerate(cyc):
                if v == 0:
                    continue
                prev_v = cyc[idx - 1]
                next_v = cyc[(idx + 1) % L]
                if u_map[v] == prev_v or u_map[v] == next_v:
                    lo += 2
                else:
                    lo += 3
                hi += 6
            if (lo <= 8 <= hi) or (lo <= 16 <= hi):
                return False
        return True

    for choices in itertools.product(*(nbs_list[v] for v in verts)):
        u_map = dict(fixed)
        for v, c in zip(verts, choices):
            u_map[v] = c
        if check_orient(u_map):
            rmap = {0: ("vertex", -1)}
            for v in range(1, 12):
                rmap[v] = ("H7", u_map[v])
            n, adj = expand_cubic(base, rmap)
            return n, adj, u_map
    return None

def sample_perfect_matchings(n, adj, count=200):
    """Find random perfect matchings via randomized backtracking."""
    pms = set()
    rng = random.Random(12345)
    for _ in range(count * 3):
        if len(pms) >= count:
            break
        used = [False] * n
        cur = []
        nodes = [0]
        def bt():
            nodes[0] += 1
            if nodes[0] > 5000:
                return False
            best_u = -1; best_d = 99
            for u in range(n):
                if not used[u]:
                    d = sum(1 for v in adj[u] if not used[v])
                    if d == 0: return False
                    if d < best_d:
                        best_d = d; best_u = u
                        if d == 1: break
            if best_u == -1:
                return True
            used[best_u] = True
            cands = [v for v in adj[best_u] if not used[v]]
            rng.shuffle(cands)
            for v in cands:
                used[v] = True
                cur.append((min(best_u, v), max(best_u, v)))
                if bt():
                    return True
                cur.pop()
                used[v] = False
            used[best_u] = False
            return False
        if bt():
            pms.add(frozenset(cur))
    return list(pms)

def main():
    t0 = time.time()
    res = build_G78_exact()
    assert res is not None, "Failed to build G_78!"
    n, adj, u_map = res
    print(f"Built G_78 (n={n}) in {time.time()-t0:.2f}s! Orientation: {u_map}")
    c4 = has_cycle_len(n, adj, 4)
    c8 = has_cycle_len(n, adj, 8)
    c16 = has_cycle_len(n, adj, 16)
    print(f"G_78 exact check: C4={c4}, C8={c8}, C16={c16}")
    assert not c4 and not c8 and not c16

    # Export to /tmp/g78_edges.txt
    with open("/tmp/g78_edges.txt", "w") as f:
        f.write(f"{n}\n")
        for u in range(n):
            for v in adj[u]:
                if u < v:
                    f.write(f"{u} {v}\n")
    print("Exported G_78 to /tmp/g78_edges.txt")

    # Test M1 delta M2 on G_78!
    pms = sample_perfect_matchings(n, adj, count=120)
    print(f"Sampled {len(pms)} distinct perfect matchings of G_78")
    p2_hits = 0
    total = 0
    p2_lens = set()
    all_lens = set()
    for i in range(len(pms)):
        for j in range(i + 1, len(pms)):
            diff = pms[i] ^ pms[j]
            if not diff: continue
            total += 1
            g = {}
            for u, v in diff:
                g.setdefault(u, []).append(v)
                g.setdefault(v, []).append(u)
            vis = set()
            hit = False
            for s in g:
                if s in vis: continue
                cur = s; prev = -1; clen = 0
                while True:
                    vis.add(cur); clen += 1
                    nxts = [x for x in g[cur] if x != prev]
                    nxt = nxts[0] if nxts else s
                    if nxt == s: break
                    prev, cur = cur, nxt
                all_lens.add(clen)
                if clen >= 4 and (clen & (clen - 1)) == 0:
                    p2_lens.add(clen); hit = True
            if hit:
                p2_hits += 1
    print(f"[M1^M2 on G_78]: pairs_with_C_2k = {p2_hits}/{total}, pow2_lens = {sorted(p2_lens)}, min/max_len = {min(all_lens) if all_lens else 0}/{max(all_lens) if all_lens else 0}")

if __name__ == "__main__":
    main()
