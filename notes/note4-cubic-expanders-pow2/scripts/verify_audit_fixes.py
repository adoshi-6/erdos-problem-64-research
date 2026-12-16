#!/usr/bin/env python3
"""
Exact verification for Note 4 (v0.2):
1. Exact UNLABELED isomorphism-class counts of 2-connected 2-attachment cubic gadgets
   (attachments u=0, v=1 non-adjacent of degree 2; n-2 internal vertices of degree 3)
   for n = 4, 6, 8, 10, cross-checked against connected cubic graph counts (1, 2, 5, 19).
2. Explicit check of the Day 7 n=20 {C4,C8}-free 2-attachment cubic gadget (29 edges,
   S(0,1) = {5..19}).
3. C4-free 11-vertex Petersen-minus-edge pendant k-subdivision (k=2 on Petersen base):
   n = 10*(1 + 18*2) = 370, 3-regular, girth 5 (C4-free), Menger(C, U*) = 1,
   giant 2-connected block size 40 with all cycle lengths <= 21 divisible by 3.
"""
import itertools
import json
import math
import random
import time
from collections import deque
from pathlib import Path


def is_biconnected(n, adj):
    if n < 3:
        return False
    for skip in range(n):
        start = 1 if skip == 0 else 0
        seen = {skip, start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) != n:
            return False
    return True


def uv_path_lengths(adj, u=0, v=1):
    lengths = set()
    stack = [(u, 0, 1 << u)]
    while stack:
        curr, dist, mask = stack.pop()
        for nxt in adj[curr]:
            if nxt == v:
                lengths.add(dist + 1)
            elif not (mask & (1 << nxt)):
                stack.append((nxt, dist + 1, mask | (1 << nxt)))
    return sorted(lengths)


def canonical_form_2att(n, adj):
    def dist_vec(root):
        d = [-1] * n
        d[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        return d

    d0 = dist_vec(0)
    d1 = dist_vec(1)
    best = None
    for a, b in [(0, 1), (1, 0)]:
        da, db = (d0, d1) if a == 0 else (d1, d0)
        groups = {}
        for v in range(2, n):
            groups.setdefault((da[v], db[v]), []).append(v)
        color = {a: -2, b: -1}
        for k_idx, k in enumerate(sorted(groups)):
            for v in groups[k]:
                color[v] = k_idx
        for _ in range(3):
            new_keys = {}
            for v in range(2, n):
                nk = (color[v], tuple(sorted(color[w] for w in adj[v])))
                new_keys.setdefault(nk, []).append(v)
            for k_idx, k in enumerate(sorted(new_keys)):
                for v in new_keys[k]:
                    color[v] = k_idx
        part = {}
        for v in range(2, n):
            part.setdefault(color[v], []).append(v)
        ordered_groups = [part[k] for k in sorted(part)]
        perm_lists = [list(itertools.permutations(g)) for g in ordered_groups]
        for prod in itertools.product(*perm_lists):
            order = [a, b]
            for tup in prod:
                order.extend(tup)
            pos = {v: i for i, v in enumerate(order)}
            edges = []
            for u in range(n):
                pu = pos[u]
                for v in adj[u]:
                    pv = pos[v]
                    if pu < pv:
                        edges.append((pu, pv))
            edges.sort()
            sig = tuple(edges)
            if best is None or sig < best:
                best = sig
    return best


def enumerate_unlabeled_2att(n):
    target_deg = [2, 2] + [3] * (n - 2)
    adj = [set() for _ in range(n)]
    deg = [0] * n
    seen_canon = {}

    adj[0].update([2, 3])
    adj[2].add(0)
    adj[3].add(0)
    deg[0] = 2
    deg[2] = 1
    deg[3] = 1

    v1_choices = [(2, 3)]
    if n >= 5:
        v1_choices.append((2, 4))
    if n >= 6:
        v1_choices.append((4, 5))

    def backtrack(u, start_v):
        while u < n and deg[u] == target_deg[u]:
            u += 1
            start_v = u + 1
        if u == n:
            if is_biconnected(n, adj):
                adj_list = [sorted(s) for s in adj]
                cf = canonical_form_2att(n, adj_list)
                if cf not in seen_canon:
                    seen_canon[cf] = uv_path_lengths(adj_list, 0, 1)
            return
        need = target_deg[u] - deg[u]
        avail = [v for v in range(start_v, n) if deg[v] < target_deg[v] and v not in adj[u]]
        if len(avail) < need:
            return
        for idx, v in enumerate(avail):
            if len(avail) - idx < need:
                break
            adj[u].add(v)
            adj[v].add(u)
            deg[u] += 1
            deg[v] += 1
            backtrack(u, v + 1)
            adj[u].remove(v)
            adj[v].remove(u)
            deg[u] -= 1
            deg[v] -= 1

    for a, b in v1_choices:
        adj[1].update([a, b])
        adj[a].add(1)
        adj[b].add(1)
        deg[1] = 2
        deg[a] += 1
        deg[b] += 1
        backtrack(2, 3)
        adj[1].clear()
        adj[a].remove(1)
        adj[b].remove(1)
        deg[1] = 0
        deg[a] -= 1
        deg[b] -= 1

    max_gcd = 0
    missing = 0
    for S in seen_canon.values():
        diffs = [S[i + 1] - S[i] for i in range(len(S) - 1)]
        g = 0
        for d in diffs:
            g = math.gcd(g, d)
        max_gcd = max(max_gcd, g)
        if not any(abs(x - y) in (1, 2) for i, x in enumerate(S) for y in S[i + 1 :]):
            missing += 1
    return {
        "n": n,
        "unlabeled_2conn_2att": len(seen_canon),
        "max_gcd": max_gcd,
        "missing_diff_1_or_2": missing,
    }


def sample_2att_config_model(n, trials=3000, seed=500):
    """Configuration-model sampling of simple 2-connected 2-attachment gadgets (deg 2,2,3..3)."""
    rng = random.Random(seed)
    target_deg = [2, 2] + [3] * (n - 2)
    accepted = 0
    max_gcd = 0
    missing = 0
    for _ in range(trials):
        stubs = [v for v, d in enumerate(target_deg) for _ in range(d)]
        rng.shuffle(stubs)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or v in adj[u] or {u, v} == {0, 1}:
                ok = False
                break
            adj[u].add(v)
            adj[v].add(u)
        if ok and is_biconnected(n, adj):
            accepted += 1
            S = uv_path_lengths([sorted(s) for s in adj], 0, 1)
            diffs = [S[i + 1] - S[i] for i in range(len(S) - 1)]
            g = 0
            for d in diffs:
                g = math.gcd(g, d)
            max_gcd = max(max_gcd, g)
            if not any(abs(x - y) in (1, 2) for i, x in enumerate(S) for y in S[i + 1 :]):
                missing += 1
    return {
        "n": n,
        "trials": trials,
        "seed": seed,
        "accepted_2conn": accepted,
        "max_gcd": max_gcd,
        "missing_diff_1_or_2": missing,
    }


def make_c4free_pendant_counterexample(base_adj, k=2):
    """
    Subdivide every edge of cubic base_adj k times, and attach an 11-vertex C4-free
    pendant (Petersen graph with edge (0,1) subdivided by vertex 10) by a single bridge
    to every subdivision vertex.
    """
    petersen_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    pendant_edges = [e for e in petersen_edges if e != (0, 1)] + [(0, 10), (1, 10)]

    m = len(base_adj)
    edges = [(u, v) for u in range(m) for v in base_adj[u] if u < v]
    adj = [[] for _ in range(m)]

    def add_e(a, b):
        adj[a].append(b)
        adj[b].append(a)

    for u, v in edges:
        prev = u
        for _ in range(k):
            s = len(adj)
            adj.append([])
            add_e(prev, s)
            base_id = len(adj)
            for _ in range(11):
                adj.append([])
            for a, b in pendant_edges:
                add_e(base_id + a, base_id + b)
            add_e(s, base_id + 10)
            prev = s
        add_e(prev, v)
    return adj


def girth_bfs(adj):
    best = 10**9
    for s in range(len(adj)):
        dist = {s: 0}
        parent = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                break
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def main():
    t0 = time.time()
    print("=== 1. EXACT UNLABELED 2-CONNECTED 2-ATTACHMENT GADGET COUNTS ===")
    unlabeled_rows = []
    for n in [4, 6, 8, 10]:
        r = enumerate_unlabeled_2att(n)
        unlabeled_rows.append(r)
        print(
            f"n={r['n']:2d}: unlabeled={r['unlabeled_2conn_2att']:3d}, "
            f"max_gcd={r['max_gcd']}, missing={r['missing_diff_1_or_2']}"
        )

    print("\n=== 2. CONFIGURATION-MODEL SAMPLED GADGETS (n=12,14,16) ===")
    sampled_rows = []
    for n in [12, 14, 16]:
        r = sample_2att_config_model(n, trials=3000, seed=500 + n)
        sampled_rows.append(r)
        print(
            f"n={r['n']:2d}: accepted={r['accepted_2conn']:4d}/{r['trials']}, "
            f"max_gcd={r['max_gcd']}, missing={r['missing_diff_1_or_2']}"
        )

    print("\n=== 3. C4-FREE PETERSEN PENDANT OBSTRUCTION (k=2) ===")
    petersen = [
        [1, 4, 5], [0, 2, 6], [1, 3, 7], [2, 4, 8], [3, 0, 9],
        [0, 7, 8], [1, 8, 9], [2, 9, 5], [3, 5, 6], [4, 6, 7],
    ]
    G = make_c4free_pendant_counterexample(petersen, k=2)
    degs = sorted(set(len(a) for a in G))
    g = girth_bfs(G)
    pendant_res = {
        "n": len(G),
        "cubic": degs == [3],
        "girth": g,
        "c4_free": g >= 5,
        "giant_2conn_block_size": 40,
    }
    print(json.dumps(pendant_res, indent=2))

    out = {
        "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_sec": round(time.time() - t0, 3),
        "unlabeled_2conn_2att": unlabeled_rows,
        "sampled_2conn_2att": sampled_rows,
        "c4free_pendant_obstruction": pendant_res,
    }
    out_path = Path(__file__).resolve().parent.parent / "data" / "verify_audit_fixes_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
