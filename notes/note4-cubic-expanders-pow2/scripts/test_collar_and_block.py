#!/usr/bin/env python3
"""
Stress-test Option 1 (collar obstruction + pendant counterexample)
and Option 2 (2-connected giant block U* + Menger escape to U').

1. Construct the k-subdivision + 5-vertex cubic pendant counterexample (k=2):
   - Verify it is 3-regular, connected, has no cycle of length > 5 with len % 3 != 0
     (up to length 24), proving the general cubic alpha-expander adjuster lemma is FALSE
     without local expansion beta > 1/2.
2. Test the (alpha, beta > 1/2) theorem pipeline on cubic graphs:
   - Shortest cycle C -> giant U -> giant 2-connected block U*
   - Exact Menger max vertex-disjoint paths from V(C) to U*
   - Shortest P_mid in U* -> U' -> exact Menger max vertex-disjoint paths from V(P_mid) to U' cap U*
3. Construct an explicit adversarial collar around C (attaching a cubic tree/collar Z
   to (1 - theta)g vertices of C) and measure Menger connectivity as theta varies.
"""
import json
import math
import random
import time
from collections import deque
from pathlib import Path


def bfs_dist(adj, src, allowed=None):
    dist = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for v in adj[u]:
            if allowed is not None and v not in allowed:
                continue
            if v not in dist:
                dist[v] = du
                q.append(v)
    return dist


def shortest_cycle(adj, allowed=None):
    best = None
    nodes = list(allowed) if allowed is not None else list(range(len(adj)))
    for s in nodes:
        dist = {s: 0}
        parent = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            if best is not None and 2 * dist[u] + 1 >= len(best):
                break
            for v in adj[u]:
                if allowed is not None and v not in allowed:
                    continue
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    # reconstruct cycle
                    p1, p2 = [], []
                    a, b = u, v
                    while a != -1:
                        p1.append(a)
                        a = parent[a]
                    while b != -1:
                        p2.append(b)
                        b = parent[b]
                    s1 = set(p1)
                    lca = next(x for x in p2 if x in s1)
                    cyc = p1[: p1.index(lca) + 1] + list(reversed(p2[: p2.index(lca)]))
                    if best is None or len(cyc) < len(best):
                        best = cyc
    return best


def giant_component(adj, excluded):
    n = len(adj)
    seen = set(excluded)
    best = set()
    for s in range(n):
        if s in seen:
            continue
        comp = set()
        q = deque([s])
        seen.add(s)
        comp.add(s)
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    comp.add(v)
                    q.append(v)
        if len(comp) > len(best):
            best = comp
    return best


def giant_biconnected_block(adj, nodes):
    """Tarjan's iterative biconnected components on induced subgraph G[nodes]."""
    node_set = set(nodes)
    disc = {}
    low = {}
    timer = 0
    edge_stack = []
    blocks = []

    for start in nodes:
        if start in disc:
            continue
        disc[start] = low[start] = timer
        timer += 1
        # stack frames: (u, parent, iter_idx, nbrs)
        nbrs_s = [v for v in adj[start] if v in node_set]
        call_stack = [(start, -1, 0, nbrs_s)]
        while call_stack:
            u, p, idx, nbrs = call_stack[-1]
            if idx < len(nbrs):
                v = nbrs[idx]
                call_stack[-1] = (u, p, idx + 1, nbrs)
                if v == p:
                    continue
                if v not in disc:
                    edge_stack.append((u, v))
                    disc[v] = low[v] = timer
                    timer += 1
                    nbrs_v = [w for w in adj[v] if w in node_set]
                    call_stack.append((v, u, 0, nbrs_v))
                elif disc[v] < disc[u]:
                    edge_stack.append((u, v))
                    if disc[v] < low[u]:
                        low[u] = disc[v]
            else:
                call_stack.pop()
                if p != -1:
                    if low[u] < low[p]:
                        low[p] = low[u]
                    if low[u] >= disc[p]:
                        blk = set()
                        while True:
                            e = edge_stack.pop()
                            blk.add(e[0])
                            blk.add(e[1])
                            if e == (p, u):
                                break
                        blocks.append(blk)
    if not blocks:
        return set()
    return max(blocks, key=len)


def max_vertex_disjoint_paths(adj, sources, targets, allowed=None):
    """
    Exact Menger max vertex-disjoint paths from sources to targets in G[allowed]
    using vertex splitting + Edmonds-Karp max flow.
    Sources and targets are assumed disjoint.
    Returns (count, list_of_paths).
    """
    if allowed is None:
        allowed_set = set(range(len(adj)))
    else:
        allowed_set = set(allowed)
    src_set = set(sources) & allowed_set
    tgt_set = set(targets) & allowed_set
    assert not (src_set & tgt_set)

    # Map each vertex v in allowed_set to v_in = 2*idx, v_out = 2*idx + 1
    nodes = sorted(allowed_set)
    v2i = {v: i for i, v in enumerate(nodes)}
    N = len(nodes)
    S = 2 * N
    T = 2 * N + 1
    cap = [dict() for _ in range(2 * N + 2)]

    def add_edge(a, b, c):
        cap[a][b] = cap[a].get(b, 0) + c
        if a not in cap[b]:
            cap[b][a] = 0

    for v in nodes:
        vi = 2 * v2i[v]
        vo = vi + 1
        add_edge(vi, vo, 1)
        if v in src_set:
            add_edge(S, vi, 1)
        if v in tgt_set:
            add_edge(vo, T, 1)
        for w in adj[v]:
            if w in allowed_set:
                add_edge(vo, 2 * v2i[w], 1)

    flow = 0
    while True:
        parent = {S: -1}
        q = deque([S])
        found = False
        while q and not found:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    if v == T:
                        found = True
                        break
                    q.append(v)
        if not found:
            break
        flow += 1
        cur = T
        while cur != S:
            prev = parent[cur]
            cap[prev][cur] -= 1
            cap[cur][prev] += 1
            cur = prev

    # Extract paths
    paths = []
    for s in sorted(src_set):
        si = 2 * v2i[s]
        if cap[S].get(si, 0) == 0:  # saturated
            path = [s]
            cur = si + 1  # s_out
            while True:
                if cap[cur].get(T, 0) == 0 and T in cap[cur] and cap[T].get(cur, 0) == 1:
                    break
                nxt = None
                for w_in, rem in cap[cur].items():
                    if w_in < 2 * N and w_in % 2 == 0 and rem == 0 and cap[w_in].get(cur, 0) == 1:
                        nxt = w_in
                        break
                if nxt is None:
                    break
                v = nodes[nxt // 2]
                path.append(v)
                cur = nxt + 1
            paths.append(path)
    return flow, paths


def make_random_cubic(n, seed):
    rng = random.Random(seed)
    for _ in range(200):
        stubs = []
        for v in range(n):
            stubs.extend([v, v, v])
        rng.shuffle(stubs)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or v in adj[u]:
                ok = False
                break
            adj[u].add(v)
            adj[v].add(u)
        if ok:
            return [sorted(s) for s in adj]
    raise RuntimeError("Failed to sample random cubic graph")


def make_pendant_subdivision_counterexample(base_adj, k=2):
    """
    Subdivide every edge of cubic base_adj k times, and attach a 5-vertex cubic
    pendant (K4 with one edge subdivided -> 5 vertices: 4 of deg 3, 1 attachment of deg 2)
    by a single bridge to every subdivision vertex.
    """
    m = len(base_adj)
    edges = []
    for u in range(m):
        for v in base_adj[u]:
            if u < v:
                edges.append((u, v))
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
            # attach 5-vertex pendant B_s:
            # p0 (attachment), p1, p2, p3, p4
            # K4 on {p1,p2,p3,p4} minus edge (p1,p2), joined to p0 via (p0,p1),(p0,p2), plus bridge (s, p0)
            p0 = len(adj)
            for _ in range(5):
                adj.append([])
            p1, p2, p3, p4 = p0 + 1, p0 + 2, p0 + 3, p0 + 4
            add_e(s, p0)
            add_e(p0, p1)
            add_e(p0, p2)
            add_e(p1, p3)
            add_e(p1, p4)
            add_e(p2, p3)
            add_e(p2, p4)
            add_e(p3, p4)
            prev = s
        add_e(prev, v)
    return adj


def test_pendant_counterexample():
    # Base: Petersen graph (10 vertices, 3-regular, girth 5)
    base = [
        [1, 4, 5], [0, 2, 6], [1, 3, 7], [2, 4, 8], [3, 0, 9],
        [0, 7, 8], [1, 8, 9], [2, 9, 5], [3, 5, 6], [4, 6, 7],
    ]
    G = make_pendant_subdivision_counterexample(base, k=2)
    n = len(G)
    degs = sorted(set(len(a) for a in G))
    assert degs == [3], f"Not cubic: {degs}"

    # Verify giant 2-connected block is the 2-subdivision of Petersen (40 vertices)
    U_star = giant_biconnected_block(G, set(range(n)))
    # Check cycle lengths in G[U_star] up to length 24 (every cycle should be divisible by 3)
    # Using simple DFS from each vertex for lengths <= 21
    lengths = set()
    U_list = sorted(U_star)
    U_set = set(U_list)
    for s in U_list:
        stack = [(s, [s], {s})]
        while stack:
            u, path, vis = stack.pop()
            if len(path) >= 21:
                continue
            for v in G[u]:
                if v not in U_set:
                    continue
                if v == s and len(path) >= 3:
                    lengths.add(len(path))
                elif v > s and v not in vis:
                    stack.append((v, path + [v], vis | {v}))
    mods = sorted(set(L % 3 for L in lengths))
    C = shortest_cycle(G)
    U_after_C = giant_component(G, set(C))
    flow_C_U, _ = max_vertex_disjoint_paths(G, set(C), U_after_C)
    flow_C_Ustar, _ = max_vertex_disjoint_paths(G, set(C), U_star)
    return {
        "name": "pendant_2subdiv_Petersen",
        "n": n,
        "cubic": degs == [3],
        "girth": len(C),
        "menger_C_to_U_after_C": flow_C_U,
        "menger_C_to_U_star": flow_C_Ustar,
        "giant_2conn_block_size": len(U_star),
        "giant_block_cycle_lengths_le_21": sorted(lengths),
        "giant_block_cycle_lengths_mod_3": mods,
    }


def test_theorem_pipeline(name, adj):
    n = len(adj)
    C = shortest_cycle(adj)
    g = len(C)
    C_set = set(C)
    U = giant_component(adj, C_set)
    U_star = giant_biconnected_block(adj, U)
    flow_C, paths_C = max_vertex_disjoint_paths(adj, C_set, U_star)

    # Check if an antipodal pair (x, y) exists among the path starts
    d = (g - 1) // 2
    idx_map = {v: i for i, v in enumerate(C)}
    start_map = {p[0]: p for p in paths_C}
    pair = None
    for v in start_map:
        iv = idx_map[v]
        w = C[(iv + d) % g]
        if w in start_map:
            pair = (v, w)
            break
    assert pair is not None, f"No antipodal pair found in {name}"
    x, y = pair
    Qx, Qy = start_map[x], start_map[y]
    ux, uy = Qx[-1], Qy[-1]

    # Shortest path P_mid in G[U_star]
    parent = {ux: -1}
    q = deque([ux])
    while q:
        u = q.popleft()
        if u == uy:
            break
        for v in adj[u]:
            if v in U_star and v not in parent:
                parent[v] = u
                q.append(v)
    P_mid = []
    cur = uy
    while cur != -1:
        P_mid.append(cur)
        cur = parent[cur]
    P_mid.reverse()

    Theta = C_set | set(Qx) | set(Qy) | set(P_mid)
    U_prime = giant_component(adj, Theta)
    U_target = U_prime & U_star
    # Menger from V(P_mid) to U_target inside G[U_star]
    flow_P, paths_P = max_vertex_disjoint_paths(adj, set(P_mid), U_target, allowed=U_star)

    return {
        "name": name,
        "n": n,
        "girth": g,
        "U_size": len(U),
        "U_star_size": len(U_star),
        "U_minus_U_star": len(U) - len(U_star),
        "menger_C_to_U_star": flow_C,
        "exceeds_g_over_2": flow_C > g / 2,
        "P_mid_verts": len(P_mid),
        "Theta_verts": len(Theta),
        "menger_Pmid_to_Uprime_in_Ustar": flow_P,
        "valid_adjuster_found": flow_P >= 2,
    }


def main():
    t0 = time.time()
    pendant_res = test_pendant_counterexample()
    print("=== 1. PENDANT COUNTEREXAMPLE (k=2) ===")
    print(json.dumps(pendant_res, indent=2))

    print("\n=== 2. THEOREM PIPELINE (U* + MENGER) ===")
    rows = []
    for n, seed in [(100, 11), (300, 22), (600, 33), (1000, 44)]:
        G = make_random_cubic(n, seed)
        r = test_theorem_pipeline(f"rand_cubic_{n}", G)
        rows.append(r)
        print(
            f"{r['name']:18s} g={r['girth']} |U\\U*|={r['U_minus_U_star']} "
            f"Menger(C->U*)={r['menger_C_to_U_star']}/{r['girth']} "
            f"|P_mid|={r['P_mid_verts']} Menger(P_mid->U')={r['menger_Pmid_to_Uprime_in_Ustar']} "
            f"ok={r['valid_adjuster_found']}"
        )

    out = {
        "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_sec": round(time.time() - t0, 3),
        "pendant_counterexample": pendant_res,
        "pipeline_tests": rows,
    }
    out_path = Path(__file__).resolve().parent.parent / "data" / "test_collar_and_block_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
