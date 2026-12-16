#!/usr/bin/env python3
"""
Decisive Stress-Test of Candidate Theorem 3 (Tutte Peripheral-Cycle Connected-XOR):
1. Balaban 10-cage (n=70, girth 10, {C4, C8}-free, bipartite):
   - Sample peripheral cycles of length <= 14.
   - Test single-arc peripheral XOR with delta in {+1, +2} (and {-2,-1,0,+1,+2})
     starting from a C_10. Does it hit C_16?
2. Non-bipartite {C4, C8, C16}-free 3-connected cubic graph (voltage lift of Petersen /
   or K4-free / {C4,C8,C16}-free cubic Cayley graph on n ~ 110..210):
   - Test whether +1/+2 peripheral-cycle XOR can STEP AROUND the C_16 hole (e.g. 14 -> 15 -> 17)
     and climb all the way to C_32, OR whether it stalls!
"""
import random
from collections import deque
from test_climb_phase1 import build_balaban10_minus_e
from audit_candidate2_3 import is_induced_cycle, is_connected_after_removing, cycle_edges, is_single_simple_cycle


def restore_edge(adj_m, u, v):
    K = [set(s) for s in adj_m]
    K[u].add(v); K[v].add(u)
    return [sorted(s) for s in K]


def sample_peripheral_cycles(adj, min_len=3, max_len=14, max_per_start=12):
    """Find a rich set of peripheral (non-separating induced) cycles up to max_len."""
    n = len(adj)
    found = {}
    for start in range(n):
        cnt = 0
        # BFS-like / DFS limited per start vertex
        stack = [(start, [start], {start})]
        while stack and cnt < max_per_start:
            cur, path, seen = stack.pop()
            plen = len(path)
            for nb in adj[cur]:
                if nb == start and plen >= min_len:
                    if path[1] < path[-1]:
                        ce = cycle_edges(path)
                        if ce not in found:
                            if is_induced_cycle(adj, path) and is_connected_after_removing(adj, set(path)):
                                found[ce] = len(path)
                                cnt += 1
                                if cnt >= max_per_start:
                                    break
                elif nb > start and plen < max_len and nb not in seen:
                    stack.append((nb, path + [nb], seen | {nb}))
    return [(L, ce) for ce, L in found.items()]


def run_periph_xor_test(name, adj, max_p_len=14, max_per_start=15, allowed_deltas=(1, 2), max_states=500):
    p_edges = sample_peripheral_cycles(adj, min_len=3, max_len=max_p_len, max_per_start=max_per_start)
    if not p_edges:
        print(f"  {name}: no peripheral cycles found <= {max_p_len}", flush=True)
        return
    # Index peripheral cycles by edge for fast lookup!
    by_edge = {}
    for idx, (L, ce) in enumerate(p_edges):
        for e in ce:
            by_edge.setdefault(e, []).append(idx)

    lens_p = sorted(set(L for L, _ in p_edges))
    g = lens_p[0]
    c0_L, c0_e = next((L, ce) for L, ce in p_edges if L == g)

    reached = {c0_L}
    visited = {c0_e}
    queue = deque([(c0_L, c0_e)])
    dset = set(allowed_deltas)

    while queue and len(visited) < max_states:
        cur_L, cur_e = queue.popleft()
        # Only try peripheral cycles sharing at least one edge with cur_e
        cand_idxs = set()
        for e in cur_e:
            for idx in by_edge.get(e, ()):
                cand_idxs.add(idx)
        for idx in cand_idxs:
            f_L, f_e = p_edges[idx]
            new_e = cur_e ^ f_e
            new_L = len(new_e)
            if (new_L - cur_L) in dset:
                if new_e not in visited and is_single_simple_cycle(new_e):
                    visited.add(new_e)
                    reached.add(new_L)
                    queue.append((new_L, new_e))

    hits = [x for x in sorted(reached) if x in {4, 8, 16, 32}]
    print(f"  {name} (n={len(adj)}, #periph={len(p_edges)}, periph_lens={lens_p}):", flush=True)
    print(f"    deltas={allowed_deltas}: reached={sorted(reached)}, hits_pow2={hits}", flush=True)


def build_c4c8c16_free_nonbip(seed=1):
    """Build a genuine non-bipartite {C4, C8, C16}-free 3-connected cubic graph
    as a random Z_k voltage lift of Petersen (n = 10 * k, k = 11 -> n = 110, non-bipartite!)."""
    rng = random.Random(seed)
    # Petersen base
    pet = [set() for _ in range(10)]
    for i in range(5):
        pet[i].add((i + 1) % 5); pet[(i + 1) % 5].add(i)
        pet[5 + i].add(5 + (i + 2) % 5); pet[5 + (i + 2) % 5].add(5 + i)
        pet[i].add(5 + i); pet[5 + i].add(i)
    base_edges = [(u, v) for u in range(10) for v in pet[u] if u < v]
    k = 13  # n = 130 (non-bipartite since k is odd and Petersen has C5!)
    for attempt in range(400):
        volts = {e: rng.randrange(k) for e in base_edges}
        # Build lift on 10 * k vertices
        n = 10 * k
        adj = [[] for _ in range(n)]
        for (u, v), w in volts.items():
            for g in range(k):
                a = u * k + g
                b = v * k + ((g + w) % k)
                adj[a].append(b); adj[b].append(a)
        # Check {C4, C8, C16}-free (only need to check from 10 representative vertices u*k+0 by Z_k symmetry!)
        bad = False
        for target in (4, 8, 16):
            for u in range(10):
                start = u * k
                stack = [(start, [start], {start})]
                while stack:
                    cur, path, seen = stack.pop()
                    plen = len(path)
                    if plen == target:
                        if start in adj[cur]:
                            bad = True
                            break
                        continue
                    for nb in adj[cur]:
                        if nb not in seen:
                            stack.append((nb, path + [nb], seen | {nb}))
                if bad:
                    break
            if bad:
                break
        if not bad:
            print(f"  Built genuine non-bipartite {{C4,C8,C16}}-free cubic graph on n={n} (attempt {attempt+1})!", flush=True)
            return adj
    return None


if __name__ == "__main__":
    print("=== TEST 1: Balaban 10-cage (n=70, girth 10, {C4,C8}-free, bipartite) ===", flush=True)
    bal = restore_edge(*build_balaban10_minus_e())
    run_periph_xor_test("Balaban 10-cage", bal, max_p_len=14, max_per_start=12, allowed_deltas=(1, 2), max_states=400)

    print("\n=== TEST 2: Genuine non-bipartite {C4, C8, C16}-free cubic graph (Z_13 lift of Petersen, n=130) ===", flush=True)
    g130 = build_c4c8c16_free_nonbip(seed=42)
    if g130 is not None:
        run_periph_xor_test("Z_13(Petersen) {C4,C8,C16}-free", g130, max_p_len=13, max_per_start=8, allowed_deltas=(1, 2), max_states=600)
        run_periph_xor_test("Z_13(Petersen) {C4,C8,C16}-free", g130, max_p_len=13, max_per_start=8, allowed_deltas=(0, 1, 2), max_states=600)
