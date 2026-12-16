#!/usr/bin/env python3
"""
Audit of Candidate Theorem 2 (Top-Half Odd Solidity) and
Candidate Theorem 3 (Tutte Peripheral-Cycle Connected-XOR)!

1. Candidate 2: Check top-half odd solidity [ceil(L/2), L_odd] on:
   Petersen - e (10), Heawood - e (14), McGee - e (24), Coxeter - e (28),
   and GP(11, 3) - e (22).
2. Candidate 3: For Petersen (10), Heawood (14), McGee (24), and Coxeter (28):
   - Enumerate all short peripheral (non-separating induced) cycles P(K) up to length g + 4.
   - Start from a shortest peripheral cycle C0 (length g) and check if single-arc XOR
     with peripheral cycles F in P(K) (where C cap F is a SINGLE connected path!)
     reaches a power-of-2 cycle using ONLY steps delta in {+1, +2}!
"""
from collections import deque
from test_reconfig_backtrack import build_heawood_minus_e, build_mcgee_minus_e, build_coxeter_minus_e
from test_reconfig_more import build_petersen_minus_e, build_gp


def is_connected_after_removing(adj, remove_set):
    n = len(adj)
    rem = [i for i in range(n) if i not in remove_set]
    if not rem:
        return True
    vis = {rem[0]}
    q = deque([rem[0]])
    while q:
        x = q.popleft()
        for nb in adj[x]:
            if nb not in remove_set and nb not in vis:
                vis.add(nb)
                q.append(nb)
    return len(vis) == len(rem)


def is_induced_cycle(adj, cyc):
    cset = set(cyc)
    L = len(cyc)
    for i in range(L):
        u = cyc[i]
        prev_u = cyc[(i - 1) % L]
        next_u = cyc[(i + 1) % L]
        for nb in adj[u]:
            if nb in cset and nb != prev_u and nb != next_u:
                return False
    return True


def find_peripheral_cycles(adj, max_len=11):
    """Find all peripheral (non-separating induced) cycles up to max_len."""
    n = len(adj)
    periph = []
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            plen = len(path)
            for nb in adj[cur]:
                if nb == start and plen >= 3:
                    if path[1] < path[-1]:
                        if is_induced_cycle(adj, path) and is_connected_after_removing(adj, set(path)):
                            periph.append(list(path))
                elif nb > start and plen < max_len and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return periph


def cycle_edges(cyc):
    L = len(cyc)
    return frozenset((min(cyc[i], cyc[(i + 1) % L]), max(cyc[i], cyc[(i + 1) % L])) for i in range(L))


def is_single_simple_cycle(edge_set):
    if not edge_set:
        return False
    adj = {}
    for u, v in edge_set:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    if any(len(nbs) != 2 for nbs in adj.values()):
        return False
    start = next(iter(adj))
    vis = {start}
    q = deque([start])
    while q:
        x = q.popleft()
        for nb in adj[x]:
            if nb not in vis:
                vis.add(nb)
                q.append(nb)
    return len(vis) == len(adj)


def test_peripheral_xor(name, adj_minus, u0, v0, max_p_len=10):
    n = len(adj_minus)
    K = [set(s) for s in adj_minus]
    K[u0].add(v0); K[v0].add(u0)
    K = [sorted(s) for s in K]
    periph = find_peripheral_cycles(K, max_len=max_p_len)
    if not periph:
        print(f"  {name}: no peripheral cycles <= {max_p_len}", flush=True)
        return
    p_edges = [(len(c), cycle_edges(c)) for c in periph]
    g = min(L for L, _ in p_edges)
    # BFS from a shortest peripheral cycle using ONLY single-cycle XORs with delta in {+1, +2}
    c0_L, c0_e = next((L, e) for L, e in p_edges if L == g)
    reached_lens = {c0_L}
    visited = {c0_e}
    queue = deque([(c0_L, c0_e)])
    while queue and len(visited) < 300:
        cur_L, cur_e = queue.popleft()
        for f_L, f_e in p_edges:
            if not (cur_e & f_e):
                continue
            new_e = cur_e ^ f_e
            new_L = len(new_e)
            if new_L - cur_L in (1, 2):
                if new_e not in visited and is_single_simple_cycle(new_e):
                    visited.add(new_e)
                    reached_lens.add(new_L)
                    queue.append((new_L, new_e))
    hits = [x for x in sorted(reached_lens) if x in {4, 8, 16, 32}]
    print(f"  {name:15s} (n={n}, g={g}, #periph<={max_p_len}={len(periph)}): +1/+2 periph-XOR reached {sorted(reached_lens)}, hits_pow2={hits}", flush=True)


if __name__ == "__main__":
    print("=== CANDIDATE 3: Tutte Peripheral-Cycle Connected-XOR (+1/+2 steps) ===", flush=True)
    for name, builder, mpl in [
        ("Petersen (10)", build_petersen_minus_e, 7),
        ("Heawood (14)", build_heawood_minus_e, 8),
        ("McGee (24)", build_mcgee_minus_e, 9),
        ("Coxeter (28)", build_coxeter_minus_e, 9),
    ]:
        a, u, v = builder()
        test_peripheral_xor(name, a, u, v, max_p_len=mpl)
