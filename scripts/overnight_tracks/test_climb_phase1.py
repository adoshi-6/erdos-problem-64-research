#!/usr/bin/env python3
"""
Phase 1 Diagnostic for the +2 Single-Bridge Climbing Lemma:
1. Inspect the 3 stuck n=18 girth>=5 graphs:
   - Do they contain C8 inside H = K - e?
   - Does allowing +0 single-bridge pivots unstick them?
   - What is their full S_H(u, v)?
2. Test +2 climbing (and +0 pivots) on Balaban 10-cage (n=70, girth 10, {C4,C8}-free)!
3. Test +2 climbing on a {C4, C8, C16}-free cubic Cayley/voltage lift (n=72 or n=110)!
"""
from collections import deque
from test_reconfig_backtrack import single_bridge_detours, find_shortest_path
from test_climb_stress import parse_g6


def has_c8(adj):
    n = len(adj)
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            if len(path) == 8:
                if start in adj[cur]:
                    return True
                continue
            for nb in adj[cur]:
                if nb > start and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return False


def climb_with_pivots(adj, u, v, allow_zero=True, max_states=300, targets=(3, 7, 15, 31)):
    P0 = find_shortest_path(adj, u, v, parity=1)
    if P0 is None:
        return False, []
    a = len(P0) - 1
    reached = {a}
    tset = set(targets)
    if a in tset:
        return True, sorted(reached)
    deltas = (0, 2) if allow_zero else (2,)
    queue = deque([P0])
    visited = {tuple(P0)}
    while queue and len(visited) < max_states:
        P = queue.popleft()
        detours = single_bridge_detours(adj, P, target_deltas=deltas)
        for (new_P, delta, span, qlen) in detours:
            tP = tuple(new_P)
            if tP not in visited:
                visited.add(tP)
                L = len(new_P) - 1
                reached.add(L)
                if L in tset:
                    return True, sorted(reached)
                queue.append(new_P)
    return False, sorted(reached)


def build_balaban10_minus_e():
    """Balaban 10-cage (n=70, girth 10, 3-regular, {C4, C8}-free).
    Standard LCF notation: [-9,-25,-19,29,13,35,-13,-29,19,25,9,-29,29,17,33,21,9,-13,-31,-9,25,17,9,-31,27,-9,17,-19,-29,27,-17,-9,-29,33,-25,25,-21,17,-17,29,35,-29,17,-17,21,-25,25,-33,29,9,17,-27,29,19,-17,9,-27,31,-9,-17,-25,9,31,13,-9,-21,-33,-17,-29,29]
    """
    lcf = [
        -9, -25, -19, 29, 13, 35, -13, -29, 19, 25,
        9, -29, 29, 17, 33, 21, 9, -13, -31, -9,
        25, 17, 9, -31, 27, -9, 17, -19, -29, 27,
        -17, -9, -29, 33, -25, 25, -21, 17, -17, 29,
        35, -29, 17, -17, 21, -25, 25, -33, 29, 9,
        17, -27, 29, 19, -17, 9, -27, 31, -9, -17,
        -25, 9, 31, 13, -9, -21, -33, -17, -29, 29
    ]
    n = 70
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n); adj[(i + 1) % n].add(i)
        j = (i + lcf[i]) % n
        adj[i].add(j); adj[j].add(i)
    # Verify 3-regularity
    assert all(len(s) == 3 for s in adj), [len(s) for s in adj]
    adj[0].remove(1); adj[1].remove(0)
    return [sorted(s) for s in adj], 0, 1


def fast_climb_large(adj, u, v, max_steps=6, max_q_depth=14):
    """For n=70 (Balaban 10-cage), find shortest odd path via BFS/IDDFS and greedily
    find ONE +2 single-bridge detour at each step (capped at span+2 <= max_q_depth)."""
    # Find shortest odd path via parity-BFS (allow revisiting? No, girth 10 so shortest odd path is simple!)
    # Actually simple BFS from u gives dist=9 (odd!) since girth is 10!
    n = len(adj)
    dist = [-1] * n
    parent = [-1] * n
    dist[u] = 0
    q = deque([u])
    while q:
        x = q.popleft()
        if x == v:
            break
        for nb in adj[x]:
            if dist[nb] == -1:
                dist[nb] = dist[x] + 1
                parent[nb] = x
                q.append(nb)
    P = []
    cur = v
    while cur != -1:
        P.append(cur)
        cur = parent[cur]
    P.reverse()
    print(f"  Initial shortest path P0: len = {len(P) - 1}", flush=True)

    path_seq = [len(P) - 1]
    for step in range(max_steps):
        P_set = set(P)
        pos = {x: i for i, x in enumerate(P)}
        # Find ONE single-bridge +2 detour with smallest span+2
        found = None
        L = len(P) - 1
        # Try spans in increasing order of span (2, 4, 5, 6, 8, 9, ...)
        for span in range(2, min(L + 1, max_q_depth - 1)):
            target_q = span + 2
            for i in range(0, L - span + 1):
                j = i + span
                vi, vj = P[i], P[j]
                # Bounded DFS in H - V(P) from vi to vj of exact length target_q
                # Wait: vi's unique neighbor outside P is wi, vj's is wj
                wi_list = [x for x in adj[vi] if x not in P_set]
                wj_list = [x for x in adj[vj] if x not in P_set]
                if not wi_list or not wj_list:
                    continue
                wi, wj = wi_list[0], wj_list[0]
                if wi == wj:
                    continue
                # Need simple path in H - V(P) from wi to wj of length target_q - 2 = span
                # Check BFS distance from wj in H - V(P) first for fast pruning!
                d_to_wj = [-1] * n
                d_to_wj[wj] = 0
                bq = deque([wj])
                while bq:
                    x = bq.popleft()
                    if d_to_wj[x] >= span:
                        continue
                    for nb in adj[x]:
                        if nb not in P_set and d_to_wj[nb] == -1:
                            d_to_wj[nb] = d_to_wj[x] + 1
                            bq.append(nb)
                if d_to_wj[wi] == -1 or d_to_wj[wi] > span:
                    continue
                # DFS from wi to wj of exact length span
                stack = [(wi, [wi], {wi})]
                while stack:
                    cur, qp, seen = stack.pop()
                    d = len(qp) - 1
                    rem_d = span - d
                    if rem_d == 0:
                        if cur == wj:
                            found = (P[:i+1] + qp + P[j:], span, target_q)
                            break
                        continue
                    for nb in adj[cur]:
                        if nb not in P_set and nb not in seen:
                            if d_to_wj[nb] != -1 and d_to_wj[nb] <= rem_d - 1:
                                stack.append((nb, qp + [nb], seen | {nb}))
                if found:
                    break
            if found:
                break
        if found:
            P, sp, tq = found
            path_seq.append(len(P) - 1)
            print(f"    step {step+1}: climbed to {len(P)-1} via (span={sp}, |Q|={tq})", flush=True)
        else:
            print(f"    step {step+1}: STUCK at {len(P)-1}!", flush=True)
            break
    return path_seq


if __name__ == "__main__":
    print("=== PART 1: Inspect the 3 stuck n=18 girth>=5 graphs ===", flush=True)
    stuck_g6 = [
        "Q????A?WAoW_CK?wAo@S?BOA`??",
        "Q????A?WAoW_?kCWAoDA?I_?L??",
        "Q???C@?GCoW_W_KGAa?S_?w?L??",
    ]
    for g6 in stuck_g6:
        adj = parse_g6(g6)
        u, v = 0, adj[0][0]
        adj2 = [list(nb) for nb in adj]
        adj2[u].remove(v); adj2[v].remove(u)
        c8 = has_c8(adj2)
        ok_piv, r_piv = climb_with_pivots(adj2, u, v, allow_zero=True)
        print(f"  {g6}: has_C8_in_H={c8}, with +0 pivots hits Mersenne={ok_piv}, reached={r_piv}", flush=True)

    print("\n=== PART 2: Balaban 10-cage - e (n=70, girth 10, {C4,C8}-free) ===", flush=True)
    badj, bu, bv = build_balaban10_minus_e()
    seq = fast_climb_large(badj, bu, bv, max_steps=6, max_q_depth=14)
    print(f"  Balaban 10-cage climbed: {seq} (hits 15={15 in seq}, hits 19={19 in seq})", flush=True)
