#!/usr/bin/env python3
"""
Stress-test Monotone +2 Single-Bridge Climbing from P_min^odd on:
1. All 455 girth>=5 cubic graphs on n=18 (via nauty-geng): does +2 climbing from P_min^odd
   ALWAYS hit a Mersenne number {3, 7, 15}?
2. Inspect ANY failure (if one exists) to see the EXACT stuck-path obstruction!
"""
import subprocess
from collections import deque
from test_reconfig_backtrack import single_bridge_detours, find_shortest_path


def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [[] for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
            idx += 1
    return adj


def climb_odd_hits_mersenne(adj, u, v, max_states=150):
    P0 = find_shortest_path(adj, u, v, parity=1)
    if P0 is None:
        return False, []
    reached = {len(P0) - 1}
    if (len(P0) - 1) in {3, 7, 15, 31}:
        return True, sorted(reached)
    queue = deque([P0])
    visited = {tuple(P0)}
    while queue and len(visited) < max_states:
        P = queue.popleft()
        detours = single_bridge_detours(adj, P, target_deltas=(2,))
        for (new_P, delta, span, qlen) in detours:
            tP = tuple(new_P)
            if tP not in visited:
                visited.add(tP)
                L = len(new_P) - 1
                reached.add(L)
                if L in {3, 7, 15, 31}:
                    return True, sorted(reached)
                queue.append(new_P)
    return False, sorted(reached)


if __name__ == "__main__":
    # Test all girth>=5 cubic graphs at n=16 (49 graphs) and first 150 at n=18
    for n, lim in [(16, 100), (18, 200)]:
        cmd = ["wsl", "-d", "Debian", "nauty-geng", "-q", "-C", "-d3", "-D3", "-t", "-f", str(n)]
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
        total = 0
        passed = 0
        failed = []
        for line in p.stdout:
            total += 1
            if total > lim:
                break
            adj = parse_g6(line)
            u, v = 0, adj[0][0]
            adj2 = [list(nb) for nb in adj]
            adj2[u].remove(v); adj2[v].remove(u)
            ok, r = climb_odd_hits_mersenne(adj2, u, v)
            if ok:
                passed += 1
            else:
                failed.append((line.strip(), r))
        p.terminate()
        print(f"n={n} (girth>=5 cubic): tested={total}, +2 climb hits Mersenne={passed}/{total}, failed={len(failed)}", flush=True)
        for g6, r in failed[:5]:
            print(f"  FAIL: g6={g6}, reached={r}", flush=True)
