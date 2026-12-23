#!/usr/bin/env python3
import time

def has_ck(n, adj, k, budget=150000):
    nodes = [0]
    for s in range(n):
        vis = {s}
        def dfs(u, d):
            nodes[0] += 1
            if nodes[0] > budget:
                return -1
            if d == k - 1:
                return 1 if s in adj[u] else 0
            for w in adj[u]:
                if w > s and w not in vis:
                    vis.add(w)
                    r = dfs(w, d + 1)
                    if r != 0:
                        return r
                    vis.remove(w)
            return 0
        r = dfs(s, 0)
        if r != 0:
            return r
    return 0

def main():
    t0 = time.time()
    with open("/tmp/schreier_v3_graphs.txt") as f:
        lines = [l.strip() for l in f if l.strip()]
    i = 0
    tot = 0
    no48 = 0
    no4816 = 0
    unk16 = 0
    unk32 = 0
    cands = []
    while i < len(lines):
        parts = lines[i].split()
        name = parts[1]
        n = int(parts[2])
        i += 1
        adj = [set(map(int, lines[i + v].split())) for v in range(n)]
        i += n
        tot += 1
        if has_ck(n, adj, 4, 50000) == 1 or has_ck(n, adj, 8, 100000) == 1:
            continue
        no48 += 1
        r16 = has_ck(n, adj, 16, 200000)
        if r16 == 1:
            continue
        if r16 == -1:
            unk16 += 1
        else:
            no4816 += 1
            r32 = has_ck(n, adj, 32, 300000)
            if r32 == 1:
                continue
            elif r32 == -1:
                unk32 += 1
            else:
                cands.append((name, n))
    print(f"SCHREIER_V3_SUMMARY ({time.time()-t0:.2f}s): total={tot}, avoid_C4_C8={no48}, "
          f"avoid_C4_C8_C16={no4816}, c16_budget_exceeded={unk16}, c32_budget_exceeded={unk32}, cands={cands}")

if __name__ == "__main__":
    main()
