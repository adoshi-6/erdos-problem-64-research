#!/usr/bin/env python3
"""
Inspect the 42 perfect matchings (36 good vs 6 bad) of Q??????wCoOoSOPG@g@E?IG?Q_? (n=18)
and the 44 matchings (42 good vs 2 bad) of Q??????wCoOoSOPGD_?R?Cg?b?? (n=18):
Compare:
  - 2-factor cycle lengths of G \ M (all-even / 3-edge-colorable vs odd cycles)
  - Number of parallel edges in G / M (triangles/C4s touched by M)
  - Full set of M-alternating cycle lengths in G
  - Number of edges of M lying on triangles
"""
from collections import deque

def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [[] for _ in range(n)]
    idx, bit, val = 1, 0, 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i].append(j); adj[j].append(i)
    return n, adj

def all_pms(n, adj):
    pms = []
    def dfs(used, mate):
        rem = ((1 << n) - 1) ^ used
        if rem == 0:
            pms.append(list(mate))
            return
        u = (rem & -rem).bit_length() - 1
        for v in adj[u]:
            if not (used & (1 << v)):
                mate[u] = v; mate[v] = u
                dfs(used | (1 << u) | (1 << v), mate)
                mate[u] = -1; mate[v] = -1
    dfs(0, [-1] * n)
    return pms

def two_factor_lens(n, adj, mate):
    vis = [False] * n
    lens = []
    for s in range(n):
        if vis[s]: continue
        cnt = 0; u = s; prev = -1
        while True:
            vis[u] = True; cnt += 1
            nxt = next((w for w in adj[u] if w != mate[u] and w != prev), None)
            if nxt is None or nxt == s: break
            prev, u = u, nxt
        lens.append(cnt)
    return tuple(sorted(lens))

def alt_cycle_lens(n, adj, mate):
    lens = set()
    for s in range(n):
        if mate[s] < s: continue
        vis0 = (1 << s) | (1 << mate[s])
        def dfs(curr, vis, pairs):
            if pairs >= 2 and s in adj[curr] and curr != mate[s]:
                lens.add(2 * pairs)
            for w in adj[curr]:
                if not (vis & (1 << w)):
                    mw = mate[w]
                    if min(w, mw) >= s:
                        dfs(mw, vis | (1 << w) | (1 << mw), pairs + 1)
        dfs(mate[s], vis0, 1)
    return sorted(lens)

def inspect(g6):
    n, adj = parse_g6(g6)
    # Find triangles
    tri_edges = set()
    for a in range(n):
        for b in adj[a]:
            if b > a:
                for c in adj[b]:
                    if c > b and c in adj[a]:
                        tri_edges.update([(a,b),(b,c),(a,c)])
    pms = all_pms(n, adj)
    print(f"\n=== {g6} (n={n}, #PM={len(pms)}, #tri_edges={len(tri_edges)}) ===")
    bad_2f = []
    good_2f = []
    for idx_m, mate in enumerate(pms):
        alens = alt_cycle_lens(n, adj, mate)
        has_p2 = any(x >= 4 and (x & (x - 1)) == 0 for x in alens)
        tf = two_factor_lens(n, adj, mate)
        all_even = all(x % 2 == 0 for x in tf)
        m_tri = sum(1 for u in range(n) if u < mate[u] and (u, mate[u]) in tri_edges)
        if not has_p2:
            bad_2f.append((tf, all_even, m_tri, alens))
            print(f"  BAD  PM#{idx_m:2d}: 2-factor={tf}, all_even(3EC)={all_even}, M_in_tri={m_tri}, alt_lens={alens}")
        else:
            good_2f.append((tf, all_even, m_tri, alens))
    print(f"  Summary: GOOD={len(good_2f)} (3EC={sum(1 for x in good_2f if x[1])}), BAD={len(bad_2f)} (3EC={sum(1 for x in bad_2f if x[1])})")

if __name__ == "__main__":
    inspect("Q??????wCoOoSOPG@g@E?IG?Q_?")
    inspect("Q????A?WE_HC`_@SB_@D?Co?h??")
    inspect("Q????A?WCoOoSOR?E_?B_Go?I_?")
