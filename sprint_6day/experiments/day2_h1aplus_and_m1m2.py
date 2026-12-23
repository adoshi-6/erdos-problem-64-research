#!/usr/bin/env python3
"""
Day 2 Experiment:
1. Check Markstrom's 4 {C4,C8}-free cubic 24-vertex graphs for H1a+ (every edge on C3 or C5).
2. Test M1 delta M2 (symmetric difference of two perfect matchings) on:
   - Petersen (n=10)
   - GP(9,2) (n=18)
   - Markstrom's 4 graphs (n=24)
   - Coxeter (n=28)
   - Generalized Petersen GP(n, k) for n=5..30
Does every 3-connected cubic graph have two perfect matchings M1, M2 whose
symmetric difference M1 delta M2 contains a cycle of length 2^k (k >= 2)?
"""
import subprocess
import itertools
from collections import deque

def decode_graph6(s):
    s = s.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    data = [ord(c) - 63 for c in s]
    n = data[0]
    idx = 1
    if n == 63:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        idx = 4
    bits = []
    for d in data[idx:]:
        for b in range(5, -1, -1):
            bits.append((d >> b) & 1)
    adj = [[] for _ in range(n)]
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                adj[i].append(j)
                adj[j].append(i)
            pos += 1
    return n, adj

def gp_graph(n, k):
    V = 2 * n
    adj = [[] for _ in range(V)]
    for i in range(n):
        adj[i].append((i + 1) % n)
        adj[(i + 1) % n].append(i)
        adj[i].append(n + i)
        adj[n + i].append(i)
        adj[n + i].append(n + (i + k) % n)
        adj[n + (i + k) % n].append(n + i)
    return V, [sorted(set(a)) for a in adj]

def coxeter_graph():
    # Coxeter graph (28 vertices, cubic, girth 7, non-Hamiltonian)
    # 7-cycle outer? Classic construction: 3 concentric 7-cycles + 7-vertex center
    # Better: LCF or standard adjacency: 4 orbits of 7: a_i (0..6), b_i (7..13), c_i (14..20), d_i (21..27)
    # a_i connected to b_i, c_i, d_i
    # b_i - b_{i+1}, c_i - c_{i+2}, d_i - d_{i+3} (mod 7)
    adj = [[] for _ in range(28)]
    for i in range(7):
        a, b, c, d = i, 7 + i, 14 + i, 21 + i
        for x in (b, c, d):
            adj[a].append(x); adj[x].append(a)
        for u, v in [(7+i, 7+(i+1)%7), (14+i, 14+(i+2)%7), (21+i, 21+(i+3)%7)]:
            adj[u].append(v); adj[v].append(u)
    return 28, [sorted(set(x)) for x in adj]

def edge_on_c3_or_c5(n, adj):
    adj_set = [set(a) for a in adj]
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    on_c3 = 0
    on_c5 = 0
    on_neither = 0
    for u, v in edges:
        # C3?
        if adj_set[u] & adj_set[v]:
            on_c3 += 1
            continue
        # C5? path of length 4 from u to v avoiding edge uv
        found5 = False
        for a in adj[u]:
            if a == v: continue
            for b in adj[a]:
                if b == u or b == v: continue
                for c in adj[b]:
                    if c == a or c == u or c == v: continue
                    if v in adj_set[c]:
                        found5 = True
                        break
                if found5: break
            if found5: break
        if found5:
            on_c5 += 1
        else:
            on_neither += 1
    return len(edges), on_c3, on_c5, on_neither

def all_perfect_matchings(n, adj, limit=5000):
    matchings = []
    used = [False] * n
    cur = []

    def bt():
        if len(matchings) >= limit:
            return
        # pick first unused vertex with fewest available neighbors (MRV)
        best_u = -1
        best_deg = 99
        for u in range(n):
            if not used[u]:
                d = sum(1 for v in adj[u] if not used[v])
                if d == 0:
                    return
                if d < best_deg:
                    best_deg = d
                    best_u = u
                    if d == 1:
                        break
        if best_u == -1:
            matchings.append(frozenset(cur))
            return
        used[best_u] = True
        for v in adj[best_u]:
            if not used[v]:
                used[v] = True
                cur.append((min(best_u, v), max(best_u, v)))
                bt()
                cur.pop()
                used[v] = False
        used[best_u] = False

    bt()
    return matchings

def is_pow2(x):
    return x >= 4 and (x & (x - 1)) == 0

def check_m1_delta_m2(name, n, adj, pm_limit=2000):
    pms = all_perfect_matchings(n, adj, limit=pm_limit)
    # Check if there exists a pair M1, M2 whose symmetric difference has a C_{2^k}
    pow2_lengths = set()
    all_lengths = set()
    pair_hits = 0
    total_pairs = 0
    # Sample up to 200 PMs if huge
    check_pms = pms[:300]
    for i in range(len(check_pms)):
        m1 = check_pms[i]
        for j in range(i + 1, len(check_pms)):
            m2 = check_pms[j]
            diff = m1 ^ m2
            if not diff:
                continue
            total_pairs += 1
            # decompose diff into cycles
            g = {}
            for u, v in diff:
                g.setdefault(u, []).append(v)
                g.setdefault(v, []).append(u)
            vis = set()
            has_p2 = False
            for start in g:
                if start in vis:
                    continue
                cur = start
                prev = -1
                clen = 0
                while True:
                    vis.add(cur)
                    clen += 1
                    nxts = [x for x in g[cur] if x != prev]
                    nxt = nxts[0] if nxts else start
                    if nxt == start:
                        break
                    prev, cur = cur, nxt
                all_lengths.add(clen)
                if is_pow2(clen):
                    pow2_lengths.add(clen)
                    has_p2 = True
            if has_p2:
                pair_hits += 1
    print(f"[M1^M2] {name} (n={n}): PMs={len(pms)} (checked {len(check_pms)}), "
          f"pairs_with_C_2k={pair_hits}/{total_pairs}, pow2_lens={sorted(pow2_lengths)}, all_lens={sorted(all_lengths)}")
    return len(pow2_lengths) > 0

def main():
    print("=== Part 1: M1 delta M2 on Classic & Adversarial Cubic Graphs ===")
    check_m1_delta_m2("Petersen", *gp_graph(5, 2))
    check_m1_delta_m2("GP(9,2)", *gp_graph(9, 2))
    check_m1_delta_m2("Coxeter", *coxeter_graph())
    for n in [7, 11, 13]:
        for k in [2, 3, 4]:
            if k < n / 2:
                check_m1_delta_m2(f"GP({n},{k})", *gp_graph(n, k))

    print("\n=== Part 2: Markstrom's 4 {C4,C8}-free Cubic 24-Vertex Graphs (via smsg) ===")
    # Check if smsg is installed
    try:
        res = subprocess.run(
            ["/root/sms/build/src/smsg", "-v", "24", "--all-graphs",
             "--min-degree", "3", "--max-degree", "3",
             "--forbid-subgraphs", "C4", "--forbid-subgraphs", "C8"],
            capture_output=True, text=True, timeout=60
        )
        print("smsg rc:", res.returncode)
    except Exception as e:
        print("smsg direct call skipped:", e)

if __name__ == "__main__":
    main()
