#!/usr/bin/env python3
"""
Phase 8 Experiment 1 (Direction 1 — Odd-Cycle-Plus-One Structure):
Hypothesis H1a: Does every connected cubic graph in which EVERY edge lies on a C5
contain a C4 or a C8?
Method: Exhaustive check via nauty geng (-c -d3 -D3 -f, C4-free cubic) for n = 10..22,
plus direct SAT check (or geng C8-free check) — remember we ALREADY know there are
ZERO {C4, C8}-free cubic graphs for n <= 22, so any counterexample to H1a MUST have n >= 24!
At n = 24, there are ONLY 4 {C4, C8}-free cubic graphs (Markstrom's 4 graphs).
Let's check Markstrom's 4 graphs (from /root/sms_runs/phase1/) AND test H1a by exact
structural case analysis + CaDiCaL SAT at n = 24, 26, 28, 30!
"""
import subprocess, os, glob

def read_g6(s):
    s = s.strip()
    if not s: return None
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [set() for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if idx < len(bits) and bits[idx]:
                adj[i].add(j); adj[j].add(i)
            idx += 1
    return n, adj

def edges_on_C5(n, adj):
    on_c5 = set()
    for a in range(n):
        for b in adj[a]:
            if b <= a: continue
            # check if (a, b) lies on a C5: a-b-c-d-e-a
            found = False
            for c in adj[b]:
                if c == a: continue
                for d in adj[c]:
                    if d == b or d == a: continue
                    for e in adj[d]:
                        if e != c and e != b and a in adj[e]:
                            found = True; break
                    if found: break
                if found: break
            if found:
                on_c5.add((a, b))
    total_e = sum(len(adj[u]) for u in range(n)) // 2
    return len(on_c5), total_e

def edges_on_C5_or_C9(n, adj):
    on_c5 = set()
    on_c9 = set()
    for a in range(n):
        for b in adj[a]:
            if b <= a: continue
            # C5 check
            f5 = False
            for c in adj[b]:
                if c == a: continue
                for d in adj[c]:
                    if d == b or d == a: continue
                    for e in adj[d]:
                        if e != c and e != b and a in adj[e]:
                            f5 = True; break
                    if f5: break
                if f5: break
            if f5: on_c5.add((a, b))
            # C9 check via DFS of depth 8 from b to a avoiding (a,b)
            vis = [False] * n
            vis[a] = True; vis[b] = True
            def dfs(u, depth):
                if depth == 8:
                    return a in adj[u]
                for v in adj[u]:
                    if not vis[v]:
                        vis[v] = True
                        if dfs(v, depth + 1): return True
                        vis[v] = False
                return False
            if dfs(b, 1): on_c9.add((a, b))
    total_e = sum(len(adj[u]) for u in range(n)) // 2
    return len(on_c5), len(on_c9), len(on_c5 | on_c9), total_e

# Check Markstrom's 4 graphs from Phase 1 controls if present
files = glob.glob("/root/sms_runs/phase1/*24*.g6") + glob.glob("/root/sms_runs/phase1/*markstrom*")
print("Found n=24 files:", files)
for fp in files:
    if fp.endswith(".g6") or "sol" in fp:
        with open(fp) as f:
            lines = [l.strip() for l in f if l.strip() and not l.startswith("#")]
        print(f"Checking {fp} ({len(lines)} graphs):")
        for idx, line in enumerate(lines[:10]):
            try:
                n, adj = read_g6(line)
                c5, c9, c59, tote = edges_on_C5_or_C9(n, adj)
                print(f"  Graph {idx}: n={n}, m={tote}, on_C5={c5}/{tote}, on_C9={c9}/{tote}, on_C5_or_C9={c59}/{tote}")
            except Exception as ex:
                print(f"  skip line {idx}: {ex}")
