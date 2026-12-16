#!/usr/bin/env python3
"""
Overnight Track 1:
Test Bridge_Pow2Plus1Overlap (B4': two (2^r + 1)-cycles whose XOR is a simple cycle
with overlap t = 1 for equal r, or t = 2^(a-1) + 1 for 1 <= a, 2 <= b) on:
  - Blanusa-1 (n=18, girth 5)
  - Flower J_5 (n=20, girth 5)
  - McGee (n=24, girth 7)
  - Coxeter (n=28, girth 7, non-Hamiltonian)
  - Genuine {C4, C8, C16}-free Frobenius Cayley graph F(p, d)
Also test whether in McGee and Coxeter EVERY C8/C16 is realized by B4' or if B4' hits cleanly.
"""
from collections import deque
import random

def build_mcgee():
    n = 24
    adj = [[] for _ in range(n)]
    shifts = [12, 7, -7]
    for i in range(n):
        for j in [(i + 1) % n, (i + shifts[i % 3]) % n]:
            if j not in adj[i]: adj[i].append(j); adj[j].append(i)
    return n, adj

def build_coxeter():
    n = 28
    adj = [[] for _ in range(n)]
    def add(x, y): adj[x].append(y); adj[y].append(x)
    for i in range(7):
        add(i, (i + 1) % 7)
        add(7 + i, 7 + (i + 2) % 7)
        add(14 + i, 14 + (i + 3) % 7)
        add(21 + i, i); add(21 + i, 7 + i); add(21 + i, 14 + i)
    return n, adj

def build_blanusa1():
    edges = [
        (0,1),(0,2),(0,16),(1,3),(1,17),(2,4),(2,5),(3,6),(3,7),
        (4,8),(4,11),(5,9),(5,10),(6,8),(6,9),(7,10),(7,11),
        (8,12),(9,13),(10,14),(11,15),(12,14),(12,16),(13,15),(13,17),
        (14,17),(15,16)
    ]
    adj = [[] for _ in range(18)]
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    return 18, adj

def build_flower(k):
    n = 4 * k
    adj = [[] for _ in range(n)]
    def add(x, y): adj[x].append(y); adj[y].append(x)
    for i in range(k):
        a, b, c, d = 4*i, 4*i+1, 4*i+2, 4*i+3
        add(a, b); add(a, c); add(a, d)
        ni = (i + 1) % k
        nb, nc, nd = 4*ni+1, 4*ni+2, 4*ni+3
        add(b, nb)
        if i < k - 1: add(c, nc); add(d, nd)
        else: add(c, nd); add(d, nc)
    return n, adj

def sample_cycles_through_vertex(n, adj, start, target, limit=300):
    res = []
    def dfs(u, vis, path):
        if len(res) >= limit: return
        if len(path) == target:
            if start in adj[u]:
                res.append(tuple(path))
            return
        for w in adj[u]:
            if w != start and not (vis & (1 << w)):
                dfs(w, vis | (1 << w), path + [w])
    dfs(start, 1 << start, [start])
    return res

def cycle_edge_set(c):
    es = set()
    L = len(c)
    for i in range(L):
        a, b = c[i], c[(i + 1) % L]
        es.add((a, b) if a < b else (b, a))
    return es

def is_single_simple_cycle(edges):
    if not edges: return False
    deg = {}; adj = {}
    for a, b in edges:
        deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
        adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    if any(d != 2 for d in deg.values()): return False
    st = next(iter(deg)); vis = {st}; q = deque([st])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in vis: vis.add(y); q.append(y)
    return len(vis) == len(deg)

def test_b4_sampled(name, n, adj, r_vals=(2, 3), limit=200):
    es_map = {}
    for r in r_vals:
        L = 2**r + 1
        cs = sample_cycles_through_vertex(n, adj, 0, L, limit=limit)
        # Dedup by edge set
        uniq = []
        seen = set()
        for c in cs:
            es = frozenset(cycle_edge_set(c))
            if es not in seen:
                seen.add(es); uniq.append(es)
        es_map[r] = uniq
    hits_t1 = 0
    hits_prime = 0
    for a in r_vals:
        La = es_map[a]
        for i in range(len(La)):
            for j in range(i + 1, len(La)):
                if len(La[i] & La[j]) == 1 and is_single_simple_cycle(La[i] ^ La[j]):
                    hits_t1 += 1
        t_need = 2**(a - 1) + 1
        for b in r_vals:
            if b < max(2, a): continue
            Lb = es_map[b]
            for i in range(len(La)):
                js = (i + 1) if a == b else 0
                for j in range(js, len(Lb)):
                    if len(La[i] & Lb[j]) == t_need and is_single_simple_cycle(La[i] ^ Lb[j]):
                        hits_prime += 1
    cnts = {2**r + 1: len(es_map[r]) for r in r_vals}
    print(f"[Track 1] {name:16s} (n={n:2d}): sampled_through_0={cnts}, B4(t=1)={hits_t1}, B4'(t=2^(a-1)+1)={hits_prime}", flush=True)

if __name__ == "__main__":
    for name, fn, rvals in [
        ("Blanusa-1", build_blanusa1, (2, 3)),
        ("Flower J_5", lambda: build_flower(5), (2, 3)),
        ("McGee", build_mcgee, (3, 4)),
        ("Coxeter", build_coxeter, (3, 4)),
    ]:
        n, adj = fn()
        test_b4_sampled(name, n, adj, r_vals=rvals, limit=150)
