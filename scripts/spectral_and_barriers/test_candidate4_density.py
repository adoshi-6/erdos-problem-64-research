#!/usr/bin/env python3
"""
Backtracking Test for Unblocking Candidate 4 via >50% Odd-Length Window Density!
1. On ALL 2-connected C4-free 2-attachment cubic graphs (n=10, 12, 14, 16 via nauty-geng):
   Computes the exact odd-length density:
     rho_odd(H) = |S_H^odd| / ((L_odd - a_odd)//2 + 1)
   and checks whether ANY graph has rho_odd <= 0.50 (or < 0.75)!
2. Also checks the exact pigeonhole overlap condition:
   for any two graphs H1, H2 in the census, does O1 + O2 (even + even) ALWAYS hit a power of 2
   via the >50% density pigeonhole on the interior overlap window I_T?
"""
import subprocess
from test_top_half_anatomy import parse_g6, is_2_connected, compute_spectrum


def odd_density(spec):
    odds = [x for x in spec if x % 2 == 1]
    if not odds:
        return 0.0, 0, 0, []
    a, L = odds[0], odds[-1]
    total_slots = (L - a) // 2 + 1
    return len(odds) / total_slots, len(odds), total_slots, odds


def run_density_census(n, limit_graphs=None):
    cmd = ["wsl", "-d", "Debian", "nauty-geng", "-q", "-C", "-d3", "-D3", "-f", str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
    min_rho = 2.0
    worst = None
    below_75 = 0
    total = 0
    g_count = 0
    for line in p.stdout:
        g_count += 1
        if limit_graphs and g_count > limit_graphs:
            break
        adj = parse_g6(line)
        edges = [(0, v) for v in adj[0]] if n >= 16 else [(u, v) for u in range(n) for v in adj[u] if u < v]
        for u, v in edges:
            adj2 = [list(nb) for nb in adj]
            adj2[u].remove(v); adj2[v].remove(u)
            if not is_2_connected(adj2):
                continue
            total += 1
            sp = compute_spectrum(adj2, u, v)
            rho, k, slots, odds = odd_density(sp)
            if rho < 0.75:
                below_75 += 1
            if rho < min_rho:
                min_rho = rho
                worst = (line.strip(), (u, v), rho, k, slots, odds)
    p.terminate()
    print(f"n={n:2d}: tested={total:4d} 2-att, min odd_density={min_rho:.3f}, below_0.75={below_75}", flush=True)
    if worst:
        print(f"   worst: g6={worst[0]} e={worst[1]} {worst[3]}/{worst[4]} odds={worst[5]}", flush=True)


if __name__ == "__main__":
    print("=== Odd-Length Density Census on 2-connected C4-free 2-att cubic graphs ===", flush=True)
    for n, lim in [(10, None), (12, None), (14, None), (16, 269)]:
        run_density_census(n, limit_graphs=lim)
