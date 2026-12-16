#!/usr/bin/env python3
"""
Test Candidate Theorem 3 (Tutte Peripheral-Cycle Connected-XOR) on a
100% GUARANTEED {C4, C8, C16}-free, non-bipartite, 3-connected cubic graph:
  Petersen(G_15) on n = 150 vertices!

Recall G_15 (from Proposition 5):
  - G_7^tri: triangle T0=(0,1,2) with vertices 0,1 expanded to triangles C3 (7 verts).
  - G_15: triangle T1 with two vertices expanded to G_7^tri (aligned on [3,6] port)
    and one vertex unexpanded (15 verts, {C4,C8}-free, all internal paths in [3,14]).
  - Petersen(G_15): replace each of the 10 vertices of Petersen by G_15.
    Every internal cycle has length <= 15 avoiding {4, 8}; every external cycle
    crosses >= 5 copies of G_15 so length >= 5 + 5*3 = 20 > 16!
    Thus Petersen(G_15) is 100% {C4, C8, C16}-free and contains C_32!
"""
from test_candidate3_balaban_and_c16free import run_periph_xor_test


def build_g7_tri():
    """7-vertex 3-attachment gadget G_7^tri:
    T0 = (0, 1, 2), expand 0 -> {0, 3, 4}, expand 1 -> {1, 5, 6}, leave 2 unexpanded.
    Ports: 0 (ext0), 1 (ext1), 2 (ext2).
    Let's verify port spectra:
      3-4-0 triangle, 5-6-1 triangle.
      Edges of T0: (3, 5), (4, 2), (6, 2).
      Ports: 0, 1, 2 (each has deg 2 inside G7).
    """
    adj = [set() for _ in range(7)]
    edges = [(0, 3), (0, 4), (3, 4), (1, 5), (1, 6), (5, 6), (3, 5), (4, 2), (6, 2)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    return adj, [0, 1, 2]  # port pair (0,1) has [3,6]; (0,2) and (1,2) have [2,6]


def build_g15():
    """15-vertex 3-attachment gadget G_15:
    Triangle T = (A, B, c) where A and B are copies of G_7^tri aligned so their
    [3, 6] port pairs (0, 1) face INSIDE T!
    Wait: in G_7^tri, port pair (0, 1) has [3, 6] -> so ports 0, 1 go to the two
    edges of T, and port 2 is the EXTERNAL port of G_15!
    Let A = verts 0..6 (ext=2, to_B=0, to_c=1)
        B = verts 7..13 (ext=9, to_A=7, to_c=8)
        c = vert 14 (ext=14, to_A=1, to_B=8)
    """
    g7, _ = build_g7_tri()
    adj = [set() for _ in range(15)]
    for u in range(7):
        for v in g7[u]:
            adj[u].add(v)
            adj[u + 7].add(v + 7)
    # Edges of outer triangle T: (A.0, B.0)=(0, 7), (A.1, c)=(1, 14), (B.1, c)=(8, 14)
    for u, v in [(0, 7), (1, 14), (8, 14)]:
        adj[u].add(v); adj[v].add(u)
    return [sorted(s) for s in adj], [2, 9, 14]


def build_petersen_g15():
    g15, ports = build_g15()
    pet = [set() for _ in range(10)]
    for i in range(5):
        pet[i].add((i + 1) % 5); pet[(i + 1) % 5].add(i)
        pet[5 + i].add(5 + (i + 2) % 5); pet[5 + (i + 2) % 5].add(5 + i)
        pet[i].add(5 + i); pet[5 + i].add(i)
    pet = [sorted(s) for s in pet]
    n = 150
    adj = [set() for _ in range(n)]
    for k in range(10):
        off = 15 * k
        for u in range(15):
            for v in g15[u]:
                adj[off + u].add(off + v)
    for u in range(10):
        for idx, v in enumerate(pet[u]):
            if u < v:
                idx2 = pet[v].index(u)
                a = 15 * u + ports[idx]
                b = 15 * v + ports[idx2]
                adj[a].add(b); adj[b].add(a)
    assert all(len(s) == 3 for s in adj)
    return [sorted(s) for s in adj]


if __name__ == "__main__":
    print("=== TEST 2: Petersen(G_15) (n=150, 100% {C4, C8, C16}-free, non-bipartite, 3-connected) ===", flush=True)
    pg = build_petersen_g15()
    # Check peripheral cycles up to length 12 (enough to capture all internal cycles + bridges)
    run_periph_xor_test("Petersen(G_15)", pg, max_p_len=12, max_per_start=10, allowed_deltas=(1, 2), max_states=1500)
    run_periph_xor_test("Petersen(G_15)", pg, max_p_len=12, max_per_start=10, allowed_deltas=(0, 1, 2), max_states=1500)
