#!/usr/bin/env python3
"""
Independent NetworkX cross-check verifier for the four ancillary graph6 witnesses.

Uses NetworkX library implementations (from_graph6_bytes, k_core, girth,
is_bipartite, and simple_cycles with length_bound=8) so every invariant is
cross-checked independently of the stdlib algorithms in verify_witnesses.py.

Requires: networkx >= 3.3
Run from ancillary/:
    python verify_witnesses_nx.py
"""

from __future__ import annotations

import pathlib
import time
import networkx as nx


EXPECTED = {
    "witness_g5_n264.g6": dict(n=264, m=432, h=72, L=192, g=5, bip=False),
    "witness_bip_g6_n432.g6": dict(n=432, m=704, h=112, L=320, g=6, bip=True),
    "witness_pg23_n78.g6": dict(n=78, m=130, h=26, L=52, g=3, bip=False),
    "witness_gq33_n240.g6": dict(n=240, m=400, h=80, L=160, g=3, bip=False),
}


def verify_one(path: pathlib.Path, exp: dict) -> None:
    raw = path.read_bytes().strip()
    G = nx.from_graph6_bytes(raw)

    n = G.number_of_nodes()
    m = G.number_of_edges()
    degs = [d for _, d in G.degree()]
    assert min(degs) >= 3, f"{path.name}: min degree < 3"
    L = sum(1 for d in degs if d == 3)
    h = sum(1 for d in degs if d >= 4)
    delta_prime = sum(d - 4 for d in degs if d >= 4)

    # 3-core criticality via NetworkX k_core on every single edge deletion
    noncrit = 0
    for u, v in list(G.edges()):
        H = G.copy()
        H.remove_edge(u, v)
        if nx.k_core(H, k=3).number_of_nodes() > 0:
            noncrit += 1
    assert noncrit == 0, f"{path.name}: {noncrit} non-critical edges"

    # Exact girth and bipartiteness via NetworkX
    g = nx.girth(G)
    bip = nx.is_bipartite(G)

    # Exact C4 and C8 counts via NetworkX undirected simple_cycles(length_bound=8)
    c4 = 0
    c8 = 0
    for cyc in nx.simple_cycles(G, length_bound=8):
        k = len(cyc)
        if k == 4:
            c4 += 1
        elif k == 8:
            c8 += 1
    assert c4 == 0 and c8 == 0, f"{path.name}: found C4={c4}, C8={c8}"

    # Theorem 1 slack and Remark 2 edge bound
    slack = (g + 1) * L - (g - 1) * (4 * h + delta_prime)
    assert slack == 0, f"{path.name}: expected slack=0, got {slack}"
    assert m <= 2 * n - g + 1, f"{path.name}: edge bound violated"

    # Match expected parameters
    assert n == exp["n"] and m == exp["m"], f"{path.name}: (n, m) mismatch"
    assert h == exp["h"] and L == exp["L"] and delta_prime == 0, f"{path.name}: degree split mismatch"
    assert g == exp["g"] and bip == exp["bip"], f"{path.name}: girth/bipartite mismatch"

    print(
        f"PASS [nx] {path.name:<24s}: n={n:3d}, m={m:3d}, h={h:3d}, L={L:3d}, "
        f"g={g}, bip={str(bip):<5s}, nc={noncrit}, C4={c4}, C8={c8}, slack={slack}"
    )


def main() -> None:
    t0 = time.perf_counter()
    base = pathlib.Path(__file__).resolve().parent
    for fname, exp in EXPECTED.items():
        verify_one(base / fname, exp)
    dt = time.perf_counter() - t0
    print(f"\nALL 4 WITNESSES CROSS-CHECKED WITH NETWORKX {nx.__version__} ({dt:.2f}s).")


if __name__ == "__main__":
    main()
