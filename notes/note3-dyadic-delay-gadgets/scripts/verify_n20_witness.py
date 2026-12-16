#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the exact minimum 20-vertex {C4, C8}-free
2-attachment cubic gadget (Note 3, Theorem 1(2) and Appendix).
"""

import json
from pathlib import Path


def main():
    data = json.loads((Path(__file__).resolve().parent / "day7_two_attachment_lrat_results.json").read_text(encoding="utf-8"))
    w = data["smallest_c4c8_free_witness_n20"]
    n = w["n"]
    assert n == 20
    edges = [tuple(map(int, e.split("-"))) for e in w["edges"].split()]
    assert len(edges) == 29, f"Expected 29 edges, got {len(edges)}"

    adj = {i: set() for i in range(n)}
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)

    assert len(adj[0]) == 2 and len(adj[1]) == 2
    assert all(len(adj[i]) == 3 for i in range(2, n))

    # Exact simple 0->1 path lengths
    plens = set()
    def dfsp(u, vis, d):
        if u == 1:
            plens.add(d)
            return
        for nb in adj[u]:
            if nb not in vis:
                vis.add(nb)
                dfsp(nb, vis, d + 1)
                vis.remove(nb)
    dfsp(0, {0}, 0)
    assert sorted(plens) == w["S_uv"], f"S(u,v) mismatch: {sorted(plens)}"

    # Exact simple cycle lengths
    clens = set()
    for s in range(n):
        def dfsc(u, vis, d):
            for nb in adj[u]:
                if nb == s and d >= 3:
                    clens.add(d)
                elif nb > s and nb not in vis:
                    vis.add(nb)
                    dfsc(nb, vis, d + 1)
                    vis.remove(nb)
        dfsc(s, {s}, 1)
    assert sorted(clens) == w["C_H"], f"C(H) mismatch: {sorted(clens)}"
    assert 4 not in clens and 8 not in clens and 16 in clens
    print(f"PASS n=20 witness: 29 edges, minS={min(plens)}, maxS={max(plens)}, ratio={max(plens)/min(plens):.2f}, C4=C8=0, C16 present.")


if __name__ == "__main__":
    main()
