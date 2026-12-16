#!/usr/bin/env python3
"""
Day 1 Control (2026-12-11):
Verify the exact 1-subdivision equivalence between M_3(Q) and the suppressed
4-regular multigraph H = H_1 U H_2 on W vertices for all three polygon bases:
  - PG(2,3)   (W = 13)
  - GQ(3,3)   (W = 40)
  - Levi(H(3)) (W = 364)

Checks:
  1. Simplicity of H (zero loops, zero parallel edges).
  2. Exact girth: girth(M_3(Q)) == 2 * girth(H).
  3. Exact density of M_3(Q) == 4/3.
  4. Full simple cycle-length set match on PG(2,3) (W = 13):
       lengths(M_3(Q)) == {2 * l for l in lengths(H)}.
  5. Exact short-cycle and first-power-of-2 match on GQ(3,3) and Levi(H(3)).
"""

from __future__ import annotations

import json
import sys
import time
from collections import deque
from datetime import datetime, timezone
from pathlib import Path

REPO_SCRIPTS = Path(r"C:\Users\Aryan\.gemini\antigravity\scratch\2-degenerate-power-of-2-cycles\scripts")
sys.path.insert(0, str(REPO_SCRIPTS))

from task1_audit_theorem2b_k4 import build_levi_H3, graph_girth_bfs
from task3_first_hit_study import (
    build_levi_GQ3_3,
    build_levi_PG2_3,
    build_Mt_and_Gcyl,
    find_cycle_of_exact_length,
)


def suppress_outer_layers(m_adj: list[list[int]], W: int):
    """
    In M_3(Q), vertices 0..W-1 are Layer 0 (deg 2), W..2W-1 are Layer 1 (deg 4),
    and 2W..3W-1 are Layer 2 (deg 2). Suppressing Layers 0 and 2 yields the
    4-regular multigraph H on W vertices (0..W-1 corresponding to Layer 1).
    """
    assert len(m_adj) == 3 * W
    for v in range(W):
        assert len(m_adj[v]) == 2, f"Layer 0 vertex {v} has deg {len(m_adj[v])}"
    for v in range(W, 2 * W):
        assert len(m_adj[v]) == 4, f"Layer 1 vertex {v} has deg {len(m_adj[v])}"
    for v in range(2 * W, 3 * W):
        assert len(m_adj[v]) == 2, f"Layer 2 vertex {v} has deg {len(m_adj[v])}"

    edges = []
    for v in list(range(W)) + list(range(2 * W, 3 * W)):
        u, w = m_adj[v]
        assert W <= u < 2 * W and W <= w < 2 * W
        edges.append((u - W, w - W))

    loops = sum(1 for u, w in edges if u == w)
    seen = set()
    parallel = 0
    h_adj = [[] for _ in range(W)]
    for u, w in edges:
        e = (u, w) if u < w else (w, u)
        if e in seen:
            parallel += 1
        seen.add(e)
        h_adj[u].append(w)
        h_adj[w].append(u)

    is_simple = (loops == 0 and parallel == 0)
    degs = sorted(set(len(a) for a in h_adj))
    return h_adj, is_simple, loops, parallel, degs


def exact_full_cycle_lengths(adj: list[list[int]]) -> list[int]:
    """Exact set of all simple cycle lengths via DFS (small graphs only)."""
    n = len(adj)
    found = set()
    for s in range(n):
        visited = [False] * n
        visited[s] = True

        def dfs(u: int, depth: int):
            for w in adj[u]:
                if w == s and depth >= 3:
                    found.add(depth)
                elif w > s and not visited[w]:
                    visited[w] = True
                    dfs(w, depth + 1)
                    visited[w] = False

        dfs(s, 1)
    return sorted(found)


def is_bipartite(adj: list[list[int]]) -> bool:
    color = {}
    for s in range(len(adj)):
        if s in color:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def main():
    t0 = time.time()
    bases = [
        ("PG(2,3)", build_levi_PG2_3),
        ("GQ(3,3)", build_levi_GQ3_3),
        ("Levi(H(3))", build_levi_H3),
    ]
    results = {
        "date_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "experiment": "Day 1 control: M_3(Q) == 1-subdivision of 4-regular H",
        "bases": {},
    }

    for name, builder in bases:
        q_edges, W = builder()
        m_adj, m_edges, _ = build_Mt_and_Gcyl(q_edges, W, 3)
        h_adj, is_simple, loops, parallel, h_degs = suppress_outer_layers(m_adj, W)

        g_m = graph_girth_bfs(m_adj)
        g_h = graph_girth_bfs(h_adj)
        bip_m = is_bipartite(m_adj)
        bip_h = is_bipartite(h_adj)

        assert is_simple, f"{name}: H is not simple! loops={loops}, parallel={parallel}"
        assert h_degs == [4], f"{name}: H degrees {h_degs}"
        assert g_m == 2 * g_h, f"{name}: girth mismatch g_m={g_m}, g_h={g_h}"
        assert bip_m, f"{name}: M_3(Q) should be bipartite"
        assert m_edges * 3 == 4 * len(m_adj), f"{name}: density not 4/3"

        entry = {
            "W": W,
            "M3_vertices": len(m_adj),
            "M3_edges": m_edges,
            "M3_density": round(m_edges / len(m_adj), 6),
            "H_vertices": W,
            "H_edges": sum(len(a) for a in h_adj) // 2,
            "H_simple": is_simple,
            "H_loops": loops,
            "H_parallel": parallel,
            "H_bipartite": bip_h,
            "H_girth": g_h,
            "M3_girth": g_m,
            "girth_exact_2x": (g_m == 2 * g_h),
        }

        if W <= 15:
            h_lens = exact_full_cycle_lengths(h_adj)
            m_lens = exact_full_cycle_lengths(m_adj)
            assert m_lens == [2 * l for l in h_lens], f"{name}: cycle sets differ!"
            entry["full_cycle_lengths_H"] = h_lens
            entry["full_cycle_lengths_M3"] = m_lens
            entry["full_cycle_set_exact_2x"] = True
        else:
            # Check exact presence/absence for lengths 3..10 in H vs 6..20 (even) in M_3
            max_l = 10 if W <= 50 else 8
            checked_pairs = {}
            for l in range(3, max_l + 1):
                c_h = find_cycle_of_exact_length(h_adj, l, max_starts=W, node_budget=500000)
                c_m = find_cycle_of_exact_length(m_adj, 2 * l, max_starts=3 * W, node_budget=500000)
                has_h = c_h is not None
                has_m = c_m is not None
                assert has_h == has_m, f"{name}: mismatch at l={l} (H={has_h}, M3={has_m})"
                checked_pairs[str(l)] = {"H_has_l": has_h, "M3_has_2l": has_m}
            entry["short_cycle_range_checked_H"] = f"3..{max_l}"
            entry["short_cycle_exact_2x_match"] = True
            entry["checked_lengths"] = checked_pairs

        # First power-of-2 cycle in H (4, 8, 16, 32) vs M_3 (8, 16, 32, 64)
        first_pow2_h = None
        for p in (4, 8, 16, 32):
            if p <= W and find_cycle_of_exact_length(h_adj, p, max_starts=W, node_budget=500000) is not None:
                first_pow2_h = p
                break
        first_pow2_m = None
        for p in (4, 8, 16, 32, 64):
            if p <= 3 * W and find_cycle_of_exact_length(m_adj, p, max_starts=3 * W, node_budget=500000) is not None:
                first_pow2_m = p
                break
        assert first_pow2_m == 2 * first_pow2_h, f"{name}: pow2 mismatch H={first_pow2_h}, M3={first_pow2_m}"
        entry["first_pow2_H"] = first_pow2_h
        entry["first_pow2_M3"] = first_pow2_m
        entry["first_pow2_over_girth_H"] = round(first_pow2_h / g_h, 4)
        entry["first_pow2_over_girth_M3"] = round(first_pow2_m / g_m, 4)

        results["bases"][name] = entry
        print(
            f"PASS {name:10s}: W={W:3d}, H simple={is_simple}, H_bip={str(bip_h):5s}, "
            f"girth(H)={g_h}, girth(M3)={g_m}, first_pow2(H)={first_pow2_h}, "
            f"first_pow2(M3)={first_pow2_m}, ratio(pow2/girth)={first_pow2_h/g_h:.3f}"
        )

    results["elapsed_sec"] = round(time.time() - t0, 3)
    out_path = Path(__file__).resolve().parent / "day1_m3_subdivision_control_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nALL 3 POLYGON CONTROLS PASSED ({results['elapsed_sec']}s). Saved to {out_path.name}")


if __name__ == "__main__":
    main()
