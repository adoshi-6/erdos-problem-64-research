#!/usr/bin/env python3
"""
Step 1: End-to-end verification of the full M-adjuster series chain F
(including parity +1 adjuster, pairwise disjointness, series linking L_i,
and hitting exact powers of 2 via a long cycle closure) on random cubic graphs.

Step 2: 2-connected 2-attachment cubic gadget modulo-3 diagnostic.
Exhaustively enumerate all connected (and 2-connected) 2-attachment cubic gadgets
(2 vertices of degree 2: attachments u=0, v=1; n-2 internal vertices of degree 3)
for n = 4, 6, 8, 10 (and sample n = 12, 14, 16) to check:
  - What is the gcd of path-length differences g(J) = gcd({s - s' : s, s' in S(u, v)})?
  - Does ANY 2-connected 2-attachment cubic gadget have g(J) >= 3?
  - Does ANY 2-connected 2-attachment cubic gadget fail to have two u-v paths
    differing by 1 or 2?
"""
import json
import math
import random
import time
from collections import deque
from pathlib import Path


def make_random_cubic(n, seed):
    rng = random.Random(seed)
    for _ in range(300):
        stubs = [v for v in range(n) for _ in range(3)]
        rng.shuffle(stubs)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or v in adj[u]:
                ok = False
                break
            adj[u].add(v)
            adj[v].add(u)
        if ok:
            return [sorted(s) for s in adj]
    raise RuntimeError("Failed to sample random cubic graph")


def shortest_path(adj, src, tgt, forbidden):
    if src in forbidden or tgt in forbidden:
        return None
    parent = {src: -1}
    q = deque([src])
    while q:
        u = q.popleft()
        if u == tgt:
            path = []
            cur = tgt
            while cur != -1:
                path.append(cur)
                cur = parent[cur]
            path.reverse()
            return path
        for v in adj[u]:
            if v not in forbidden and v not in parent:
                parent[v] = u
                q.append(v)
    return None


def shortest_cycle_in(adj, allowed):
    best = None
    for s in allowed:
        dist = {s: 0}
        parent = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            if best is not None and 2 * dist[u] + 1 >= len(best):
                break
            for v in adj[u]:
                if v not in allowed:
                    continue
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    p1, p2 = [], []
                    a, b = u, v
                    while a != -1:
                        p1.append(a)
                        a = parent[a]
                    while b != -1:
                        p2.append(b)
                        b = parent[b]
                    s1 = set(p1)
                    lca = next(x for x in p2 if x in s1)
                    cyc = p1[: p1.index(lca) + 1] + list(reversed(p2[: p2.index(lca)]))
                    if best is None or len(cyc) < len(best):
                        best = cyc
    return best


def verify_series_chain(n=1000, M=10, seed=42):
    """Build M vertex-disjoint +1/+2 adjusters and wire them in series into a single chain F."""
    adj = make_random_cubic(n, seed)
    used = set()
    adjusters = []

    for idx in range(M):
        allowed = set(range(n)) - used
        C = shortest_cycle_in(adj, allowed)
        assert C is not None, f"No cycle at step {idx}"
        g = len(C)
        C_set = set(C)
        d = (g - 1) // 2
        # Pick antipodal pair (x, y) with edges into allowed - C_set
        rem = allowed - C_set
        x = y = ux = uy = None
        for i in range(g):
            a = C[i]
            b = C[(i + d) % g]
            na = [w for w in adj[a] if w in rem]
            nb = [w for w in adj[b] if w in rem]
            if na and nb and na[0] != nb[0]:
                x, y, ux, uy = a, b, na[0], nb[0]
                break
        assert x is not None, f"No antipodal pair at step {idx}"
        P_mid = shortest_path(adj, ux, uy, used | C_set)
        assert P_mid is not None and len(P_mid) >= 2
        # Pick two internal vertices of P_mid with edges into rem - set(P_mid)
        rem2 = rem - set(P_mid)
        esc = []
        for v in P_mid:
            nv = [w for w in adj[v] if w in rem2]
            if nv:
                esc.append((v, nv[0]))
        assert len(esc) >= 2, f"Not enough escaping internal vertices at step {idx}"
        a_v, a_out = esc[0]
        b_v, b_out = esc[-1]
        assert a_v != b_v and a_out != b_out
        theta = C_set | set(P_mid)
        step = 1 if g % 2 == 1 else 2
        ia = P_mid.index(a_v)
        ib = P_mid.index(b_v)
        short_arc = d
        long_arc = g - d
        assert long_arc - short_arc == step
        base_len = 1 + ia + 1 + short_arc + 1 + (len(P_mid) - 1 - ib) + 1
        # Reserve a 1-step guard neighbor for a_out and b_out (except when linking)
        adjusters.append({
            "g": g,
            "step": step,
            "base_len": base_len,
            "theta": theta,
            "a_out": a_out,
            "b_out": b_out,
        })
        used |= theta | {a_out, b_out}
        # Link immediately from previous adjuster's b_out to this adjuster's a_out!
        if idx > 0:
            src = adjusters[idx - 1]["b_out"]
            tgt = a_out
            forb = used - {src, tgt}
            L = shortest_path(adj, src, tgt, forb)
            assert L is not None, f"Failed to link adjuster {idx-1} -> {idx}"
            used |= set(L)
            adjusters[idx - 1]["link_len"] = len(L) - 1

    # Check exact achievable subset sums of steps
    steps = [a["step"] for a in adjusters]
    sums = {0}
    for s in steps:
        sums |= {x + s for x in sums}
    total_base = sum(a["base_len"] for a in adjusters) + sum(
        a.get("link_len", 0) for a in adjusters[:-1]
    )
    return {
        "n": n,
        "M": M,
        "used_verts": len(used),
        "used_frac": round(len(used) / n, 3),
        "steps": steps,
        "min_chain_len": total_base,
        "max_chain_len": total_base + sum(steps),
        "span": sum(steps),
        "has_step_1": 1 in steps,
        "contiguous_interval_if_step1": (
            sorted(sums) == list(range(sum(steps) + 1)) if 1 in steps else False
        ),
    }


def is_biconnected(n, adj):
    """Check 2-vertex-connectivity of graph on 0..n-1."""
    if n < 3:
        return False
    for skip in range(n):
        start = 1 if skip == 0 else 0
        seen = {skip, start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) != n:
            return False
    return True


def uv_path_lengths(adj, u=0, v=1):
    """Exact set of simple u-v path lengths via DFS."""
    lengths = set()
    stack = [(u, 0, 1 << u)]
    while stack:
        curr, dist, mask = stack.pop()
        for nxt in adj[curr]:
            if nxt == v:
                lengths.add(dist + 1)
            elif not (mask & (1 << nxt)):
                stack.append((nxt, dist + 1, mask | (1 << nxt)))
    return sorted(lengths)


def enumerate_2att_gadgets(n):
    """
    Exhaustively generate all simple graphs on 0..n-1 with:
      deg(0) = deg(1) = 2, deg(2..n-1) = 3, edge (0,1) absent.
    Uses canonical pruning on 0's and 1's neighbors to keep n <= 10 fast.
    """
    target_deg = [2, 2] + [3] * (n - 2)
    adj = [set() for _ in range(n)]
    deg = [0] * n
    found = []

    # Symmetry breaking:
    # 0 connects to 2 and 3.
    adj[0].update([2, 3])
    adj[2].add(0)
    adj[3].add(0)
    deg[0] = 2
    deg[2] = 1
    deg[3] = 1

    # Enumerate pairs for vertex 1 (avoiding 0):
    # Up to relabeling {2,3} and {4..n-1}, vertex 1's two neighbors can be:
    # (2, 3), (2, 4), or (4, 5) (if n >= 6).
    v1_choices = [(2, 3)]
    if n >= 5:
        v1_choices.append((2, 4))
    if n >= 6:
        v1_choices.append((4, 5))

    def backtrack(u, start_v):
        while u < n and deg[u] == target_deg[u]:
            u += 1
            start_v = u + 1
        if u == n:
            if is_biconnected(n, adj):
                adj_list = [sorted(s) for s in adj]
                S = uv_path_lengths(adj_list, 0, 1)
                found.append((adj_list, S))
            return
        need = target_deg[u] - deg[u]
        avail = [v for v in range(start_v, n) if deg[v] < target_deg[v] and v not in adj[u]]
        if len(avail) < need:
            return
        for idx, v in enumerate(avail):
            if len(avail) - idx < need:
                break
            adj[u].add(v)
            adj[v].add(u)
            deg[u] += 1
            deg[v] += 1
            backtrack(u, v + 1)
            adj[u].remove(v)
            adj[v].remove(u)
            deg[u] -= 1
            deg[v] -= 1

    for a, b in v1_choices:
        adj[1].update([a, b])
        adj[a].add(1)
        adj[b].add(1)
        deg[1] = 2
        deg[a] += 1
        deg[b] += 1
        backtrack(2, 3)
        adj[1].clear()
        adj[a].remove(1)
        adj[b].remove(1)
        deg[1] = 0
        deg[a] -= 1
        deg[b] -= 1

    return found


def sample_2att_gadgets(n, trials=2000, seed=123):
    rng = random.Random(seed)
    target_deg = [2, 2] + [3] * (n - 2)
    results = []
    for _ in range(trials):
        stubs = []
        for v, d in enumerate(target_deg):
            stubs.extend([v] * d)
        rng.shuffle(stubs)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or v in adj[u] or (u == 0 and v == 1) or (u == 1 and v == 0):
                ok = False
                break
            adj[u].add(v)
            adj[v].add(u)
        if ok and is_biconnected(n, adj):
            adj_list = [sorted(s) for s in adj]
            S = uv_path_lengths(adj_list, 0, 1)
            results.append((adj_list, S))
    return results


def analyze_spectra(items):
    max_gcd = 0
    no_diff_1_or_2 = 0
    examples_gcd_ge_3 = []
    for adj_list, S in items:
        if len(S) < 2:
            g = 0
        else:
            diffs = [S[i + 1] - S[i] for i in range(len(S) - 1)]
            g = 0
            for d in diffs:
                g = math.gcd(g, d)
        if g > max_gcd:
            max_gcd = g
        has_1_or_2 = any(abs(a - b) in (1, 2) for i, a in enumerate(S) for b in S[i + 1 :])
        if not has_1_or_2:
            no_diff_1_or_2 += 1
        if g >= 3 and len(examples_gcd_ge_3) < 3:
            examples_gcd_ge_3.append({"S": S, "gcd": g, "adj": adj_list})
    return {
        "count_2conn": len(items),
        "max_gcd_of_diffs": max_gcd,
        "count_missing_diff_1_or_2": no_diff_1_or_2,
        "examples_gcd_ge_3": examples_gcd_ge_3,
    }


def main():
    t0 = time.time()
    print("=== STEP 1: FULL M-ADJUSTER SERIES CHAIN VERIFICATION ===")
    chain_rows = []
    for n, M, seed in [(600, 10, 101), (1000, 12, 202), (1500, 15, 303)]:
        r = verify_series_chain(n=n, M=M, seed=seed)
        chain_rows.append(r)
        print(
            f"n={r['n']:4d} M={r['M']:2d} used={r['used_verts']:3d} ({r['used_frac']*100:.1f}%) "
            f"steps={r['steps']} span={r['span']} contiguous={r['contiguous_interval_if_step1']}"
        )

    print("\n=== STEP 2: 2-CONNECTED 2-ATTACHMENT GADGET MOD-3 DIAGNOSTIC ===")
    step2_exact = {}
    for n in [4, 6, 8, 10]:
        items = enumerate_2att_gadgets(n)
        st = analyze_spectra(items)
        step2_exact[str(n)] = st
        print(
            f"EXACT n={n:2d}: 2-conn={st['count_2conn']:5d} max_gcd={st['max_gcd_of_diffs']} "
            f"missing_diff_1_or_2={st['count_missing_diff_1_or_2']}"
        )

    step2_sampled = {}
    for n in [12, 14, 16]:
        items = sample_2att_gadgets(n, trials=3000, seed=500 + n)
        st = analyze_spectra(items)
        step2_sampled[str(n)] = st
        print(
            f"SAMP  n={n:2d}: 2-conn={st['count_2conn']:5d} max_gcd={st['max_gcd_of_diffs']} "
            f"missing_diff_1_or_2={st['count_missing_diff_1_or_2']}"
        )

    out = {
        "date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_sec": round(time.time() - t0, 3),
        "step1_series_chain": chain_rows,
        "step2_exact_2conn_2att": step2_exact,
        "step2_sampled_2conn_2att": step2_sampled,
    }
    out_path = Path(__file__).resolve().parent.parent / "data" / "step1_step2_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
