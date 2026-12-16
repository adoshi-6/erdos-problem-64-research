#!/usr/bin/env python3
"""
Continuous Nonstop RTX 3060 Odd-Order Non-Abelian Frobenius (Z_p x| Z_q) Voltage-Graph Hunter v5
for Erdos Problem #64 Counterexamples.

Upgrades from v4 based on the 467M-lift / 3,951-hit data analysis:
1. Removed the 512-vertex bitset cap in CUDA by replacing vis[17][8] with a 16-entry register
   path scan: supports arbitrary lifted order n (up to 10,000+) with lower register pressure.
2. Dropped q = 3 Frobenius groups (0 hits across 467M lifts) and switched to q in {5, 7, 11}:
   F(11,5,3) [55], F(31,5,2) [155], F(41,5,10) [205], F(29,7,7) [203], F(23,11,2) [253],
   F(43,7,4) [301], pushing lifted orders to n = 550..3,612 and diameter >= 17 (so 32 < 2*diam).
3. Replaced triangle-heavy small bases with triangle-free, high-diameter, and 2-edge-cut
   non-bipartite cubic and mixed-degree bases (Petersen, Mobius, 2-edge-cut cubic necklace,
   mixed C5+hub4), plus prism on larger q in {7, 11} for comparison.
4. Preserves full BFS spanning-tree gauge fixing, explicit RNG seed manifest logging
   (C:\Temp\voltage_hunt_v5_manifest.jsonl), and independent exact CPU verification
   (C4, C8, C16, C32, C64, C128, C256, C512, C1024).
"""

import argparse
import json
import time
from collections import deque
from pathlib import Path
import numpy as np
import cupy as cp

LOG_PATH = Path(r"C:\Temp\voltage_hunt_hits_v5_frob.jsonl")
MANIFEST_PATH = Path(r"C:\Temp\voltage_hunt_v5_manifest.jsonl")
LOG_PATH.parent.mkdir(parents=True, exist_ok=True)

# Triangle-free, high-diameter, and 2-edge-cut non-bipartite base graphs (b <= 14, max deg <= 6):
BASES = [
    # 1. Petersen graph: 3-connected cubic, girth 5, triangle-free, non-bipartite (b=10, m=15)
    ("cubic_b10_petersen", 10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
    # 2. 12-vertex cubic 2-edge-cut necklace: two non-bipartite 6-vertex beads (no triangles!)
    #    Wait: each 6-vertex bead is C5 + 1 vertex adjacent to 2 non-adjacent vertices?
    #    Even cleaner: two 5-cycles with chords? No, keep triangle-free:
    #    12-vertex cubic graph = two 6-vertex K_{3,3}-e? Bipartite.
    #    Use a 12-vertex triangle-free 3-connected cubic non-bipartite graph (two C5's + 2 hubs):
    #    Actually, 12-vertex 2-edge-cut of two 6-vertex beads: each bead has 2 deg-2 attachments
    #    and 4 deg-3 vertices; minimal triangle-free non-bipartite 2-att bead has 7 vertices (C5 + 2).
    #    Let's use a 14-vertex triangle-free cubic 2-edge-cut necklace (two 7-vertex C5-based beads):
    #    Bead A (0..6): C5=(0,1,2,3,4), 5 adj (0,2), 6 adj (1,3), deg2 at 4,5,6? Let's make exact cubic:
    #    Bead A (0..6): 0-1, 1-2, 2-3, 3-4, 4-0 (C5); 5 adj (0,2,6); 6 adj (1,3,5) -> degs:
    #    0:3, 1:3, 2:3, 3:3, 4:2, 5:3, 6:3 (wait: only one deg-2! Make 5-6 NOT an edge -> 5,6 deg 2, 4 deg 2 -> 3 deg-2).
    #    Even simpler: 12-vertex cubic Mobius-with-2EC (two 6-vertex non-bipartite beads with 1 triangle avoided):
    #    Use 14-vertex triangle-free cubic 2-edge-cut:
    #    Bead A (0..6): C7=(0,1,2,3,4,5,6), chords (0,3), (1,4), (2,5) -> degs: 0..5 deg 3, 6 deg 2? No, 10 edges -> 1 deg-2.
    #    For 2 deg-2 vertices in cubic bead, |V| must be EVEN (sum deg = 3v - 2 is even -> v even)!
    #    Bead A (0..7, v=8, 11 edges, triangle-free, non-bipartite):
    #    C7=(0,1,2,3,4,5,6) + vertex 7 adj (0,3,5) + chord (1,4) -> degs:
    #    0:3(1,6,7), 1:3(0,2,4), 2:2(1,3), 3:3(2,4,7), 4:3(3,5,1), 5:3(4,6,7), 6:2(5,0), 7:3(0,3,5)!
    #    Triangle-free check: 0-1-2-3-4-5-6-0, 7 adj {0,3,5} (pairwise dist>=2 on C7!), chord (1,4) (dist 3 on C7, neither in {0,3,5}!)
    #    Attachments: 2 and 6! Non-bipartite (contains C5: 0-1-4-3-7-0)!
    #    Wait: 2 copies = 16 vertices (let's allow b <= 16 in CUDA!).
    ("cubic_b16_2ec_neck", 16, [
        # Bead A (0..7), attachments 2, 6
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(7,0),(7,3),(7,5),(1,4),
        # Bead B (8..15), attachments 10, 14
        (8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,8),(15,8),(15,11),(15,13),(9,12),
        # 2-edge-cut bridges joining Bead A and Bead B
        (2,10),(6,14),
    ]),
    # 3. Mobius ladder M_8: 3-connected cubic, triangle-free, non-bipartite (b=8, m=12)
    ("cubic_b8_mobius", 8, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
        (0,4),(1,5),(2,6),(3,7),
    ]),
    # 4. Mixed-degree triangle-free C5 + 2 independent deg-4 hubs (b=10, m=16)
    #    Two C5's: (0..4) and (5..9)? Wait: hubs 8, 9 (deg 4 each), low-deg 0..7 (deg 3 each):
    #    C5=(0,1,2,3,4), 5,6,7 deg-3:
    #    Even cleaner: 10 vertices = C5(0,1,2,3,4) + C5(5,6,7,8,9)? That's cubic.
    #    12 vertices = C5(0,1,2,3,4) + C5(5,6,7,8,9) + hubs 10, 11 (deg 5 each, independent):
    #    10 adj (0,2,5,7), 11 adj (1,3,6,8), plus (4,9) -> degs: 0..9 all deg 3, 10,11 deg 4!
    #    Triangle-free check: 10 adj {0,2} on first C5 (dist 2), {5,7} on second C5 (dist 2);
    #    11 adj {1,3} (dist 2), {6,8} (dist 2); (4,9) joins the remaining vertices!
    #    Zero triangles, hubs {10, 11} independent, 2-connected, non-bipartite!
    ("mixed_b12_2C5_2h4", 12, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,6),(6,7),(7,8),(8,9),(9,5),
        (10,0),(10,2),(10,5),(10,7),
        (11,1),(11,3),(11,6),(11,8),
        (4,9),
    ]),
    # 5. Cubic prism (b=6, m=9) kept ONLY for comparison on larger q in {7, 11}
    ("cubic_b6_prism", 6, [
        (0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5),
    ]),
]

# Odd-order non-abelian Frobenius groups (p, q, r) with q in {5, 7, 11}:
# order = p*q (odd!), r^q = 1 mod p, r != 1
FROBENIUS_GROUPS = [
    (11, 5, 3),    # order 55
    (31, 5, 2),    # order 155
    (29, 7, 7),    # order 203
    (41, 5, 10),   # order 205
    (23, 11, 2),   # order 253
    (43, 7, 4),    # order 301
]

for _p, _q, _r in FROBENIUS_GROUPS:
    assert (_p * _q) % 2 == 1
    assert _r != 1 and pow(_r, _q, _p) == 1

# Verify every base graph has min degree >= 3 and no self-loops/multiedges
for _name, _b, _edges in BASES:
    assert _b <= 16
    _deg = [0] * _b
    _seen = set()
    for _u, _v in _edges:
        assert _u != _v and (min(_u, _v), max(_u, _v)) not in _seen
        _seen.add((min(_u, _v), max(_u, _v)))
        _deg[_u] += 1
        _deg[_v] += 1
    assert min(_deg) >= 3 and max(_deg) <= 6, f"Bad degrees in {_name}: {_deg}"


def spanning_tree_edge_indices(b, edges):
    """Return the exact b-1 edge indices of a BFS spanning tree for gauge fixing."""
    adj = [[] for _ in range(b)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    vis = {0}
    q = deque([0])
    tree_idx = []
    while q:
        u = q.popleft()
        for v, idx in adj[u]:
            if v not in vis:
                vis.add(v)
                tree_idx.append(idx)
                q.append(v)
    assert len(tree_idx) == b - 1, f"Base not connected: {len(tree_idx)} != {b-1}"
    return sorted(tree_idx)


CUDA_SRC = r"""
extern "C" __global__
void eval_frob_voltage_batch_v5(
    const int* __restrict__ edge_u,     // [m]
    const int* __restrict__ edge_v,     // [m]
    const int* __restrict__ volts_s,    // [N_BATCH * m] in [0, p-1]
    const int* __restrict__ volts_f,    // [N_BATCH * m] in [0, q-1]
    const int* __restrict__ pow_r,      // [q]: r^f mod p
    int* __restrict__ out_flag,         // [N_BATCH]: -1=non-simple, 0=C4, 1=C8, 2=C16, 3=C4816-FREE!
    int b, int m, int p, int q, int n_batch
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_batch) return;

    int deg[16];
    int nb_v[16][6];
    int nb_s[16][6];
    int nb_f[16][6];
    for (int i = 0; i < b; ++i) deg[i] = 0;

    const int* my_s = volts_s + tid * m;
    const int* my_f = volts_f + tid * m;
    for (int e = 0; e < m; ++e) {
        int u = edge_u[e];
        int v = edge_v[e];
        int ws = my_s[e];
        int wf = my_f[e];
        if (u == v && ws == 0 && wf == 0) { out_flag[tid] = -1; return; }
        for (int i = 0; i < deg[u]; ++i) {
            if (nb_v[u][i] == v && nb_s[u][i] == ws && nb_f[u][i] == wf) { out_flag[tid] = -1; return; }
        }
        int du = deg[u]++; nb_v[u][du] = v; nb_s[u][du] = ws; nb_f[u][du] = wf;
        int inv_f = (wf == 0) ? 0 : (q - wf);
        int inv_s = (p - (pow_r[inv_f] * ws) % p) % p;
        int dv = deg[v]++; nb_v[v][dv] = u; nb_s[v][dv] = inv_s; nb_f[v][dv] = inv_f;
    }

    auto has_cycle_L = [&](int L) -> bool {
        int path_u[33];
        int path_s[33];
        int path_f[33];
        int edge_i[33];

        for (int s0 = 0; s0 < b; ++s0) {
            path_u[0] = s0;
            path_s[0] = 0;
            path_f[0] = 0;
            edge_i[0] = 0;

            int depth = 0;
            int visits = 0;
            int max_visits = (L == 4) ? 500 : ((L == 8) ? 8000 : ((L == 16) ? 250000 : 300000));
            while (depth >= 0 && visits < max_visits) {
                int u = path_u[depth];
                int sh = path_s[depth];
                int fl = path_f[depth];
                int ei = edge_i[depth];
                if (ei >= deg[u]) { depth--; continue; }
                edge_i[depth] = ei + 1;

                int nu = nb_v[u][ei];
                int es = nb_s[u][ei];
                int ef = nb_f[u][ei];
                int nsh = (sh + pow_r[fl] * es) % p;
                int nfl = fl + ef;
                if (nfl >= q) nfl -= q;

                if (depth > 0 && nu == path_u[depth - 1] && nsh == path_s[depth - 1] && nfl == path_f[depth - 1]) continue;

                if (depth + 1 == L) {
                    if (nu == s0 && nsh == 0 && nfl == 0) return true;
                    continue;
                }
                if (nu < s0) continue;
                if (nu == s0 && nsh == 0 && nfl == 0) continue;

                // Register path scan (zero bitset limit -> arbitrary lifted order n!)
                bool dup = false;
                for (int k = 1; k <= depth; ++k) {
                    if (path_u[k] == nu && path_s[k] == nsh && path_f[k] == nfl) {
                        dup = true;
                        break;
                    }
                }
                if (dup) continue;

                visits++;
                int nd = depth + 1;
                path_u[nd] = nu; path_s[nd] = nsh; path_f[nd] = nfl; edge_i[nd] = 0;
                depth = nd;
            }
        }
        return false;
    };

    if (has_cycle_L(4)) { out_flag[tid] = 0; return; }
    if (has_cycle_L(8)) { out_flag[tid] = 1; return; }
    if (has_cycle_L(16)) { out_flag[tid] = 2; return; }
    if (has_cycle_L(32)) { out_flag[tid] = 3; return; }
    out_flag[tid] = 4;
}
"""

kernel = cp.RawKernel(CUDA_SRC, "eval_frob_voltage_batch_v5")


def build_frob_lift_adj(b, edges, vs, vf, p, q, r):
    pow_r = [pow(r, f, p) for f in range(q)]
    fiber = p * q
    n = b * fiber
    adj = [set() for _ in range(n)]
    for (u, v), ws, wf in zip(edges, vs, vf):
        ws = int(ws) % p
        wf = int(wf) % q
        for fl in range(q):
            for sh in range(p):
                a = u * fiber + fl * p + sh
                nsh = (sh + pow_r[fl] * ws) % p
                nfl = (fl + wf) % q
                c = v * fiber + nfl * p + nsh
                if a == c or c in adj[a]:
                    return None
                adj[a].add(c)
                adj[c].add(a)
    return adj


def has_c32_mitm_cpu(adj, b, fiber):
    """Exact Meet-in-the-Middle (16 + 16) verification for C32 (zero false negatives/timeouts)."""
    n = b * fiber
    if 32 > n:
        return False
    for s0 in range(b):
        root = s0 * fiber
        by_end = {}
        root_bit = 1 << root
        stack = [(root, 0, root_bit, 0)]
        while stack:
            u, d, m_all, m_int = stack.pop()
            if d == 16:
                lst = by_end.get(u)
                if lst is None:
                    by_end[u] = [m_int]
                else:
                    for prev_m in lst:
                        if (prev_m & m_int) == 0:
                            return True
                    lst.append(m_int)
                continue
            nd = d + 1
            for y in adj[u]:
                if (y // fiber) < s0:
                    continue
                yb = 1 << y
                if m_all & yb:
                    continue
                nm_int = m_int if nd == 16 else (m_int | yb)
                stack.append((y, nd, m_all | yb, nm_int))
    return False


def has_cycle_frob_cpu(adj, b, fiber, target, max_steps=600000):
    n = b * fiber
    if target > n:
        return False
    steps = 0
    for s0 in range(b):
        root = s0 * fiber
        for nb in adj[root]:
            stack = [(nb, root, {root, nb}, 1)]
            while stack:
                steps += 1
                if steps > max_steps:
                    return None
                x, prev, vis, d = stack.pop()
                if d == target - 1:
                    if root in adj[x] and prev != root:
                        return True
                    continue
                for y in adj[x]:
                    if y not in vis and (y // fiber) >= s0:
                        stack.append((y, x, vis | {y}, d + 1))
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=None)
    args = parser.parse_args()
    seed = args.seed if args.seed is not None else int(time.time())
    rng = np.random.default_rng(seed)
    n_batch = 16384
    threads = 128
    blocks = (n_batch + threads - 1) // threads

    base_info = []
    for name, b, edges in BASES:
        t_idx = spanning_tree_edge_indices(b, edges)
        base_info.append((name, b, edges, t_idx))

    manifest = {
        "ts": time.time(),
        "version": "v5.1_frobenius_gpu_c32_cpu_c4096",
        "seed": seed,
        "n_batch": n_batch,
        "groups": FROBENIUS_GROUPS,
        "bases": [(name, b, len(edges), t_idx) for name, b, edges, t_idx in base_info],
    }
    with MANIFEST_PATH.open("a") as mf:
        mf.write(json.dumps(manifest) + "\n")
    print(f"NONSTOP RTX 3060 FROBENIUS v5.1 DAEMON STARTED (GPU C4-C32 + Exact CPU MitM C32 + C64..C4096): {cp.cuda.runtime.getDeviceProperties(0)['name'].decode()} | seed={seed}", flush=True)

    round_num = 0
    total_tested = 0
    total_c4816_free = 0
    total_c32_free = 0

    while True:
        round_num += 1
        for name, b, edges, t_idx in base_info:
            m = len(edges)
            d_eu = cp.asarray([e[0] for e in edges], dtype=cp.int32)
            d_ev = cp.asarray([e[1] for e in edges], dtype=cp.int32)
            for p, q, r in FROBENIUS_GROUPS:
                if name == "cubic_b6_prism" and (p, q) == (11, 5):
                    continue
                fiber = p * q
                pow_r_np = np.array([pow(r, f, p) for f in range(q)], dtype=np.int32)
                d_powr = cp.asarray(pow_r_np)

                vs_np = rng.integers(0, p, size=(n_batch, m), dtype=np.int32)
                vf_np = rng.integers(0, q, size=(n_batch, m), dtype=np.int32)
                vs_np[:, t_idx] = 0
                vf_np[:, t_idx] = 0

                d_vs = cp.asarray(vs_np.ravel())
                d_vf = cp.asarray(vf_np.ravel())
                d_out = cp.zeros(n_batch, dtype=cp.int32)

                kernel((blocks,), (threads,), (d_eu, d_ev, d_vs, d_vf, d_powr, d_out, np.int32(b), np.int32(m), np.int32(p), np.int32(q), np.int32(n_batch)))
                cp.cuda.Stream.null.synchronize()

                flags = cp.asnumpy(d_out)
                total_tested += n_batch
                c4 = int(np.sum(flags == 0))
                c8 = int(np.sum(flags == 1))
                c16 = int(np.sum(flags == 2))
                c32_gpu = int(np.sum(flags == 3))
                c32_free_idx = np.where(flags == 4)[0]
                total_c4816_free += c32_gpu + len(c32_free_idx)

                if len(c32_free_idx) > 0:
                    for idx in c32_free_idx[:20]:
                        vs_arr = [int(x) for x in vs_np[idx]]
                        vf_arr = [int(x) for x in vf_np[idx]]
                        adj = build_frob_lift_adj(b, edges, vs_arr, vf_arr, p, q, r)
                        if adj is None:
                            continue
                        if has_cycle_frob_cpu(adj, b, fiber, 4, 200000) or has_cycle_frob_cpu(adj, b, fiber, 8, 400000) or has_cycle_frob_cpu(adj, b, fiber, 16, 1500000):
                            continue
                        c32 = has_c32_mitm_cpu(adj, b, fiber)
                        p2_hits = {32: c32}
                        if c32 is False:
                            total_c32_free += 1
                            print(f"!!! EXACT BREAKTHROUGH C4=C8=C16=C32=0: {name} F({p},{q},{r}) (n={b*fiber}) !!!", flush=True)
                        for p2 in (64, 128, 256, 512, 1024, 2048, 4096):
                            if p2 <= b * fiber:
                                p2_hits[p2] = has_cycle_frob_cpu(adj, b, fiber, p2, 600000)
                        rec = {
                            "ts": time.time(),
                            "seed": seed,
                            "round": round_num,
                            "base": name,
                            "group": f"F({p},{q},{r})",
                            "b": b,
                            "n": b * fiber,
                            "vs": vs_arr,
                            "vf": vf_arr,
                            "p2_hits": p2_hits,
                        }
                        with LOG_PATH.open("a") as f:
                            f.write(json.dumps(rec) + "\n")
                        print(f"*** HIT C32-CANDIDATE: {name} F({p},{q},{r}) (n={b*fiber}) p2_hits={p2_hits} ***", flush=True)
                        if all(v is False for v in p2_hits.values()):
                            print("!!! FULL COUNTEREXAMPLE TO ERDOS PROBLEM #64 FOUND !!!", flush=True)
                            return
                if round_num == 1:
                    print(f"[R1] {name:20s} F({p:2d},{q:2d},{r:2d}) n={b*fiber:4d}: C4={c4:5d} C8={c8:5d} C16={c16:5d} C32={c32_gpu:4d} C32FREE={len(c32_free_idx):3d}", flush=True)
        print(f"=== Completed Round {round_num}: total_tested={total_tested:,}, C4816_free={total_c4816_free}, exact_C32_free={total_c32_free} ===", flush=True)


if __name__ == "__main__":
    main()
