#!/usr/bin/env python3
"""
Continuous Nonstop RTX 3060 Structured Voltage-Graph (Z_k-Lift) Hunter
for Erdos Problem #64 Counterexamples (Mixed-Degree Gap 1 & Cubic Gap 3).

Because every Z_k-lift G(B, v) is symmetric under Z_k fiber shifts, checking
simple cycles starting from the b base vertices (u, 0) checks ALL cycles of G!
Each CUDA thread evaluates an independent voltage assignment in parallel on
the RTX 3060, checking C4, C8, and C16. Any {C4, C8, C16}-free lift is verified
exhaustively on CPU for C32, C64, C128, C256 and logged to voltage_hunt_hits.jsonl.
Runs continuously nonstop across bases and lift orders until a full counterexample
is found (or stopped by the user).
"""

import json
import time
from pathlib import Path
import numpy as np
import cupy as cp

LOG_PATH = Path(r"C:\Temp\voltage_hunt_hits.jsonl")
LOG_PATH.parent.mkdir(parents=True, exist_ok=True)

# Structured base multigraphs (u, v) on b vertices:
# 1. Mixed-degree bases (independent hub(s) of deg 4, L vertices of deg 3, |L| >= 2n/3 + 1, |E| <= 2n-2)
# 2. Cubic bases (3-regular multigraphs on b = 4, 6 vertices)
BASES = [
    # Mixed-degree b=5: 1 hub (v=4, deg 4), 4 L-vertices (0..3, deg 3 each): |L|=4k >= 2/3(5k)+1, m=8k <= 10k-2
    ("mixed_b5_1h4", 5, [(4,0),(4,1),(4,2),(4,3),(0,1),(1,2),(2,3),(3,0)]),
    # Mixed-degree b=5 (variant with chord & self-loop on L):
    ("mixed_b5_1h4_v2", 5, [(4,0),(4,1),(4,2),(4,3),(0,1),(0,2),(1,3),(2,3)]),
    # Mixed-degree b=6: 1 hub (v=5, deg 4), 5 L-vertices (0..4, deg 3 -> 4 in L1, 1 in L0):
    # Wait: 4*2 + 1*3 = 11 (odd! need even sum in L) -> use 2 hubs of deg 4? 2 hubs => 4 L-verts (4*3=12, hub edges=8, L-L edges=2)
    ("mixed_b6_2h4", 6, [(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(0,1),(2,3)]),
    # Mixed-degree b=7: 1 hub (v=6, deg 4), 6 L-vertices (4 in L1, 2 in L0): L-L deg sum = 4*2 + 2*3 = 14 (7 edges!)
    ("mixed_b7_1h4", 7, [(6,0),(6,1),(6,2),(6,3),(0,4),(1,4),(2,5),(3,5),(4,5),(0,2),(1,3)]),
    # Cubic b=4 (K4 base -> 3-regular lift of order 4k)
    ("cubic_b4_K4", 4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
    # Cubic b=6 (prism base -> 3-regular lift of order 6k)
    ("cubic_b6_prism", 6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]),
    # Cubic b=6 (K3,3 base -> 3-regular lift of order 6k; odd voltages make it non-bipartite!)
    ("cubic_b6_K33", 6, [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]),
]

CUDA_SRC = r"""
extern "C" __global__
void eval_voltage_batch(
    const int* __restrict__ edge_u,     // [m]
    const int* __restrict__ edge_v,     // [m]
    const int* __restrict__ volts,      // [N_BATCH * m]
    int* __restrict__ out_flag,         // [N_BATCH]: 0=has C4, 1=C4-free has C8, 2=C48-free has C16, 3=C4816-FREE!
    int b, int m, int k, int n_batch
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_batch) return;

    // Build adjacency list of base multigraph with directed voltages:
    // Each base vertex u has at most 6 incident half-edges.
    int deg[8];
    int nb_v[8][6];
    int nb_w[8][6];
    for (int i = 0; i < b; ++i) deg[i] = 0;

    const int* my_v = volts + tid * m;
    for (int e = 0; e < m; ++e) {
        int u = edge_u[e];
        int v = edge_v[e];
        int w = my_v[e];
        // Quick simplicity check: no self-loop with voltage 0, no parallel edge with same voltage
        if (u == v && w == 0) { out_flag[tid] = -1; return; }
        for (int i = 0; i < deg[u]; ++i) {
            if (nb_v[u][i] == v && nb_w[u][i] == w) { out_flag[tid] = -1; return; }
        }
        int du = deg[u]++; nb_v[u][du] = v; nb_w[u][du] = w;
        int dv = deg[v]++; nb_v[v][dv] = u; nb_w[v][dv] = (k - w) % k;
    }

    // Check simple cycles of length L starting at (s, 0) for s in 0..b-1
    // A lifted vertex is id = u * k + shift (0 <= id < b*k <= 256 -> 4 x uint64 bitmask!)
    auto has_cycle_L = [&](int L) -> bool {
        int path_u[17];
        int path_s[17];
        int edge_i[17];
        unsigned long long vis0[17], vis1[17], vis2[17], vis3[17];

        for (int s = 0; s < b; ++s) {
            path_u[0] = s;
            path_s[0] = 0;
            edge_i[0] = 0;
            int id0 = s * k;
            vis0[0] = vis1[0] = vis2[0] = vis3[0] = 0ULL;
            if (id0 < 64) vis0[0] |= (1ULL << id0);
            else if (id0 < 128) vis1[0] |= (1ULL << (id0 - 64));
            else if (id0 < 192) vis2[0] |= (1ULL << (id0 - 128));
            else vis3[0] |= (1ULL << (id0 - 192));

            int depth = 0;
            int visits = 0;
            int max_visits = (L == 4) ? 500 : ((L == 8) ? 6000 : 120000);
            while (depth >= 0 && visits < max_visits) {
                int u = path_u[depth];
                int sh = path_s[depth];
                int ei = edge_i[depth];
                if (ei >= deg[u]) { depth--; continue; }
                edge_i[depth] = ei + 1;
                int nu = nb_v[u][ei];
                int nsh = sh + nb_w[u][ei];
                if (nsh >= k) nsh -= k;

                // Prevent immediate backtrack
                if (depth > 0 && nu == path_u[depth - 1] && nsh == path_s[depth - 1]) continue;

                if (depth + 1 == L) {
                    if (nu == s && nsh == 0) return true;
                    continue;
                }
                // Canonical symmetry: only visit vertices with base index >= s (if base == s, shift > 0)
                if (nu < s) continue;
                if (nu == s && nsh == 0) continue;

                int nid = nu * k + nsh;
                unsigned long long m0 = vis0[depth], m1 = vis1[depth], m2 = vis2[depth], m3 = vis3[depth];
                bool seen = false;
                if (nid < 64) { seen = (m0 >> nid) & 1ULL; m0 |= (1ULL << nid); }
                else if (nid < 128) { seen = (m1 >> (nid - 64)) & 1ULL; m1 |= (1ULL << (nid - 64)); }
                else if (nid < 192) { seen = (m2 >> (nid - 128)) & 1ULL; m2 |= (1ULL << (nid - 128)); }
                else { seen = (m3 >> (nid - 192)) & 1ULL; m3 |= (1ULL << (nid - 192)); }
                if (seen) continue;

                visits++;
                int nd = depth + 1;
                path_u[nd] = nu; path_s[nd] = nsh; edge_i[nd] = 0;
                vis0[nd] = m0; vis1[nd] = m1; vis2[nd] = m2; vis3[nd] = m3;
                depth = nd;
            }
        }
        return false;
    };

    if (has_cycle_L(4)) { out_flag[tid] = 0; return; }
    if (has_cycle_L(8)) { out_flag[tid] = 1; return; }
    if (has_cycle_L(16)) { out_flag[tid] = 2; return; }
    out_flag[tid] = 3;
}
"""

kernel = cp.RawKernel(CUDA_SRC, "eval_voltage_batch")


def build_lift_adj(b, edges, volts, k):
    n = b * k
    adj = [set() for _ in range(n)]
    for (u, v), w in zip(edges, volts):
        w = int(w) % k
        for s in range(k):
            a = u * k + s
            c = v * k + ((s + w) % k)
            if a == c or c in adj[a]:
                return None
            adj[a].add(c)
            adj[c].add(a)
    return adj


def has_cycle_lift_cpu(adj, b, k, target):
    n = b * k
    if target > n:
        return False
    # Check only starting at base vertices (s, 0) for s in 0..b-1!
    for s in range(b):
        root = s * k
        for nb in adj[root]:
            stack = [(nb, root, {root, nb}, 1)]
            while stack:
                x, prev, vis, d = stack.pop()
                if d == target - 1:
                    if root in adj[x] and prev != root:
                        return True
                    continue
                for y in adj[x]:
                    if y not in vis and (y // k) >= s:
                        stack.append((y, x, vis | {y}, d + 1))
    return False


def main():
    print("NONSTOP RTX 3060 VOLTAGE-GRAPH DAEMON STARTED:", cp.cuda.runtime.getDeviceProperties(0)["name"].decode(), flush=True)
    rng = np.random.default_rng(int(time.time()))
    n_batch = 16384
    threads = 128
    blocks = (n_batch + threads - 1) // threads
    k_list = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 37]
    round_num = 0
    total_tested = 0
    total_c4816_free = 0

    while True:
        round_num += 1
        for name, b, edges in BASES:
            m = len(edges)
            d_eu = cp.asarray([e[0] for e in edges], dtype=cp.int32)
            d_ev = cp.asarray([e[1] for e in edges], dtype=cp.int32)
            for k in k_list:
                if b * k > 256:
                    continue
                volts_np = rng.integers(0, k, size=(n_batch, m), dtype=np.int32)
                # Spanning-tree gauge fixing: set first edge to 0 to remove trivial shift symmetry
                volts_np[:, 0] = 0
                d_volts = cp.asarray(volts_np.ravel())
                d_out = cp.zeros(n_batch, dtype=cp.int32)

                kernel((blocks,), (threads,), (d_eu, d_ev, d_volts, d_out, np.int32(b), np.int32(m), np.int32(k), np.int32(n_batch)))
                cp.cuda.Stream.null.synchronize()

                flags = cp.asnumpy(d_out)
                total_tested += n_batch
                c48_free = int(np.sum(flags >= 2))
                c4816_idx = np.where(flags == 3)[0]

                if len(c4816_idx) > 0:
                    for idx in c4816_idx[:5]:
                        v_arr = [int(x) for x in volts_np[idx]]
                        adj = build_lift_adj(b, edges, v_arr, k)
                        if adj is None:
                            continue
                        # Exact CPU verification of C4, C8, C16, C32, C64, C128
                        if has_cycle_lift_cpu(adj, b, k, 4) or has_cycle_lift_cpu(adj, b, k, 8) or has_cycle_lift_cpu(adj, b, k, 16):
                            continue
                        total_c4816_free += 1
                        p2_hits = {}
                        for p2 in (32, 64, 128, 256):
                            if p2 <= b * k:
                                p2_hits[p2] = has_cycle_lift_cpu(adj, b, k, p2)
                        rec = {
                            "ts": time.time(),
                            "base": name,
                            "b": b,
                            "k": k,
                            "n": b * k,
                            "volts": v_arr,
                            "p2_hits": p2_hits,
                        }
                        with LOG_PATH.open("a") as f:
                            f.write(json.dumps(rec) + "\n")
                        print(f"*** HIT C4=C8=C16=0: {name} k={k} n={b*k} volts={v_arr} p2_hits={p2_hits} ***", flush=True)
                        if not any(p2_hits.values()):
                            print("!!! FULL COUNTEREXAMPLE TO ERDOS PROBLEM #64 FOUND !!!", flush=True)
                            return
                if round_num == 1 and k in (13, 19, 25, 31):
                    print(f"[R{round_num}] {name} k={k} (n={b*k}): tested={n_batch}, C48-free={c48_free}, C4816_cand={len(c4816_idx)}, total_tested={total_tested}", flush=True)
        print(f"=== Completed Round {round_num}: total_tested={total_tested:,}, verified_C4816_free={total_c4816_free} ===", flush=True)


if __name__ == "__main__":
    main()
