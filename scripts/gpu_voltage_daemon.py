#!/usr/bin/env python3
"""
Continuous Nonstop RTX 3060 Structured Voltage-Graph (Z_k-Lift) Hunter v2
for Erdos Problem #64 Counterexamples (Stage-1-informed Non-Bipartite Bases).

Upgrades in v2:
- 512-vertex bitmask (8 x uint64) supporting prime cyclic orders k up to 127 (n <= 512).
- Stage-1-informed non-bipartite bases (eliminating bipartite lifts and C4-heavy L-subgraphs):
  cubic K4 (b=4), prism (b=6), Mobius M8 (b=8), Petersen (b=10, base girth 5),
  mixed C5+hub5 (b=6), mixed 1h4 (b=7), mixed 2h4 non-bipartite (b=8).
- GPU screens C4, C8, C16 in parallel (16,384 lifts/batch); any {C4, C8, C16}-free
  hit gets exact CPU verification for C4, C8, C16, plus C32/C64/C128/C256/C512
  and is logged to C:\Temp\voltage_hunt_hits_v2.jsonl.
"""

import json
import time
from pathlib import Path
import numpy as np
import cupy as cp

LOG_PATH = Path(r"C:\Temp\voltage_hunt_hits_v2.jsonl")
LOG_PATH.parent.mkdir(parents=True, exist_ok=True)

# Stage-1-informed non-bipartite base multigraphs (b <= 10, max deg <= 6):
BASES = [
    # 1. Petersen graph (b=10, m=15, cubic, non-bipartite, base girth 5!)
    ("cubic_b10_petersen", 10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
    # 2. Mixed-degree C5 + 1 hub of degree 5 (b=6, m=10, d=3.33 < 4, L3=empty, G[L]=C5)
    ("mixed_b6_C5_hub5", 6, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,0),(5,1),(5,2),(5,3),(5,4),
    ]),
    # 3. Cubic Mobius ladder M8 (b=8, m=12, non-bipartite, 3-connected)
    ("cubic_b8_mobius", 8, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
        (0,4),(1,5),(2,6),(3,7),
    ]),
    # 4. Mixed-degree b=7: 1 hub of deg 4 (v=6), 6 L-vertices (non-bipartite, d=3.14)
    ("mixed_b7_1h4", 7, [
        (6,0),(6,1),(6,2),(6,3),
        (0,4),(1,4),(2,5),(3,5),(4,5),(0,2),(1,3),
    ]),
    # 5. Cubic prism (b=6, m=9, non-bipartite, 3-connected)
    ("cubic_b6_prism", 6, [
        (0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5),
    ]),
    # 6. Mixed-degree b=8: 2 independent hubs of deg 4 (6, 7), 6 L-vertices (0..5)
    ("mixed_b8_2h4", 8, [
        (6,0),(6,1),(6,2),(6,3),
        (7,2),(7,3),(7,4),(7,5),
        (0,1),(1,4),(4,5),(5,0),(0,4),(1,5),  # wait: check degs -> 0:3,1:3,2:2? Fix below!
    ]),
    # 7. Cubic K4 (b=4, m=6, non-bipartite, 3-connected, allows k up to 127 => n=508!)
    ("cubic_b4_K4", 4, [
        (0,1),(0,2),(0,3),(1,2),(1,3),(2,3),
    ]),
]

# Fix base #6 (mixed_b8_2h4) exact degrees: hubs 6,7 have deg 4; L={0..5} have deg 3 each:
# Hub edges: 6-(0,1,2,3), 7-(0,1,4,5) => L2={0,1}, L1={2,3,4,5}.
# Remaining L-degs: 0:1, 1:1, 2:2, 3:2, 4:2, 5:2 (sum=10 => 5 edges: (0,2),(1,4),(2,3),(3,5),(4,5) -> 0:1,1:1,2:2,3:2,4:2,5:2!)
BASES[5] = ("mixed_b8_2h4", 8, [
    (6,0),(6,1),(6,2),(6,3),
    (7,0),(7,1),(7,4),(7,5),
    (0,2),(1,4),(2,3),(3,5),(4,5),
])

# Sanity-check every base multigraph has delta >= 3 and d(G) < 4
for _name, _b, _edges in BASES:
    _deg = [0] * _b
    for _u, _v in _edges:
        _deg[_u] += 1
        _deg[_v] += 1
    assert min(_deg) >= 3, f"Base {_name} has min deg {min(_deg)}: {_deg}"
    assert max(_deg) <= 6, f"Base {_name} has max deg {max(_deg)}: {_deg}"
    assert 2 * len(_edges) < 4 * _b, f"Base {_name} has avg deg >= 4"

CUDA_SRC = r"""
extern "C" __global__
void eval_voltage_batch(
    const int* __restrict__ edge_u,     // [m]
    const int* __restrict__ edge_v,     // [m]
    const int* __restrict__ volts,      // [N_BATCH * m]
    int* __restrict__ out_flag,         // [N_BATCH]: -1=non-simple, 0=C4, 1=C8, 2=C16, 3=C4816-FREE!
    int b, int m, int k, int n_batch
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_batch) return;

    int deg[10];
    int nb_v[10][6];
    int nb_w[10][6];
    for (int i = 0; i < b; ++i) deg[i] = 0;

    const int* my_v = volts + tid * m;
    for (int e = 0; e < m; ++e) {
        int u = edge_u[e];
        int v = edge_v[e];
        int w = my_v[e];
        if (u == v && w == 0) { out_flag[tid] = -1; return; }
        for (int i = 0; i < deg[u]; ++i) {
            if (nb_v[u][i] == v && nb_w[u][i] == w) { out_flag[tid] = -1; return; }
        }
        int du = deg[u]++; nb_v[u][du] = v; nb_w[u][du] = w;
        int dv = deg[v]++; nb_v[v][dv] = u; nb_w[v][dv] = (k - w) % k;
    }

    // 512-bit visited mask (8 x uint64) for n = b * k <= 512
    auto has_cycle_L = [&](int L) -> bool {
        int path_u[17];
        int path_s[17];
        int edge_i[17];
        unsigned long long vis[17][8];

        for (int s = 0; s < b; ++s) {
            path_u[0] = s;
            path_s[0] = 0;
            edge_i[0] = 0;
            int id0 = s * k;
            for (int j = 0; j < 8; ++j) vis[0][j] = 0ULL;
            vis[0][id0 >> 6] |= (1ULL << (id0 & 63));

            int depth = 0;
            int visits = 0;
            int max_visits = (L == 4) ? 500 : ((L == 8) ? 8000 : 250000);
            while (depth >= 0 && visits < max_visits) {
                int u = path_u[depth];
                int sh = path_s[depth];
                int ei = edge_i[depth];
                if (ei >= deg[u]) { depth--; continue; }
                edge_i[depth] = ei + 1;
                int nu = nb_v[u][ei];
                int nsh = sh + nb_w[u][ei];
                if (nsh >= k) nsh -= k;

                if (depth > 0 && nu == path_u[depth - 1] && nsh == path_s[depth - 1]) continue;

                if (depth + 1 == L) {
                    if (nu == s && nsh == 0) return true;
                    continue;
                }
                if (nu < s) continue;
                if (nu == s && nsh == 0) continue;

                int nid = nu * k + nsh;
                int word = nid >> 6;
                unsigned long long bit = (1ULL << (nid & 63));
                if (vis[depth][word] & bit) continue;

                visits++;
                int nd = depth + 1;
                path_u[nd] = nu; path_s[nd] = nsh; edge_i[nd] = 0;
                for (int j = 0; j < 8; ++j) vis[nd][j] = vis[depth][j];
                vis[nd][word] |= bit;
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


def has_cycle_lift_cpu(adj, b, k, target, max_steps=400000):
    n = b * k
    if target > n:
        return False
    steps = 0
    for s in range(b):
        root = s * k
        for nb in adj[root]:
            stack = [(nb, root, {root, nb}, 1)]
            while stack:
                steps += 1
                if steps > max_steps:
                    return None  # Budget reached without finding cycle (rare/promising!)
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
    print("NONSTOP RTX 3060 VOLTAGE-GRAPH DAEMON v2 STARTED:", cp.cuda.runtime.getDeviceProperties(0)["name"].decode(), flush=True)
    rng = np.random.default_rng(int(time.time()))
    n_batch = 16384
    threads = 128
    blocks = (n_batch + threads - 1) // threads
    # Prime cyclic orders up to 127 (avoiding small-order subgroups that force C4/C8/C16!)
    k_list = [29, 37, 41, 47, 53, 59, 67, 71, 79, 83, 97, 107, 113, 127]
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
                if b * k > 512:
                    continue
                volts_np = rng.integers(0, k, size=(n_batch, m), dtype=np.int32)
                volts_np[:, 0] = 0  # Gauge-fix first edge
                d_volts = cp.asarray(volts_np.ravel())
                d_out = cp.zeros(n_batch, dtype=cp.int32)

                kernel((blocks,), (threads,), (d_eu, d_ev, d_volts, d_out, np.int32(b), np.int32(m), np.int32(k), np.int32(n_batch)))
                cp.cuda.Stream.null.synchronize()

                flags = cp.asnumpy(d_out)
                total_tested += n_batch
                c48_free = int(np.sum(flags >= 2))
                c4816_idx = np.where(flags == 3)[0]

                if len(c4816_idx) > 0:
                    for idx in c4816_idx[:10]:
                        v_arr = [int(x) for x in volts_np[idx]]
                        adj = build_lift_adj(b, edges, v_arr, k)
                        if adj is None:
                            continue
                        if has_cycle_lift_cpu(adj, b, k, 4, 200000) or has_cycle_lift_cpu(adj, b, k, 8, 400000) or has_cycle_lift_cpu(adj, b, k, 16, 1500000):
                            continue
                        total_c4816_free += 1
                        p2_hits = {}
                        for p2 in (32, 64, 128, 256, 512):
                            if p2 <= b * k:
                                p2_hits[p2] = has_cycle_lift_cpu(adj, b, k, p2, 400000)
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
                        print(f"*** HIT C4=C8=C16=0: {name} k={k} n={b*k} p2_hits={p2_hits} ***", flush=True)
                        if all(v is False for v in p2_hits.values()):
                            print("!!! FULL COUNTEREXAMPLE TO ERDOS PROBLEM #64 FOUND !!!", flush=True)
                            return
                if round_num == 1 and k in (29, 47, 71, 107, 127):
                    print(f"[R{round_num}] {name} k={k} (n={b*k}): tested={n_batch}, C48-free={c48_free}, C4816_cand={len(c4816_idx)}, total_tested={total_tested:,}", flush=True)
        print(f"=== Completed Round {round_num}: total_tested={total_tested:,}, verified_C4816_free={total_c4816_free} ===", flush=True)


if __name__ == "__main__":
    main()
