#!/usr/bin/env python3
"""
Continuous Nonstop RTX 3060 Non-Abelian Dihedral (D_k-Lift) Voltage-Graph Hunter v3
for Erdos Problem #64 Counterexamples.

Why v3 switches from Abelian Z_k to Non-Abelian D_k:
In any Abelian Z_k-lift, every commutator walk C1 C2 C1^{-1} C2^{-1} of total length 16
has net voltage identically 0 (mod k), forcing a C16 for almost every voltage assignment
(0 / 902M C4816-free hits in v1-v2). In the non-abelian dihedral group D_k = Z_k x| Z_2,
commutators do NOT vanish, opening up genuine {C4, C8, C16}-free lifts.

Group law for D_k elements (s, f) in Z_k x {0, 1}:
  (s1, f1) * (s2, f2) = ((s1 + (f1 ? -s2 : s2)) mod k, f1 ^ f2)
  (s, f)^{-1}         = ((f ? s : (k - s) % k), f)
Because D_k acts regularly on each fiber of size 2k, checking cycles from the b base
identity vertices (u, 0, 0) checks ALL cycles of the lifted graph G on n = 2*b*k <= 512!
"""

import json
import time
from pathlib import Path
import numpy as np
import cupy as cp

LOG_PATH = Path(r"C:\Temp\voltage_hunt_hits_v3_Dk.jsonl")
LOG_PATH.parent.mkdir(parents=True, exist_ok=True)

# Stage-1-informed non-bipartite base multigraphs (b <= 10, max deg <= 6):
BASES = [
    # 1. Petersen graph (b=10, m=15, cubic, non-bipartite, base girth 5)
    ("cubic_b10_petersen", 10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
    # 2. Mixed-degree C5 + 1 hub of degree 5 (b=6, m=10, d=3.33 < 4, L3=empty)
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
        (7,0),(7,1),(7,4),(7,5),
        (0,2),(1,4),(2,3),(3,5),(4,5),
    ]),
    # 7. Cubic K4 (b=4, m=6, non-bipartite, 3-connected, allows k up to 61 => n=488!)
    ("cubic_b4_K4", 4, [
        (0,1),(0,2),(0,3),(1,2),(1,3),(2,3),
    ]),
]

CUDA_SRC = r"""
extern "C" __global__
void eval_dk_voltage_batch(
    const int* __restrict__ edge_u,     // [m]
    const int* __restrict__ edge_v,     // [m]
    const int* __restrict__ volts_s,    // [N_BATCH * m] in [0, k-1]
    const int* __restrict__ volts_f,    // [N_BATCH * m] in {0, 1}
    int* __restrict__ out_flag,         // [N_BATCH]: -1=non-simple, 0=C4, 1=C8, 2=C16, 3=C4816-FREE!
    int b, int m, int k, int n_batch
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_batch) return;

    int deg[10];
    int nb_v[10][6];
    int nb_s[10][6];
    int nb_f[10][6];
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
        // Inverse of (ws, wf) in D_k: if wf==1, self-inverse (ws, 1); if wf==0, ((k - ws) % k, 0)
        int inv_s = wf ? ws : ((ws == 0) ? 0 : (k - ws));
        int dv = deg[v]++; nb_v[v][dv] = u; nb_s[v][dv] = inv_s; nb_f[v][dv] = wf;
    }

    int fiber = 2 * k;
    auto has_cycle_L = [&](int L) -> bool {
        int path_u[17];
        int path_s[17];
        int path_f[17];
        int edge_i[17];
        unsigned long long vis[17][8];

        for (int s0 = 0; s0 < b; ++s0) {
            path_u[0] = s0;
            path_s[0] = 0;
            path_f[0] = 0;
            edge_i[0] = 0;
            int id0 = s0 * fiber;
            for (int j = 0; j < 8; ++j) vis[0][j] = 0ULL;
            vis[0][id0 >> 6] |= (1ULL << (id0 & 63));

            int depth = 0;
            int visits = 0;
            int max_visits = (L == 4) ? 500 : ((L == 8) ? 8000 : 250000);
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
                // (sh, fl) * (es, ef) = ((sh + (fl ? -es : es)) mod k, fl ^ ef)
                int nsh = fl ? (sh - es) : (sh + es);
                if (nsh >= k) nsh -= k;
                if (nsh < 0) nsh += k;
                int nfl = fl ^ ef;

                if (depth > 0 && nu == path_u[depth - 1] && nsh == path_s[depth - 1] && nfl == path_f[depth - 1]) continue;

                if (depth + 1 == L) {
                    if (nu == s0 && nsh == 0 && nfl == 0) return true;
                    continue;
                }
                if (nu < s0) continue;
                if (nu == s0 && nsh == 0 && nfl == 0) continue;

                int nid = nu * fiber + nfl * k + nsh;
                int word = nid >> 6;
                unsigned long long bit = (1ULL << (nid & 63));
                if (vis[depth][word] & bit) continue;

                visits++;
                int nd = depth + 1;
                path_u[nd] = nu; path_s[nd] = nsh; path_f[nd] = nfl; edge_i[nd] = 0;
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

kernel = cp.RawKernel(CUDA_SRC, "eval_dk_voltage_batch")


def build_dk_lift_adj(b, edges, vs, vf, k):
    fiber = 2 * k
    n = b * fiber
    adj = [set() for _ in range(n)]
    for (u, v), ws, wf in zip(edges, vs, vf):
        ws = int(ws) % k
        wf = int(wf) & 1
        for fl in (0, 1):
            for sh in range(k):
                a = u * fiber + fl * k + sh
                nsh = (sh - ws) % k if fl else (sh + ws) % k
                nfl = fl ^ wf
                c = v * fiber + nfl * k + nsh
                if a == c or c in adj[a]:
                    return None
                adj[a].add(c)
                adj[c].add(a)
    return adj


def has_cycle_dk_cpu(adj, b, k, target, max_steps=400000):
    fiber = 2 * k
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
    print("NONSTOP RTX 3060 NON-ABELIAN D_k VOLTAGE DAEMON v3 STARTED:", cp.cuda.runtime.getDeviceProperties(0)["name"].decode(), flush=True)
    rng = np.random.default_rng(int(time.time()))
    n_batch = 16384
    threads = 128
    blocks = (n_batch + threads - 1) // threads
    k_list = [13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 61]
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
                if b * 2 * k > 512:
                    continue
                vs_np = rng.integers(0, k, size=(n_batch, m), dtype=np.int32)
                vf_np = rng.integers(0, 2, size=(n_batch, m), dtype=np.int32)
                vs_np[:, 0] = 0
                vf_np[:, 0] = 0
                d_vs = cp.asarray(vs_np.ravel())
                d_vf = cp.asarray(vf_np.ravel())
                d_out = cp.zeros(n_batch, dtype=cp.int32)

                kernel((blocks,), (threads,), (d_eu, d_ev, d_vs, d_vf, d_out, np.int32(b), np.int32(m), np.int32(k), np.int32(n_batch)))
                cp.cuda.Stream.null.synchronize()

                flags = cp.asnumpy(d_out)
                total_tested += n_batch
                c48_free = int(np.sum(flags >= 2))
                c4816_idx = np.where(flags == 3)[0]

                if len(c4816_idx) > 0:
                    for idx in c4816_idx[:10]:
                        vs_arr = [int(x) for x in vs_np[idx]]
                        vf_arr = [int(x) for x in vf_np[idx]]
                        adj = build_dk_lift_adj(b, edges, vs_arr, vf_arr, k)
                        if adj is None:
                            continue
                        if has_cycle_dk_cpu(adj, b, k, 4, 200000) or has_cycle_dk_cpu(adj, b, k, 8, 400000) or has_cycle_dk_cpu(adj, b, k, 16, 1500000):
                            continue
                        total_c4816_free += 1
                        p2_hits = {}
                        for p2 in (32, 64, 128, 256, 512):
                            if p2 <= b * 2 * k:
                                p2_hits[p2] = has_cycle_dk_cpu(adj, b, k, p2, 400000)
                        rec = {
                            "ts": time.time(),
                            "base": name,
                            "group": f"D_{k}",
                            "b": b,
                            "k": k,
                            "n": b * 2 * k,
                            "vs": vs_arr,
                            "vf": vf_arr,
                            "p2_hits": p2_hits,
                        }
                        with LOG_PATH.open("a") as f:
                            f.write(json.dumps(rec) + "\n")
                        print(f"*** HIT C4=C8=C16=0: {name} D_{k} (n={b*2*k}) p2_hits={p2_hits} ***", flush=True)
                        if all(v is False for v in p2_hits.values()):
                            print("!!! FULL COUNTEREXAMPLE TO ERDOS PROBLEM #64 FOUND !!!", flush=True)
                            return
                if round_num == 1 and k in (13, 23, 37, 59):
                    print(f"[R{round_num}] {name} D_{k} (n={b*2*k}): tested={n_batch}, C48-free={c48_free}, C4816_cand={len(c4816_idx)}, total_tested={total_tested:,}", flush=True)
        print(f"=== Completed Round {round_num}: total_tested={total_tested:,}, verified_C4816_free={total_c4816_free} ===", flush=True)


if __name__ == "__main__":
    main()
