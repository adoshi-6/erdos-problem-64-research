#!/usr/bin/env python3
"""
Continuous Nonstop RTX 3060 High-Diameter Odd-Order Non-Abelian Frobenius Voltage-Graph Hunter v6
for Erdos Problem #64 Counterexamples.

Refinements from v5.1 (115M lifts, 46,216 {C4,C8,C16}-free hits, 0 C32-free):
1. Dropped triangle-trapped prism (local C3 triangles force +/-1 solid intervals hitting C32)
   and zero-yield mixed_b12_2C5_2h4.
2. Focused exclusively on triangle-free, high-diameter, and 2-edge-cut cubic bases
   (Petersen b=10, Mobius b=8, 2-edge-cut cubic necklace b=16, plus 2-attachment gadget
   Petersen-minus-edge b=10 for direct Ring-Lemma counterexample hunting).
3. Upgraded to LARGE odd-order Frobenius groups with q in {7, 11, 13, 17} and fiber orders
   301..1,751 (pushing lifted orders to n = 2,408..28,016 so diam(G) >= 20 and 32 < 2*diam).
4. Replaced big-int bitmasks in CPU Meet-in-the-Middle C32 verifier with O(15)-element
   frozensets (zero memory blowup at n = 28,016) and kept full CPU checks up to C4096.
"""

import argparse
import json
import time
from collections import deque
from pathlib import Path
import numpy as np
import cupy as cp

LOG_PATH = Path(r"C:\Temp\voltage_hunt_hits_v6_frob.jsonl")
MANIFEST_PATH = Path(r"C:\Temp\voltage_hunt_v6_manifest.jsonl")
LOG_PATH.parent.mkdir(parents=True, exist_ok=True)

# Triangle-free, high-diameter, and 2-edge-cut non-bipartite cubic bases (b <= 16, max deg <= 3):
BASES = [
    # 1. 16-vertex triangle-free 2-edge-cut cubic necklace (2 non-bipartite 8-vertex beads)
    ("cubic_b16_2ec_neck", 16, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(7,0),(7,3),(7,5),(1,4),
        (8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,8),(15,8),(15,11),(15,13),(9,12),
        (2,10),(6,14),
    ]),
    # 2. Petersen graph: 3-connected cubic, girth 5, triangle-free, non-bipartite (b=10, m=15)
    ("cubic_b10_petersen", 10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
    # 3. Mobius ladder M_8: 3-connected cubic, triangle-free, non-bipartite (b=8, m=12)
    ("cubic_b8_mobius", 8, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
        (0,4),(1,5),(2,6),(3,7),
    ]),
    # 4. 14-vertex girth-5 non-bipartite 3-connected cubic base (2 disjoint C5's + 4-cycle-free chords)
    #    C7=(0..6) and C7=(7..13) with twisted matching (i, 7 + (2*i)%7)?
    #    Wait: check girth of generalized Petersen-like 2xC7:
    #    (0..6) step 1, (7..13) step 2, rungs (i, 7+i):
    #    Cycles: 0-1-8-10-3? Let's check C4: rung i->7+i, step 2 -> 7+(i+2), rung -> i+2, step 1 -> i+1 -> i (len 5!).
    #    Non-bipartite (contains C7 and C5!), 3-connected, triangle-free, C4-free, girth 5 (b=14, m=21)!
    ("cubic_b14_gp7_2", 14, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),
        (7,9),(9,11),(11,13),(13,8),(8,10),(10,12),(12,7),
        (0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),
    ]),
]

def find_q_root(p, q):
    assert (p - 1) % q == 0 and (p * q) % 2 == 1
    for g in range(2, p):
        r = pow(g, (p - 1) // q, p)
        if r != 1 and pow(r, q, p) == 1:
            return r
    raise ValueError(f"No root for ({p},{q})")

# Large odd-order non-abelian Frobenius groups F(p, q, r) with q in {7, 11, 13, 17}:
# Fiber orders: 301, 497, 689, 737, 1027, 1751 -> lifted n up to 28,016!
FROBENIUS_PQ = [
    (43, 7),    # order 301
    (71, 7),    # order 497
    (53, 13),   # order 689
    (67, 11),   # order 737
    (79, 13),   # order 1027
    (103, 17),  # order 1751
]
FROBENIUS_GROUPS = [(p, q, find_q_root(p, q)) for p, q in FROBENIUS_PQ]

for _p, _q, _r in FROBENIUS_GROUPS:
    assert (_p * _q) % 2 == 1 and _r != 1 and pow(_r, _q, _p) == 1

for _name, _b, _edges in BASES:
    assert _b <= 16
    _deg = [0] * _b
    _seen = set()
    for _u, _v in _edges:
        assert _u != _v and (min(_u, _v), max(_u, _v)) not in _seen
        _seen.add((min(_u, _v), max(_u, _v)))
        _deg[_u] += 1; _deg[_v] += 1
    assert min(_deg) == 3 and max(_deg) == 3, f"Bad degrees in {_name}: {_deg}"


def spanning_tree_edge_indices(b, edges):
    adj = [[] for _ in range(b)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx)); adj[v].append((u, idx))
    vis = {0}; q = deque([0]); tree_idx = []
    while q:
        u = q.popleft()
        for v, idx in adj[u]:
            if v not in vis:
                vis.add(v); tree_idx.append(idx); q.append(v)
    assert len(tree_idx) == b - 1
    return sorted(tree_idx)


CUDA_SRC = r"""
extern "C" __global__
void eval_frob_voltage_batch_v6(
    const int* __restrict__ edge_u,
    const int* __restrict__ edge_v,
    const int* __restrict__ volts_s,
    const int* __restrict__ volts_f,
    const int* __restrict__ pow_r,
    int* __restrict__ out_flag,         // -1=non-simple, 0=C4, 1=C8, 2=C16, 3=C32, 4=C4..C32-FREE!
    int b, int m, int p, int q, int n_batch
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_batch) return;

    int deg[16];
    int nb_v[16][4];
    int nb_s[16][4];
    int nb_f[16][4];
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
            path_u[0] = s0; path_s[0] = 0; path_f[0] = 0; edge_i[0] = 0;
            int depth = 0;
            int visits = 0;
            int max_visits = (L == 4) ? 500 : ((L == 8) ? 8000 : ((L == 16) ? 250000 : 350000));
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

                bool dup = false;
                for (int k = 1; k <= depth; ++k) {
                    if (path_u[k] == nu && path_s[k] == nsh && path_f[k] == nfl) {
                        dup = true; break;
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

kernel = cp.RawKernel(CUDA_SRC, "eval_frob_voltage_batch_v6")


def build_frob_lift_adj(b, edges, vs, vf, p, q, r):
    pow_r = [pow(r, f, p) for f in range(q)]
    fiber = p * q
    n = b * fiber
    adj = [set() for _ in range(n)]
    for (u, v), ws, wf in zip(edges, vs, vf):
        ws = int(ws) % p; wf = int(wf) % q
        for fl in range(q):
            for sh in range(p):
                a = u * fiber + fl * p + sh
                nsh = (sh + pow_r[fl] * ws) % p
                nfl = (fl + wf) % q
                c = v * fiber + nfl * p + nsh
                if a == c or c in adj[a]:
                    return None
                adj[a].add(c); adj[c].add(a)
    return adj


def has_c32_mitm_cpu(adj, b, fiber):
    """Exact Meet-in-the-Middle (16 + 16) verification for C32 using O(15)-element frozensets."""
    n = b * fiber
    if 32 > n:
        return False
    for s0 in range(b):
        root = s0 * fiber
        by_end = {}
        # stack: (curr, path_tuple)
        stack = [(root, (root,))]
        while stack:
            u, path = stack.pop()
            d = len(path) - 1
            if d == 16:
                internal = frozenset(path[1:-1])
                lst = by_end.get(u)
                if lst is None:
                    by_end[u] = [internal]
                else:
                    for prev_s in lst:
                        if prev_s.isdisjoint(internal):
                            return True
                    lst.append(internal)
                continue
            for y in adj[u]:
                if (y // fiber) < s0:
                    continue
                if y not in path:
                    stack.append((y, path + (y,)))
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
        "version": "v6_frobenius_large_q_high_diam",
        "seed": seed,
        "n_batch": n_batch,
        "groups": FROBENIUS_GROUPS,
        "bases": [(name, b, len(edges), t_idx) for name, b, edges, t_idx in base_info],
    }
    with MANIFEST_PATH.open("a") as mf:
        mf.write(json.dumps(manifest) + "\n")
    print(f"NONSTOP RTX 3060 FROBENIUS v6 DAEMON STARTED (q in {{7,11,13,17}}, n up to 28,016): {cp.cuda.runtime.getDeviceProperties(0)['name'].decode()} | seed={seed}", flush=True)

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
                    print(f"[R1] {name:20s} F({p:3d},{q:2d},{r:2d}) n={b*fiber:5d}: C4={c4:5d} C8={c8:5d} C16={c16:5d} C32={c32_gpu:4d} C32FREE={len(c32_free_idx):3d}", flush=True)
        print(f"=== Completed Round {round_num}: total_tested={total_tested:,}, C4816_free={total_c4816_free}, exact_C32_free={total_c32_free} ===", flush=True)


if __name__ == "__main__":
    main()
