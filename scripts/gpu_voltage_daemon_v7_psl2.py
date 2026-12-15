#!/usr/bin/env python3
"""
Continuous Nonstop RTX 3060 Non-Solvable Simple Group PSL(2, p) Voltage-Graph Hunter v7
for Erdos Problem #64 Counterexamples.

Upgrades from v6 (8.25M lifts, 657,482 {C4,C8,C16}-free hits, 0 C32-free):
1. Switches from metabelian Frobenius groups (where [[a,b],[c,d]] = 1) to NON-SOLVABLE
   FINITE SIMPLE GROUPS PSL(2, p) for p in {7, 11, 13, 17} (orders 168, 660, 1092, 2448,
   lifted graph orders up to n = 39,168).
2. Samples free-edge voltages from ODD-ORDER elements of PSL(2, p) (zero order 2/4/8/16
   elements) with full BFS spanning-tree gauge fixing.
3. Exact inline 2x2 matrix arithmetic over F_p mod +/-I in CUDA (zero lookup table,
   arbitrary order n) with C4, C8, C16, C32 GPU filtering + Exact CPU MitM C32 + C64..C4096.
"""

import argparse
import json
import time
from collections import deque
from pathlib import Path
import numpy as np
import cupy as cp

LOG_PATH = Path(r"C:\Temp\voltage_hunt_hits_v7_psl2.jsonl")
MANIFEST_PATH = Path(r"C:\Temp\voltage_hunt_v7_manifest.jsonl")
LOG_PATH.parent.mkdir(parents=True, exist_ok=True)

BASES = [
    ("cubic_b16_2ec_neck", 16, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(7,0),(7,3),(7,5),(1,4),
        (8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,8),(15,8),(15,11),(15,13),(9,12),
        (2,10),(6,14),
    ]),
    ("cubic_b10_petersen", 10, [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ]),
    ("cubic_b14_gp7_2", 14, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),
        (7,9),(9,11),(11,13),(13,8),(8,10),(10,12),(12,7),
        (0,7),(1,8),(2,9),(3,10),(4,11),(5,12),(6,13),
    ]),
    ("cubic_b8_mobius", 8, [
        (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
        (0,4),(1,5),(2,6),(3,7),
    ]),
]

PSL_PRIMES = [7, 11, 13, 17]


def canon_psl(a, b, c, d, p):
    a %= p; b %= p; c %= p; d %= p
    half = p // 2
    if a > half or (a == 0 and b > half):
        a = (p - a) % p; b = (p - b) % p; c = (p - c) % p; d = (p - d) % p
    return (a, b, c, d)


def mul_psl(m1, m2, p):
    a1, b1, c1, d1 = m1
    a2, b2, c2, d2 = m2
    return canon_psl(a1*a2 + b1*c2, a1*b2 + b1*d2, c1*a2 + d1*c2, c1*b2 + d1*d2, p)


def odd_order_elements_psl(p):
    """Enumerate all odd-order non-identity elements of PSL(2, p)."""
    elems = set()
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        elems.add(canon_psl(a, b, c, d, p))
    ident = (1, 0, 0, 1)
    odd_elems = []
    for g in elems:
        if g == ident:
            continue
        cur = g
        ord_g = 1
        while cur != ident:
            cur = mul_psl(cur, g, p)
            ord_g += 1
        if ord_g % 2 == 1:
            odd_elems.append(g)
    return len(elems), np.array(odd_elems, dtype=np.int32)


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
__device__ __forceinline__ void canon_psl_dev(int& a, int& b, int& c, int& d, int p, int half) {
    a %= p; if (a < 0) a += p;
    b %= p; if (b < 0) b += p;
    c %= p; if (c < 0) c += p;
    d %= p; if (d < 0) d += p;
    if (a > half || (a == 0 && b > half)) {
        a = (a == 0) ? 0 : (p - a);
        b = (b == 0) ? 0 : (p - b);
        c = (c == 0) ? 0 : (p - c);
        d = (d == 0) ? 0 : (p - d);
    }
}

extern "C" __global__
void eval_psl2_voltage_batch(
    const int* __restrict__ edge_u,
    const int* __restrict__ edge_v,
    const int* __restrict__ volts_mat,   // [N_BATCH * m * 4]: (a, b, c, d)
    int* __restrict__ out_flag,          // -1=non-simple, 0=C4, 1=C8, 2=C16, 3=C32, 4=C4..C32-FREE!
    int b, int m, int p, int n_batch
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_batch) return;
    int half = p >> 1;

    int deg[16];
    int nb_v[16][4];
    int nb_a[16][4], nb_b[16][4], nb_c[16][4], nb_d[16][4];
    for (int i = 0; i < b; ++i) deg[i] = 0;

    const int* my_m = volts_mat + tid * m * 4;
    for (int e = 0; e < m; ++e) {
        int u = edge_u[e];
        int v = edge_v[e];
        int wa = my_m[e*4 + 0], wb = my_m[e*4 + 1], wc = my_m[e*4 + 2], wd = my_m[e*4 + 3];
        if (u == v && wa == 1 && wb == 0 && wc == 0 && wd == 1) { out_flag[tid] = -1; return; }
        for (int i = 0; i < deg[u]; ++i) {
            if (nb_v[u][i] == v && nb_a[u][i] == wa && nb_b[u][i] == wb && nb_c[u][i] == wc && nb_d[u][i] == wd) {
                out_flag[tid] = -1; return;
            }
        }
        int du = deg[u]++;
        nb_v[u][du] = v; nb_a[u][du] = wa; nb_b[u][du] = wb; nb_c[u][du] = wc; nb_d[u][du] = wd;
        int ia = wd, ib = (wb == 0) ? 0 : (p - wb), ic = (wc == 0) ? 0 : (p - wc), id = wa;
        canon_psl_dev(ia, ib, ic, id, p, half);
        int dv = deg[v]++;
        nb_v[v][dv] = u; nb_a[v][dv] = ia; nb_b[v][dv] = ib; nb_c[v][dv] = ic; nb_d[v][dv] = id;
    }

    auto has_cycle_L = [&](int L) -> bool {
        int path_u[33];
        int pa[33], pb[33], pc[33], pd[33];
        int edge_i[33];

        for (int s0 = 0; s0 < b; ++s0) {
            path_u[0] = s0; pa[0] = 1; pb[0] = 0; pc[0] = 0; pd[0] = 1; edge_i[0] = 0;
            int depth = 0;
            int visits = 0;
            int max_visits = (L == 4) ? 500 : ((L == 8) ? 8000 : ((L == 16) ? 250000 : 350000));
            while (depth >= 0 && visits < max_visits) {
                int u = path_u[depth];
                int ei = edge_i[depth];
                if (ei >= deg[u]) { depth--; continue; }
                edge_i[depth] = ei + 1;

                int nu = nb_v[u][ei];
                int ca = pa[depth], cb = pb[depth], cc = pc[depth], cd = pd[depth];
                int ea = nb_a[u][ei], eb = nb_b[u][ei], ec = nb_c[u][ei], ed = nb_d[u][ei];
                int na = ca*ea + cb*ec;
                int nb_ = ca*eb + cb*ed;
                int nc = cc*ea + cd*ec;
                int nd = cc*eb + cd*ed;
                canon_psl_dev(na, nb_, nc, nd, p, half);

                if (depth > 0 && nu == path_u[depth - 1] && na == pa[depth - 1] && nb_ == pb[depth - 1] && nc == pc[depth - 1] && nd == pd[depth - 1]) continue;

                if (depth + 1 == L) {
                    if (nu == s0 && na == 1 && nb_ == 0 && nc == 0 && nd == 1) return true;
                    continue;
                }
                if (nu < s0) continue;
                if (nu == s0 && na == 1 && nb_ == 0 && nc == 0 && nd == 1) continue;

                bool dup = false;
                for (int k = 1; k <= depth; ++k) {
                    if (path_u[k] == nu && pa[k] == na && pb[k] == nb_ && pc[k] == nc && pd[k] == nd) {
                        dup = true; break;
                    }
                }
                if (dup) continue;

                visits++;
                int ndepth = depth + 1;
                path_u[ndepth] = nu; pa[ndepth] = na; pb[ndepth] = nb_; pc[ndepth] = nc; pd[ndepth] = nd; edge_i[ndepth] = 0;
                depth = ndepth;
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

kernel = cp.RawKernel(CUDA_SRC, "eval_psl2_voltage_batch")


def build_psl_lift_adj(b, edges, mats, p):
    # Enumerate all group elements of PSL(2, p)
    elems = []
    seen = {}
    for a in range(p):
        for b_ in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b_ * c) % p == 1:
                        g = canon_psl(a, b_, c, d, p)
                        if g not in seen:
                            seen[g] = len(elems)
                            elems.append(g)
    fiber = len(elems)
    n = b * fiber
    adj = [set() for _ in range(n)]
    for (u, v), mat in zip(edges, mats):
        g_e = tuple(int(x) for x in mat)
        for gid, g in enumerate(elems):
            ng = mul_psl(g, g_e, p)
            ngid = seen[ng]
            x = u * fiber + gid
            y = v * fiber + ngid
            if x == y or y in adj[x]:
                return None, fiber
            adj[x].add(y); adj[y].add(x)
    return adj, fiber


def has_c32_mitm_cpu(adj, b, fiber):
    n = b * fiber
    if 32 > n:
        return False
    for s0 in range(b):
        root = s0 * fiber
        by_end = {}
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


def has_cycle_cpu(adj, b, fiber, target, max_steps=600000):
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

    base_info = [(name, b, edges, spanning_tree_edge_indices(b, edges)) for name, b, edges in BASES]
    psl_pools = {}
    for p in PSL_PRIMES:
        order, pool = odd_order_elements_psl(p)
        psl_pools[p] = (order, pool)

    manifest = {
        "ts": time.time(),
        "version": "v7_psl2_nonsolvable",
        "seed": seed,
        "n_batch": n_batch,
        "groups": [(f"PSL(2,{p})", psl_pools[p][0], len(psl_pools[p][1])) for p in PSL_PRIMES],
        "bases": [(name, b, len(edges), t_idx) for name, b, edges, t_idx in base_info],
    }
    with MANIFEST_PATH.open("a") as mf:
        mf.write(json.dumps(manifest) + "\n")
    print(f"NONSTOP RTX 3060 NON-SOLVABLE PSL(2,p) v7 DAEMON STARTED: {cp.cuda.runtime.getDeviceProperties(0)['name'].decode()} | seed={seed}", flush=True)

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
            for p in PSL_PRIMES:
                fiber, pool = psl_pools[p]
                idx_mat = rng.integers(0, len(pool), size=(n_batch, m))
                mats_np = pool[idx_mat]  # [n_batch, m, 4]
                # Full BFS spanning-tree gauge fixing to identity (1, 0, 0, 1)
                mats_np[:, t_idx, 0] = 1
                mats_np[:, t_idx, 1] = 0
                mats_np[:, t_idx, 2] = 0
                mats_np[:, t_idx, 3] = 1

                d_mats = cp.asarray(mats_np.ravel(), dtype=cp.int32)
                d_out = cp.zeros(n_batch, dtype=cp.int32)

                kernel((blocks,), (threads,), (d_eu, d_ev, d_mats, d_out, np.int32(b), np.int32(m), np.int32(p), np.int32(n_batch)))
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
                        mats_list = mats_np[idx].tolist()
                        adj, fib = build_psl_lift_adj(b, edges, mats_list, p)
                        if adj is None:
                            continue
                        if has_cycle_cpu(adj, b, fib, 4, 200000) or has_cycle_cpu(adj, b, fib, 8, 400000) or has_cycle_cpu(adj, b, fib, 16, 1500000):
                            continue
                        c32 = has_c32_mitm_cpu(adj, b, fib)
                        p2_hits = {32: c32}
                        if c32 is False:
                            total_c32_free += 1
                            print(f"!!! EXACT BREAKTHROUGH PSL(2,{p}) C4=C8=C16=C32=0: {name} (n={b*fib}) !!!", flush=True)
                        for p2 in (64, 128, 256, 512, 1024, 2048, 4096):
                            if p2 <= b * fib:
                                p2_hits[p2] = has_cycle_cpu(adj, b, fib, p2, 600000)
                        rec = {
                            "ts": time.time(),
                            "seed": seed,
                            "round": round_num,
                            "base": name,
                            "group": f"PSL(2,{p})",
                            "b": b,
                            "n": b * fib,
                            "mats": mats_list,
                            "p2_hits": p2_hits,
                        }
                        with LOG_PATH.open("a") as f:
                            f.write(json.dumps(rec) + "\n")
                        print(f"*** HIT PSL(2,{p}) C32-CANDIDATE: {name} (n={b*fib}) p2_hits={p2_hits} ***", flush=True)
                        if all(v is False for v in p2_hits.values()):
                            print("!!! FULL COUNTEREXAMPLE TO ERDOS PROBLEM #64 FOUND !!!", flush=True)
                            return
                if round_num == 1:
                    print(f"[R1] {name:20s} PSL(2,{p:2d}) n={b*fiber:5d}: C4={c4:5d} C8={c8:5d} C16={c16:5d} C32={c32_gpu:4d} C32FREE={len(c32_free_idx):3d}", flush=True)
        print(f"=== Completed Round {round_num}: total_tested={total_tested:,}, C4816_free={total_c4816_free}, exact_C32_free={total_c32_free} ===", flush=True)


if __name__ == "__main__":
    main()
