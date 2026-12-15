#!/usr/bin/env python3
"""
RTX 3060 CUDA Parallel Simulated Annealing Hunter v3 (Uncapped C16 Gradient).
Uses a two-stage smooth C16 energy:
  - When C4 == 0 and C8 == 0:
    1. Count uncapped C16s through the first 6 vertices (smooth gradient from 1000s -> 0).
    2. Once those 6 vertices have 0 C16s, count uncapped C16s across ALL n vertices.
Any graph reaching global C4 == C8 == C16 == 0 is verified on CPU for C32 and C64.
"""

import time
import numpy as np
import cupy as cp

CUDA_SRC = r"""
extern "C" __global__
void sa_mixed_degree_v3(
    unsigned long long* __restrict__ adj_all,   // [N_CHAINS * 64]
    int* __restrict__ best_c4,                  // [N_CHAINS]
    int* __restrict__ best_c8,                  // [N_CHAINS]
    int* __restrict__ best_c16,                 // [N_CHAINS]
    unsigned long long* __restrict__ best_adj,  // [N_CHAINS * 64]
    int n, int nL, int nH, int steps, unsigned long long seed_base
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned long long rng = seed_base ^ ((unsigned long long)(tid + 1) * 0x9E3779B97F4A7C15ULL);
    auto next_u32 = [&]() -> unsigned int {
        rng ^= rng >> 12;
        rng ^= rng << 25;
        rng ^= rng >> 27;
        return (unsigned int)((rng * 0x2545F4914F6CDD1DULL) >> 32);
    };

    unsigned long long adj[64];
    for (int i = 0; i < n; ++i) adj[i] = adj_all[tid * 64 + i];

    auto count_c4 = [&]() -> int {
        int tot = 0;
        for (int u = 0; u < n; ++u) {
            unsigned long long au = adj[u];
            for (int v = u + 1; v < n; ++v) {
                int c = __popcll(au & adj[v]);
                if (c >= 2) tot += (c * (c - 1)) >> 1;
            }
        }
        return tot >> 1;
    };

    auto count_c8_capped = [&](int cap) -> int {
        int tot = 0;
        for (int s = 0; s < n && tot < cap; ++s) {
            unsigned long long allowed = ~((1ULL << (s + 1)) - 1ULL);
            unsigned long long ns = adj[s] & allowed;
            while (ns && tot < cap) {
                int v1 = __ffsll(ns) - 1; ns &= ns - 1;
                unsigned long long m1 = (1ULL << s) | (1ULL << v1);
                unsigned long long n1 = adj[v1] & allowed & ~m1;
                while (n1 && tot < cap) {
                    int v2 = __ffsll(n1) - 1; n1 &= n1 - 1;
                    unsigned long long m2 = m1 | (1ULL << v2);
                    unsigned long long n2 = adj[v2] & allowed & ~m2;
                    while (n2 && tot < cap) {
                        int v3 = __ffsll(n2) - 1; n2 &= n2 - 1;
                        unsigned long long m3 = m2 | (1ULL << v3);
                        unsigned long long n3 = adj[v3] & allowed & ~m3;
                        while (n3 && tot < cap) {
                            int v4 = __ffsll(n3) - 1; n3 &= n3 - 1;
                            unsigned long long m4 = m3 | (1ULL << v4);
                            unsigned long long n4 = adj[v4] & allowed & ~m4;
                            while (n4 && tot < cap) {
                                int v5 = __ffsll(n4) - 1; n4 &= n4 - 1;
                                unsigned long long m5 = m4 | (1ULL << v5);
                                unsigned long long n5 = adj[v5] & allowed & ~m5;
                                while (n5 && tot < cap) {
                                    int v6 = __ffsll(n5) - 1; n5 &= n5 - 1;
                                    unsigned long long m6 = m5 | (1ULL << v6);
                                    unsigned long long cand7 = adj[v6] & adj[s] & allowed & ~m6;
                                    if (cand7) {
                                        cand7 &= ~((1ULL << (v1 + 1)) - 1ULL);
                                        tot += __popcll(cand7);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return tot;
    };

    // Uncapped smooth C16 counter on roots [s_start, s_end) with per-root visit budget
    auto count_c16_range = [&](int s_start, int s_end, int visit_budget, int cap) -> int {
        int tot = 0;
        unsigned long long rem_nb[16];
        unsigned long long vis_mask[16];
        for (int s = s_start; s < s_end && tot < cap; ++s) {
            unsigned long long allowed = ~((1ULL << (s + 1)) - 1ULL);
            unsigned long long as_all = adj[s] & allowed;
            if (__popcll(as_all) < 2) continue;
            rem_nb[0] = as_all;
            vis_mask[0] = (1ULL << s);
            int depth = 0;
            int visits = 0;
            int v1_cur = -1;
            while (depth >= 0 && tot < cap && visits < visit_budget) {
                unsigned long long r = rem_nb[depth];
                if (!r) { depth--; continue; }
                int nxt = __ffsll(r) - 1;
                rem_nb[depth] = r & (r - 1);
                if (depth == 0) v1_cur = nxt;
                visits++;
                int nd = depth + 1;
                unsigned long long nvis = vis_mask[depth] | (1ULL << nxt);
                if (nd == 14) {
                    unsigned long long cand = adj[nxt] & as_all & ~nvis;
                    cand &= ~((1ULL << (v1_cur + 1)) - 1ULL);
                    if (cand) tot += __popcll(cand);
                } else {
                    vis_mask[nd] = nvis;
                    rem_nb[nd] = adj[nxt] & allowed & ~nvis;
                    depth = nd;
                }
            }
        }
        return tot;
    };

    auto eval_c16 = [&]() -> int {
        // First 4 roots uncapped (up to 4000 hits, 25000 visits each) for smooth gradient
        int c_first = count_c16_range(0, 4, 25000, 4000);
        if (c_first > 0) return 500 + c_first;
        // Once first 4 roots have 0 C16s, check ALL remaining roots!
        return count_c16_range(4, n, 15000, 500);
    };

    int cur_c4 = count_c4();
    int cur_c8 = (cur_c4 <= 2) ? count_c8_capped(64) : 64;
    int cur_c16 = (cur_c4 == 0 && cur_c8 == 0) ? eval_c16() : 5000;
    int cur_E = cur_c4 * 100000 + cur_c8 * 1000 + cur_c16;

    int b_c4 = cur_c4, b_c8 = cur_c8, b_c16 = cur_c16, b_E = cur_E;
    for (int i = 0; i < n; ++i) best_adj[tid * 64 + i] = adj[i];

    for (int step = 0; step < steps; ++step) {
        if (b_c4 == 0 && b_c8 == 0 && b_c16 == 0) break;

        bool swap_HL = (next_u32() & 1) == 0;
        int u1, v1, u2, v2;
        bool ok = false;
        if (swap_HL) {
            u1 = nL + (int)(next_u32() % nH);
            u2 = nL + (int)(next_u32() % nH);
            if (u1 != u2 && adj[u1] && adj[u2]) {
                int d1 = __popcll(adj[u1]), d2 = __popcll(adj[u2]);
                int k1 = (int)(next_u32() % d1), k2 = (int)(next_u32() % d2);
                unsigned long long m = adj[u1];
                for (int r = 0; r < k1; ++r) m &= m - 1;
                v1 = __ffsll(m) - 1;
                m = adj[u2];
                for (int r = 0; r < k2; ++r) m &= m - 1;
                v2 = __ffsll(m) - 1;
                if (v1 != v2 && !(adj[u1] & (1ULL << v2)) && !(adj[u2] & (1ULL << v1))) ok = true;
            }
        } else {
            unsigned long long maskL = (nL == 64) ? ~0ULL : ((1ULL << nL) - 1ULL);
            u1 = (int)(next_u32() % nL);
            u2 = (int)(next_u32() % nL);
            unsigned long long a1 = adj[u1] & maskL, a2 = adj[u2] & maskL;
            if (u1 != u2 && a1 && a2) {
                int d1 = __popcll(a1), d2 = __popcll(a2);
                int k1 = (int)(next_u32() % d1), k2 = (int)(next_u32() % d2);
                unsigned long long m = a1;
                for (int r = 0; r < k1; ++r) m &= m - 1;
                v1 = __ffsll(m) - 1;
                m = a2;
                for (int r = 0; r < k2; ++r) m &= m - 1;
                v2 = __ffsll(m) - 1;
                if (v1 != v2 && u1 != v2 && u2 != v1 &&
                    !(adj[u1] & (1ULL << v2)) && !(adj[u2] & (1ULL << v1))) ok = true;
            }
        }
        if (!ok) continue;

        adj[u1] ^= (1ULL << v1) | (1ULL << v2);
        adj[v1] ^= (1ULL << u1) | (1ULL << u2);
        adj[u2] ^= (1ULL << v2) | (1ULL << v1);
        adj[v2] ^= (1ULL << u2) | (1ULL << u1);

        int nc4 = count_c4();
        int nc8 = (nc4 <= 2) ? count_c8_capped(64) : 64;
        int nc16 = (nc4 == 0 && nc8 == 0) ? eval_c16() : 5000;
        int nE = nc4 * 100000 + nc8 * 1000 + nc16;

        int dE = nE - cur_E;
        bool accept = (dE <= 0);
        if (!accept) {
            float T = (cur_c4 == 0 && cur_c8 == 0) ? 25.0f : 300.0f;
            T = T * (1.0f - (float)step / (float)steps) + 0.5f;
            float prob = __expf(-(float)dE / T);
            float r = (float)(next_u32() & 0xFFFFFF) / 16777216.0f;
            accept = (r < prob);
        }

        if (accept) {
            cur_c4 = nc4; cur_c8 = nc8; cur_c16 = nc16; cur_E = nE;
            if (cur_E < b_E) {
                b_E = cur_E; b_c4 = cur_c4; b_c8 = cur_c8; b_c16 = cur_c16;
                for (int i = 0; i < n; ++i) best_adj[tid * 64 + i] = adj[i];
            }
        } else {
            adj[u1] ^= (1ULL << v1) | (1ULL << v2);
            adj[v1] ^= (1ULL << u1) | (1ULL << u2);
            adj[u2] ^= (1ULL << v2) | (1ULL << v1);
            adj[v2] ^= (1ULL << u2) | (1ULL << u1);
        }
    }

    best_c4[tid] = b_c4;
    best_c8[tid] = b_c8;
    best_c16[tid] = b_c16;
    for (int i = 0; i < n; ++i) adj_all[tid * 64 + i] = adj[i];
}
"""

kernel = cp.RawKernel(CUDA_SRC, "sa_mixed_degree_v3")


def build_initial_graph(n, nL, nH, dH, rng):
    nL1 = dH * nH
    nL0 = nL - nL1
    assert nL0 >= 0 and (3 * nL0 + 2 * nL1) % 2 == 0
    for _ in range(500):
        adj = np.zeros(64, dtype=np.uint64)
        hubs = np.repeat(np.arange(nL, nL + nH), dH)
        rng.shuffle(hubs)
        for u in range(nL1):
            h = int(hubs[u])
            adj[u] |= np.uint64(1) << np.uint64(h)
            adj[h] |= np.uint64(1) << np.uint64(u)
        stubs = []
        for u in range(nL1):
            stubs.extend([u, u])
        for u in range(nL1, nL):
            stubs.extend([u, u, u])
        stubs = np.array(stubs, dtype=np.int32)
        rng.shuffle(stubs)
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = int(stubs[i]), int(stubs[i + 1])
            if u == v or (adj[u] & (np.uint64(1) << np.uint64(v))):
                ok = False
                break
            adj[u] |= np.uint64(1) << np.uint64(v)
            adj[v] |= np.uint64(1) << np.uint64(u)
        if ok:
            return adj
    raise RuntimeError("Failed to sample initial graph")


def has_cycle_cpu(adj_masks, n, target):
    if target > n:
        return False
    adj = [[v for v in range(n) if (int(adj_masks[u]) >> v) & 1] for u in range(n)]
    for s in range(n):
        for v1 in adj[s]:
            if v1 <= s:
                continue
            stack = [(v1, (1 << s) | (1 << v1), 1)]
            while stack:
                x, mask, d = stack.pop()
                if d == target - 1:
                    if s in adj[x]:
                        return True
                    continue
                for y in adj[x]:
                    if y > s and not (mask & (1 << y)):
                        stack.append((y, mask | (1 << y), d + 1))
    return False


def run_config(n, nH, dH, n_chains=256, steps=6000):
    nL = n - nH
    t0 = time.time()
    rng = np.random.default_rng(3000 * n + 10 * nH + dH)
    init = np.zeros((n_chains, 64), dtype=np.uint64)
    for i in range(n_chains):
        init[i] = build_initial_graph(n, nL, nH, dH, rng)

    d_adj = cp.asarray(init.ravel())
    d_best_adj = cp.zeros_like(d_adj)
    d_c4 = cp.zeros(n_chains, dtype=cp.int32)
    d_c8 = cp.zeros(n_chains, dtype=cp.int32)
    d_c16 = cp.zeros(n_chains, dtype=cp.int32)

    threads = 64
    blocks = (n_chains + threads - 1) // threads
    kernel(
        (blocks,), (threads,),
        (d_adj, d_c4, d_c8, d_c16, d_best_adj, np.int32(n), np.int32(nL), np.int32(nH), np.int32(steps), np.uint64(int(time.time()))),
    )
    cp.cuda.Stream.null.synchronize()

    c4s = cp.asnumpy(d_c4)
    c8s = cp.asnumpy(d_c8)
    c16s = cp.asnumpy(d_c16)
    best_adjs = cp.asnumpy(d_best_adj).reshape(n_chains, 64)

    c48_mask = (c4s == 0) & (c8s == 0)
    c48_cnt = int(np.sum(c48_mask))
    min_c16 = int(np.min(c16s[c48_mask])) if c48_cnt > 0 else -1
    med_c16 = int(np.median(c16s[c48_mask])) if c48_cnt > 0 else -1
    c4816_idx = np.where(c48_mask & (c16s == 0))[0]
    dt = time.time() - t0
    print(f"V3 n={n} nH={nH} dH={dH}: time={dt:.1f}s | C48=0: {c48_cnt}, min_c16_score={min_c16}, med_c16_score={med_c16}, C4816_cand={len(c4816_idx)}", flush=True)

    for idx in c4816_idx[:10]:
        am = best_adjs[idx]
        if not has_cycle_cpu(am, n, 4) and not has_cycle_cpu(am, n, 8) and not has_cycle_cpu(am, n, 16):
            c32 = has_cycle_cpu(am, n, 32)
            c64 = has_cycle_cpu(am, n, 64)
            print(f"  *** EXACT VERIFIED C4=C8=C16=0 at n={n}, nH={nH}, dH={dH}! C32={c32}, C64={c64} ***", flush=True)
            print("  adj_masks:", [int(x) for x in am[:n]], flush=True)


if __name__ == "__main__":
    print("GPU:", cp.cuda.runtime.getDeviceProperties(0)["name"].decode(), flush=True)
    for n, nH, dH in [
        (48, 8, 4),
        (54, 10, 4),
        (60, 12, 4),
        (64, 12, 4),
    ]:
        run_config(n, nH, dH, n_chains=256, steps=6000)
    print("GPU_HUNT_V3_DONE", flush=True)
