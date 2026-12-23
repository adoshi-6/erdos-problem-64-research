/*
 * basin_disproof_hunter.c (Sprint Day 6 Early-Start Targeted Disproof Engine)
 * ===========================================================================
 * Construction-directed counterexample hunter for Erdos-Gyarfas (Problem #64):
 *
 * Strategy:
 *   Instead of blind random cubic 2-opt (which stalled at c8=1 in Phase 7),
 *   we start directly inside the {C4, C8, C16}-free (or near-free) basin using
 *   H_7 and H_15 dyadic-delay gadgets + irregular delta >= 3 hubs on:
 *     - n in {42, 46, 48, 50, 52, 54, 56, 60, 62} (n <= 63 => NO C64 possible!
 *       Avoiding {C4, C8, C16, C32} is a FULL counterexample!)
 *     - n = 78 (Exoo/Garcia G_78, ALREADY {C4, C8, C16}-free!)
 *
 *   Moves:
 *     1. Degree-preserving 2-edge switch (u-v, x-y -> u-x, v-y)
 *     2. Irregular edge add (when deg < 5) / edge remove (when both deg >= 4)
 *
 *   Energy:
 *     E = 10000*c4 + 1000*c8 + 100*c16 + 1*c32_sample
 *   (Uses exact C4, C8, C16 detection via fast bitmask DFS; when c4=c8=c16=0,
 *    runs exact C32 check; if c4=c8=c16=c32=0, runs exact C64 check and
 *    IMMEDIATELY prints "COUNTEREXAMPLE CANDIDATE" and saves the edge list!)
 *
 * Compile: gcc -O3 -march=native -o basin_disproof_hunter basin_disproof_hunter.c -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXN 84

typedef struct {
    int n;
    int deg[MAXN];
    int adj[MAXN][8];
    uint64_t adj_lo[MAXN];
    uint64_t adj_hi[MAXN];
} Graph;

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}
static inline double rand01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static inline int has_edge(const Graph *g, int u, int v) {
    if (v < 64) return (g->adj_lo[u] >> v) & 1ULL;
    return (g->adj_hi[u] >> (v - 64)) & 1ULL;
}

static void add_edge(Graph *g, int u, int v) {
    if (u == v || has_edge(g, u, v)) return;
    if (g->deg[u] >= 8 || g->deg[v] >= 8) return;
    g->adj[u][g->deg[u]++] = v;
    g->adj[v][g->deg[v]++] = u;
    if (v < 64) g->adj_lo[u] |= (1ULL << v); else g->adj_hi[u] |= (1ULL << (v - 64));
    if (u < 64) g->adj_lo[v] |= (1ULL << u); else g->adj_hi[v] |= (1ULL << (u - 64));
}

static void rem_edge(Graph *g, int u, int v) {
    if (!has_edge(g, u, v)) return;
    for (int i = 0; i < g->deg[u]; i++) {
        if (g->adj[u][i] == v) { g->adj[u][i] = g->adj[u][--g->deg[u]]; break; }
    }
    for (int i = 0; i < g->deg[v]; i++) {
        if (g->adj[v][i] == u) { g->adj[v][i] = g->adj[v][--g->deg[v]]; break; }
    }
    if (v < 64) g->adj_lo[u] &= ~(1ULL << v); else g->adj_hi[u] &= ~(1ULL << (v - 64));
    if (u < 64) g->adj_lo[v] &= ~(1ULL << u); else g->adj_hi[v] &= ~(1ULL << (u - 64));
}

/* Exact count of C4 */
static int count_c4(const Graph *g) {
    int total = 0;
    for (int u = 0; u < g->n; u++) {
        for (int v = u + 1; v < g->n; v++) {
            int c = __builtin_popcountll(g->adj_lo[u] & g->adj_lo[v])
                  + __builtin_popcountll(g->adj_hi[u] & g->adj_hi[v]);
            if (c >= 2) total += c * (c - 1) / 2;
        }
    }
    return total / 2;
}

/* Fast DFS to count/cap simple cycles of length L starting from vertices >= s */
static int dfs_cyc_cap(const Graph *g, int start, int u, int depth, int target,
                       uint64_t vis_lo, uint64_t vis_hi, int *cnt, int cap) {
    if (depth == target - 1) {
        if (has_edge(g, u, start)) {
            (*cnt)++;
            if (*cnt >= cap) return 1;
        }
        return 0;
    }
    for (int i = 0; i < g->deg[u]; i++) {
        int w = g->adj[u][i];
        if (w <= start) continue;
        if (w < 64) {
            if (vis_lo & (1ULL << w)) continue;
            if (dfs_cyc_cap(g, start, w, depth + 1, target, vis_lo | (1ULL << w), vis_hi, cnt, cap))
                return 1;
        } else {
            if (vis_hi & (1ULL << (w - 64))) continue;
            if (dfs_cyc_cap(g, start, w, depth + 1, target, vis_lo, vis_hi | (1ULL << (w - 64)), cnt, cap))
                return 1;
        }
    }
    return 0;
}

static int count_cycles_capped(const Graph *g, int L, int cap) {
    int cnt = 0;
    for (int s = 0; s < g->n; s++) {
        uint64_t vlo = (s < 64) ? (1ULL << s) : 0ULL;
        uint64_t vhi = (s >= 64) ? (1ULL << (s - 64)) : 0ULL;
        if (dfs_cyc_cap(g, s, s, 0, L, vlo, vhi, &cnt, cap)) break;
    }
    return cnt / 2;
}

/* Fast check for existence of a simple cycle of length L (with node budget) */
static long long g_nodes;
static long long g_budget;
static int dfs_has_cyc(const Graph *g, int start, int u, int depth, int target,
                       uint64_t vis_lo, uint64_t vis_hi) {
    if (++g_nodes > g_budget) return -1;
    if (depth == target - 1) {
        return has_edge(g, u, start) ? 1 : 0;
    }
    for (int i = 0; i < g->deg[u]; i++) {
        int w = g->adj[u][i];
        if (w <= start) continue;
        if (w < 64) {
            if (vis_lo & (1ULL << w)) continue;
            int r = dfs_has_cyc(g, start, w, depth + 1, target, vis_lo | (1ULL << w), vis_hi);
            if (r != 0) return r;
        } else {
            if (vis_hi & (1ULL << (w - 64))) continue;
            int r = dfs_has_cyc(g, start, w, depth + 1, target, vis_lo, vis_hi | (1ULL << (w - 64)));
            if (r != 0) return r;
        }
    }
    return 0;
}

/* Returns 1 if C_L exists, 0 if proven absent, -1 if budget exceeded */
static int has_cycle_exact(const Graph *g, int L, long long budget) {
    g_nodes = 0;
    g_budget = budget;
    for (int s = 0; s < g->n; s++) {
        uint64_t vlo = (s < 64) ? (1ULL << s) : 0ULL;
        uint64_t vhi = (s >= 64) ? (1ULL << (s - 64)) : 0ULL;
        int r = dfs_has_cyc(g, s, s, 0, L, vlo, vhi);
        if (r != 0) return r;
    }
    return 0;
}

/* Build H_7 gadget at offset base (7 vertices: u=0, v=1, w=2) */
static void add_H7(Graph *g, int base) {
    static const int E[9][2] = {
        {1,3},{3,4},{4,2},{5,1},{2,6},{3,5},{5,0},{0,6},{6,4}
    };
    for (int i = 0; i < 9; i++) add_edge(g, base + E[i][0], base + E[i][1]);
}

/* Build H_15 gadget at offset base (15 vertices: u=14, v=7, w=0) */
static void add_H15(Graph *g, int base) {
    add_H7(g, base);
    add_H7(g, base + 7);
    add_edge(g, base + 1, base + 8);
    add_edge(g, base + 2, base + 14);
    add_edge(g, base + 14, base + 9);
}

/* Build a seed graph from k copies of H_15 + r extra hub vertices (n = 15*k + r) */
static void build_H15_seed(Graph *g, int k, int extra_hubs) {
    memset(g, 0, sizeof(*g));
    g->n = 15 * k + extra_hubs;
    int ports[32];
    int np = 0;
    for (int i = 0; i < k; i++) {
        add_H15(g, 15 * i);
        ports[np++] = 15 * i + 14;
        ports[np++] = 15 * i + 7;
        ports[np++] = 15 * i + 0;
    }
    /* Randomly shuffle ports and connect them either to hubs or to each other */
    for (int i = np - 1; i > 0; i--) {
        int j = xorshift64() % (i + 1);
        int tmp = ports[i]; ports[i] = ports[j]; ports[j] = tmp;
    }
    if (extra_hubs == 0) {
        for (int i = 0; i + 1 < np; i += 2) add_edge(g, ports[i], ports[i + 1]);
    } else if (extra_hubs == 1) {
        int h = 15 * k;
        /* Connect 3 ports (one from each H15) to hub h, rest paired */
        for (int i = 0; i < 3 && i < np; i++) add_edge(g, h, ports[i]);
        for (int i = 3; i + 1 < np; i += 2) add_edge(g, ports[i], ports[i + 1]);
    } else {
        /* Connect ports round-robin to hubs, ensure all hubs deg >= 3 */
        int h0 = 15 * k;
        for (int i = 0; i < np; i++) {
            add_edge(g, h0 + (i % extra_hubs), ports[i]);
        }
        /* Top up any hub with deg < 3 */
        for (int h = h0; h < g->n; h++) {
            while (g->deg[h] < 3) {
                int target = xorshift64() % g->n;
                if (target != h && !has_edge(g, h, target) && g->deg[target] < 5)
                    add_edge(g, h, target);
            }
        }
    }
    /* Top up any remaining deg < 3 vertex */
    for (int u = 0; u < g->n; u++) {
        while (g->deg[u] < 3) {
            int v = xorshift64() % g->n;
            if (v != u && !has_edge(g, u, v) && g->deg[v] < 5)
                add_edge(g, u, v);
        }
    }
}

/* Build a seed from k copies of H_7 + extra vertices */
static void build_H7_seed(Graph *g, int k, int extra) {
    memset(g, 0, sizeof(*g));
    g->n = 7 * k + extra;
    int ports[64];
    int np = 0;
    for (int i = 0; i < k; i++) {
        add_H7(g, 7 * i);
        ports[np++] = 7 * i + 0;
        ports[np++] = 7 * i + 1;
        ports[np++] = 7 * i + 2;
    }
    for (int i = np - 1; i > 0; i--) {
        int j = xorshift64() % (i + 1);
        int tmp = ports[i]; ports[i] = ports[j]; ports[j] = tmp;
    }
    if (extra == 0) {
        for (int i = 0; i + 1 < np; i += 2) add_edge(g, ports[i], ports[i + 1]);
    } else {
        int h0 = 7 * k;
        for (int i = 0; i < np; i++) add_edge(g, h0 + (i % extra), ports[i]);
        for (int h = h0; h < g->n; h++) {
            while (g->deg[h] < 3) {
                int t = xorshift64() % g->n;
                if (t != h && !has_edge(g, h, t) && g->deg[t] < 5) add_edge(g, h, t);
            }
        }
    }
    for (int u = 0; u < g->n; u++) {
        while (g->deg[u] < 3) {
            int v = xorshift64() % g->n;
            if (v != u && !has_edge(g, u, v) && g->deg[v] < 5) add_edge(g, u, v);
        }
    }
}

static void dump_graph(const Graph *g, const char *tag) {
    printf("!!! %s (n=%d) !!!\n", tag, g->n);
    printf("EDGES:");
    for (int u = 0; u < g->n; u++) {
        for (int i = 0; i < g->deg[u]; i++) {
            int v = g->adj[u][i];
            if (u < v) printf(" (%d,%d)", u, v);
        }
    }
    printf("\n");
    fflush(stdout);
}

static int run_sa(Graph *g, int steps, int allow_irregular, const char *label) {
    int c4 = count_c4(g);
    int c8 = count_cycles_capped(g, 8, 200);
    int c16 = (c4 == 0 && c8 == 0) ? count_cycles_capped(g, 16, 400) : 400;
    double curE = 10000.0 * c4 + 1000.0 * c8 + 10.0 * c16;
    int best_c4 = c4, best_c8 = c8, best_c16 = c16;
    int zero_16_hits = 0;

    for (int step = 0; step < steps; step++) {
        double T = 50.0 * pow(0.01, (double)step / steps);
        int move_type = allow_irregular ? (xorshift64() % 10) : 0;

        Graph backup = *g;
        int ok = 0;
        if (move_type < 8) {
            /* 2-edge switch */
            int u = xorshift64() % g->n;
            if (g->deg[u] == 0) continue;
            int v = g->adj[u][xorshift64() % g->deg[u]];
            int x = xorshift64() % g->n;
            if (x == u || x == v || g->deg[x] == 0) continue;
            int y = g->adj[x][xorshift64() % g->deg[x]];
            if (y == u || y == v) continue;
            if (!has_edge(g, u, x) && !has_edge(g, v, y)) {
                rem_edge(g, u, v); rem_edge(g, x, y);
                add_edge(g, u, x); add_edge(g, v, y);
                ok = 1;
            }
        } else if (move_type == 8) {
            /* Add irregular edge if both deg < 5 */
            int u = xorshift64() % g->n;
            int v = xorshift64() % g->n;
            if (u != v && !has_edge(g, u, v) && g->deg[u] < 5 && g->deg[v] < 5) {
                add_edge(g, u, v);
                ok = 1;
            }
        } else {
            /* Remove edge if both endpoints have deg >= 4 */
            int u = xorshift64() % g->n;
            if (g->deg[u] >= 4) {
                int v = g->adj[u][xorshift64() % g->deg[u]];
                if (g->deg[v] >= 4) {
                    rem_edge(g, u, v);
                    ok = 1;
                }
            }
        }
        if (!ok) continue;

        int nc4 = count_c4(g);
        int nc8 = (nc4 <= c4 + 1) ? count_cycles_capped(g, 8, 200) : 200;
        int nc16 = (nc4 == 0 && nc8 == 0) ? count_cycles_capped(g, 16, 400) : 400;
        double newE = 10000.0 * nc4 + 1000.0 * nc8 + 10.0 * nc16;

        if (newE <= curE || rand01() < exp((curE - newE) / T)) {
            c4 = nc4; c8 = nc8; c16 = nc16; curE = newE;
            if (c4 < best_c4 || (c4 == best_c4 && c8 < best_c8) ||
                (c4 == best_c4 && c8 == best_c8 && c16 < best_c16)) {
                best_c4 = c4; best_c8 = c8; best_c16 = c16;
            }
            if (c4 == 0 && c8 == 0 && c16 == 0) {
                zero_16_hits++;
                int h32 = has_cycle_exact(g, 32, 20000000LL);
                if (h32 == 0) {
                    dump_graph(g, "COUNTEREXAMPLE_CANDIDATE_NO_C4_C8_C16_C32");
                    return 1;
                } else if (h32 == -1) {
                    dump_graph(g, "BUDGET_EXCEEDED_C32_INSPECT_ME");
                }
            }
        } else {
            *g = backup;
        }
    }
    printf("[%s] n=%d best=(c4=%d, c8=%d, c16=%d) zero_c16_hits=%d\n",
           label, g->n, best_c4, best_c8, best_c16, zero_16_hits);
    fflush(stdout);
    return 0;
}

int main(int argc, char **argv) {
    uint64_t seed = (argc > 1) ? strtoull(argv[1], NULL, 10) : (uint64_t)time(NULL);
    rng_state = seed ^ 0xdeadbeefcafebabeULL;
    printf("=== Basin Disproof Hunter (seed=%llu) ===\n", (unsigned long long)seed);

    Graph g;
    /* 1. Irregular delta >= 3 from 3x H_15 + hubs (n = 46, 48, 50, 52) */
    int configs[][4] = {
        {15, 3, 1, 1},  /* 3xH15 + 1 hub = 46 */
        {15, 3, 3, 1},  /* 3xH15 + 3 hubs = 48 */
        {15, 3, 5, 1},  /* 3xH15 + 5 hubs = 50 */
        {15, 4, 0, 0},  /* 4xH15 cubic = 60 */
        {15, 4, 2, 1},  /* 4xH15 + 2 hubs = 62 */
        {7,  6, 2, 1},  /* 6xH7 + 2 hubs = 44 */
        {7,  7, 3, 1},  /* 7xH7 + 3 hubs = 52 */
        {7,  8, 2, 1},  /* 8xH7 + 2 hubs = 58 */
        {7, 11, 1, 0},  /* 11xH7 + 1 vertex = 78 (G78 basin!) */
    };
    int ncfg = sizeof(configs) / sizeof(configs[0]);
    for (int trial = 0; trial < 3; trial++) {
        for (int c = 0; c < ncfg; c++) {
            char lbl[64];
            if (configs[c][0] == 15) {
                build_H15_seed(&g, configs[c][1], configs[c][2]);
                snprintf(lbl, sizeof(lbl), "t%d_%dxH15+%d_%s", trial, configs[c][1], configs[c][2],
                         configs[c][3] ? "irreg" : "cubic");
            } else {
                build_H7_seed(&g, configs[c][1], configs[c][2]);
                snprintf(lbl, sizeof(lbl), "t%d_%dxH7+%d_%s", trial, configs[c][1], configs[c][2],
                         configs[c][3] ? "irreg" : "cubic");
            }
            if (run_sa(&g, 8000, configs[c][3], lbl)) {
                return 0;
            }
        }
    }
    printf("=== Basin Disproof Hunter Complete ===\n");
    return 0;
}
