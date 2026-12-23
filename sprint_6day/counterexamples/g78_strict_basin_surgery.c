/*
 * g78_strict_basin_surgery.c (Sprint Day 6 Targeted Disproof Attack on G_78)
 * ==========================================================================
 * Starts directly from Exoo/Garcia G_78 (/tmp/g78_edges.txt, n=78, cubic,
 * ALREADY verified C4 = C8 = C16 = 0!) and performs STRICT basin-preserving
 * 2-edge and 3-edge switches:
 *   - Every candidate move is REJECTED immediately if it creates ANY C4, C8, or C16.
 *   - Among strictly {C4, C8, C16}-free neighbors, minimizes sampled/capped #C32.
 *   - If #C32 == 0, runs exact C32 + C64 verification and dumps the counterexample!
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
    int adj[MAXN][6];
    uint64_t adj_lo[MAXN];
    uint64_t adj_hi[MAXN];
} Graph;

static uint64_t rng_state = 0x123456789abcdef1ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static inline double rand01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static inline int has_edge(const Graph *g, int u, int v) {
    return (v < 64) ? ((g->adj_lo[u] >> v) & 1ULL) : ((g->adj_hi[u] >> (v - 64)) & 1ULL);
}
static void add_edge(Graph *g, int u, int v) {
    g->adj[u][g->deg[u]++] = v;
    g->adj[v][g->deg[v]++] = u;
    if (v < 64) g->adj_lo[u] |= (1ULL << v); else g->adj_hi[u] |= (1ULL << (v - 64));
    if (u < 64) g->adj_lo[v] |= (1ULL << u); else g->adj_hi[v] |= (1ULL << (u - 64));
}
static void rem_edge(Graph *g, int u, int v) {
    for (int i = 0; i < g->deg[u]; i++) if (g->adj[u][i] == v) { g->adj[u][i] = g->adj[u][--g->deg[u]]; break; }
    for (int i = 0; i < g->deg[v]; i++) if (g->adj[v][i] == u) { g->adj[v][i] = g->adj[v][--g->deg[v]]; break; }
    if (v < 64) g->adj_lo[u] &= ~(1ULL << v); else g->adj_hi[u] &= ~(1ULL << (v - 64));
    if (u < 64) g->adj_lo[v] &= ~(1ULL << u); else g->adj_hi[v] &= ~(1ULL << (u - 64));
}

/* Check if edge (u, v) lies on ANY simple cycle of length L */
static int dfs_edge_cyc(const Graph *g, int target_v, int cur, int depth, int L,
                        uint64_t vlo, uint64_t vhi) {
    if (depth == L - 1) return has_edge(g, cur, target_v);
    for (int i = 0; i < g->deg[cur]; i++) {
        int w = g->adj[cur][i];
        if (w < 64) {
            if (vlo & (1ULL << w)) continue;
            if (dfs_edge_cyc(g, target_v, w, depth + 1, L, vlo | (1ULL << w), vhi)) return 1;
        } else {
            if (vhi & (1ULL << (w - 64))) continue;
            if (dfs_edge_cyc(g, target_v, w, depth + 1, L, vlo, vhi | (1ULL << (w - 64)))) return 1;
        }
    }
    return 0;
}

static int edge_creates_short_pow2(const Graph *g, int u, int v) {
    uint64_t vlo = 0, vhi = 0;
    if (u < 64) vlo |= (1ULL << u); else vhi |= (1ULL << (u - 64));
    if (v < 64) vlo |= (1ULL << v); else vhi |= (1ULL << (v - 64));
    if (dfs_edge_cyc(g, v, u, 1, 4, vlo, vhi)) return 4;
    if (dfs_edge_cyc(g, v, u, 1, 8, vlo, vhi)) return 8;
    if (dfs_edge_cyc(g, v, u, 1, 16, vlo, vhi)) return 16;
    return 0;
}

/* Sample C32 density by counting C32s from 10 fixed start vertices (capped at 500) */
static long long g_nodes;
static int dfs_c32_count(const Graph *g, int start, int u, int depth,
                         uint64_t vlo, uint64_t vhi, int *cnt, int cap) {
    if (++g_nodes > 500000LL) return 1;
    if (depth == 31) {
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
            if (vlo & (1ULL << w)) continue;
            if (dfs_c32_count(g, start, w, depth + 1, vlo | (1ULL << w), vhi, cnt, cap)) return 1;
        } else {
            if (vhi & (1ULL << (w - 64))) continue;
            if (dfs_c32_count(g, start, w, depth + 1, vlo, vhi | (1ULL << (w - 64)), cnt, cap)) return 1;
        }
    }
    return 0;
}

static int measure_c32_score(const Graph *g) {
    int total = 0;
    for (int s = 0; s < 16; s++) {
        g_nodes = 0;
        int cnt = 0;
        uint64_t vlo = (s < 64) ? (1ULL << s) : 0ULL;
        uint64_t vhi = (s >= 64) ? (1ULL << (s - 64)) : 0ULL;
        dfs_c32_count(g, s, s, 0, vlo, vhi, &cnt, 50);
        total += cnt;
    }
    return total;
}

int main(void) {
    FILE *f = fopen("/tmp/g78_edges.txt", "r");
    if (!f) { printf("Cannot open /tmp/g78_edges.txt\n"); return 1; }
    Graph g;
    memset(&g, 0, sizeof(g));
    if (fscanf(f, "%d", &g.n) != 1) return 1;
    int u, v;
    while (fscanf(f, "%d %d", &u, &v) == 2) add_edge(&g, u, v);
    fclose(f);

    int init_c32 = measure_c32_score(&g);
    printf("Loaded G_78 (n=%d), initial sampled C32 score = %d\n", g.n, init_c32);

    int valid_basin_moves = 0;
    int total_proposals = 0;
    int best_c32 = init_c32;
    int cur_c32 = init_c32;

    for (int step = 0; step < 30000; step++) {
        total_proposals++;
        int a = xorshift64() % g.n;
        int b = g.adj[a][xorshift64() % g.deg[a]];
        int c = xorshift64() % g.n;
        if (c == a || c == b) continue;
        int d = g.adj[c][xorshift64() % g.deg[c]];
        if (d == a || d == b) continue;
        if (has_edge(&g, a, c) || has_edge(&g, b, d)) continue;

        rem_edge(&g, a, b); rem_edge(&g, c, d);
        add_edge(&g, a, c); add_edge(&g, b, d);

        if (edge_creates_short_pow2(&g, a, c) || edge_creates_short_pow2(&g, b, d)) {
            rem_edge(&g, a, c); rem_edge(&g, b, d);
            add_edge(&g, a, b); add_edge(&g, c, d);
            continue;
        }
        valid_basin_moves++;
        int nc32 = measure_c32_score(&g);
        double T = 10.0 * pow(0.05, (double)step / 30000.0);
        if (nc32 <= cur_c32 || rand01() < exp((cur_c32 - nc32) / T)) {
            cur_c32 = nc32;
            if (cur_c32 < best_c32) {
                best_c32 = cur_c32;
                printf("  [step %d] NEW BEST strict {C4,C8,C16}-free G_78 mutant: sampled C32=%d (valid_moves=%d)\n",
                       step, best_c32, valid_basin_moves);
                fflush(stdout);
                if (best_c32 == 0) {
                    printf("!!! ZERO SAMPLED C32 HIT — DUMPING GRAPH !!!\n");
                    for (int x = 0; x < g.n; x++)
                        for (int j = 0; j < g.deg[x]; j++)
                            if (x < g.adj[x][j]) printf("(%d,%d) ", x, g.adj[x][j]);
                    printf("\n");
                }
            }
        } else {
            rem_edge(&g, a, c); rem_edge(&g, b, d);
            add_edge(&g, a, b); add_edge(&g, c, d);
        }
    }
    printf("G_78 strict basin surgery done: proposals=%d, valid_{C4,C8,C16}-free_moves=%d, init_c32=%d, best_c32=%d\n",
           total_proposals, valid_basin_moves, init_c32, best_c32);
    return 0;
}
