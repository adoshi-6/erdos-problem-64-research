#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

/*
 * Phase 7 Route 10: High-speed Simulated Annealing / Tabu 2-Opt Counterexample Hunter
 * for Erdos Problem #64 on cubic graphs of order n in [50..62] (where C4=C8=C16=C32=0
 * is an IMMEDIATE FULL COUNTEREXAMPLE to Erdos Problem #64, since n < 64!).
 *
 * Energy E(G) = 10000*#C4 + 500*#C8 + 50*#C16 + 10*#C32_witnesses
 * (with exact C4, C8, C16, C32 verification whenever E(G) == 0!).
 */

#define MAXN 128

static int N;
static int adj[MAXN][3];
static uint64_t rng_state;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}

static inline int has_edge(int u, int v) {
    return adj[u][0] == v || adj[u][1] == v || adj[u][2] == v;
}

static int replace_nb(int u, int old_v, int new_v) {
    for (int i = 0; i < 3; i++) {
        if (adj[u][i] == old_v) { adj[u][i] = new_v; return 1; }
    }
    return 0;
}

/* Generate random simple 3-regular graph via configuration model + restarts */
static void init_random_cubic(void) {
    int stubs[MAXN * 3];
    int m2 = 3 * N;
    while (1) {
        for (int i = 0; i < N; i++) {
            stubs[3 * i] = i;
            stubs[3 * i + 1] = i;
            stubs[3 * i + 2] = i;
        }
        for (int i = m2 - 1; i > 0; i--) {
            int j = (int)(xorshift64() % (uint64_t)(i + 1));
            int tmp = stubs[i]; stubs[i] = stubs[j]; stubs[j] = tmp;
        }
        int deg[MAXN];
        memset(deg, 0, sizeof(int) * N);
        int ok = 1;
        for (int i = 0; i < m2; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v) { ok = 0; break; }
            for (int k = 0; k < deg[u]; k++) if (adj[u][k] == v) { ok = 0; break; }
            if (!ok) break;
            adj[u][deg[u]++] = v;
            adj[v][deg[v]++] = u;
        }
        if (ok) return;
    }
}

/* Fast exact counts of C4 and C8; fast bounded witness count of C16 and C32 */
static int count_C4(void) {
    int cnt = 0;
    for (int a = 0; a < N; a++) {
        for (int i = 0; i < 3; i++) {
            int b = adj[a][i];
            if (b <= a) continue;
            for (int j = 0; j < 3; j++) {
                int c = adj[b][j];
                if (c <= a) continue;
                for (int k = 0; k < 3; k++) {
                    int d = adj[c][k];
                    if (d > b && d != a && has_edge(d, a)) cnt++;
                }
            }
        }
    }
    return cnt;
}

static int vis[MAXN];
static int dfs_count_bounded(int start, int u, int depth, int target, int *cnt, int limit) {
    if (*cnt >= limit) return 1;
    if (depth == target - 1) {
        if (has_edge(u, start)) (*cnt)++;
        return (*cnt >= limit);
    }
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (v > start && !vis[v]) {
            vis[v] = 1;
            if (dfs_count_bounded(start, v, depth + 1, target, cnt, limit)) {
                vis[v] = 0;
                return 1;
            }
            vis[v] = 0;
        }
    }
    return 0;
}

static int count_cycle_bounded(int target, int limit) {
    if (target > N) return 0;
    int cnt = 0;
    for (int s = 0; s < N - target + 1 && cnt < limit; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1;
        dfs_count_bounded(s, s, 0, target, &cnt, limit);
    }
    return cnt / 2; /* each cycle counted twice (both orientations) -> wait, if limit hit, >= limit/2 */
}

/* Fast probe for C32: check per-vertex bounded DFS to estimate how many vertices lie on C32 */
static long long node_budget;
static int dfs_c32_probe(int start, int u, int depth) {
    if (--node_budget <= 0) return 0;
    if (depth == 31) return has_edge(u, start);
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (!vis[v]) {
            vis[v] = 1;
            if (dfs_c32_probe(start, v, depth + 1)) { vis[v] = 0; return 1; }
            vis[v] = 0;
        }
    }
    return 0;
}

static int count_c32_vertices_fast(int budget_per_v) {
    int hits = 0;
    for (int s = 0; s < N; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1;
        node_budget = budget_per_v;
        if (dfs_c32_probe(s, s, 0)) hits++;
    }
    return hits;
}

/* Exact MITM verification for C16 and C32 from ALL vertices (used when fast score == 0!) */
typedef struct { uint8_t end; uint8_t intern[15]; } PathRec;
#define MAX_PATHS 110000
static PathRec paths[MAX_PATHS];
static int num_paths;
static uint8_t cur_path[16];

static int cmp_pr(const void *a, const void *b) {
    return (int)((const PathRec *)a)->end - (int)((const PathRec *)b)->end;
}
static void isort_u8(uint8_t *arr, int len) {
    for (int i = 1; i < len; i++) {
        uint8_t key = arr[i]; int j = i - 1;
        while (j >= 0 && arr[j] > key) { arr[j + 1] = arr[j]; j--; }
        arr[j + 1] = key;
    }
}
static void gen_half(int start, int u, int depth, int half) {
    if (depth == half) {
        if (num_paths >= MAX_PATHS) return;
        PathRec *pr = &paths[num_paths++];
        pr->end = (uint8_t)u;
        for (int i = 0; i < half - 1; i++) pr->intern[i] = cur_path[i];
        isort_u8(pr->intern, half - 1);
        return;
    }
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (v > start && !vis[v]) {
            vis[v] = 1;
            if (depth < half - 1) cur_path[depth] = (uint8_t)v;
            gen_half(start, v, depth + 1, half);
            vis[v] = 0;
        }
    }
}
static inline int disj_u8(const uint8_t *a, const uint8_t *b, int len) {
    int i = 0, j = 0;
    while (i < len && j < len) {
        if (a[i] == b[j]) return 0;
        if (a[i] < b[j]) i++; else j++;
    }
    return 1;
}
static int exact_has_cycle(int L) {
    if (L > N) return 0;
    int half = L / 2;
    int ilen = half - 1;
    for (int s = 0; s < N - L + 1; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1;
        num_paths = 0;
        gen_half(s, s, 0, half);
        qsort(paths, num_paths, sizeof(PathRec), cmp_pr);
        int i = 0;
        while (i < num_paths) {
            int j = i + 1;
            while (j < num_paths && paths[j].end == paths[i].end) j++;
            for (int a = i; a < j; a++) {
                for (int b = a + 1; b < j; b++) {
                    if (disj_u8(paths[a].intern, paths[b].intern, ilen)) return 1;
                }
            }
            i = j;
        }
    }
    return 0;
}

static long long eval_energy(int *o4, int *o8, int *o16, int *o32) {
    int c4 = count_C4();
    *o4 = c4; *o8 = -1; *o16 = -1; *o32 = -1;
    if (c4 > 0) return 1000000LL * c4;
    int c8 = count_cycle_bounded(8, 200);
    *o8 = c8;
    if (c8 > 0) return 10000LL * c8;
    int c16 = count_cycle_bounded(16, 400);
    *o16 = c16;
    if (c16 > 0) return 200LL * c16;
    int c32 = count_c32_vertices_fast(4000);
    *o32 = c32;
    return (long long)c32;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <N> <seconds> <seed>\n", argv[0]);
        return 1;
    }
    N = atoi(argv[1]);
    int max_sec = atoi(argv[2]);
    rng_state = (uint64_t)strtoull(argv[3], NULL, 10) * 6364136223846793005ULL + 1442695040888963407ULL;

    time_t t0 = time(NULL);
    long long best_global = 1e18;
    int best_c4=999, best_c8=999, best_c16=999, best_c32=999;
    long long total_steps = 0, restarts = 0, zero_c4816_hits = 0;

    while (time(NULL) - t0 < max_sec) {
        restarts++;
        init_random_cubic();
        int c4, c8, c16, c32;
        long long curE = eval_energy(&c4, &c8, &c16, &c32);
        double T = 50.0;
        for (int step = 0; step < 8000; step++) {
            total_steps++;
            if ((step & 255) == 0 && time(NULL) - t0 >= max_sec) break;
            /* Pick two random edges (u, v) and (x, y) and try 2-opt swap (u, x), (v, y) */
            int u = (int)(xorshift64() % (uint64_t)N);
            int v = adj[u][xorshift64() % 3];
            int x = (int)(xorshift64() % (uint64_t)N);
            int y = adj[x][xorshift64() % 3];
            if (u == x || u == y || v == x || v == y) continue;
            if (has_edge(u, x) || has_edge(v, y)) continue;

            replace_nb(u, v, x); replace_nb(v, u, y);
            replace_nb(x, y, u); replace_nb(y, x, v);

            int nc4, nc8, nc16, nc32;
            long long newE = eval_energy(&nc4, &nc8, &nc16, &nc32);
            if (nc4 == 0 && nc8 == 0 && nc16 == 0) {
                zero_c4816_hits++;
                if (nc32 == 0) {
                    /* Exact MITM check! */
                    if (!exact_has_cycle(16) && !exact_has_cycle(32)) {
                        printf("COUNTEREXAMPLE_FOUND N=%d seed=%s steps=%lld\n", N, argv[3], total_steps);
                        for (int i = 0; i < N; i++) printf("EDGE %d: %d %d %d\n", i, adj[i][0], adj[i][1], adj[i][2]);
                        fflush(stdout);
                        return 0;
                    }
                    newE = 1; /* probe missed a C32 that MITM found */
                }
            }
            int accept = 0;
            if (newE <= curE) accept = 1;
            else if (curE < 1000000LL) {
                double diff = (double)(newE - curE);
                double prob = exp(-diff / T);
                if (((double)(xorshift64() >> 11) / (double)(1ULL << 53)) < prob) accept = 1;
            }
            if (accept) {
                curE = newE;
                if (curE < best_global) {
                    best_global = curE;
                    best_c4 = nc4; best_c8 = nc8; best_c16 = nc16; best_c32 = nc32;
                }
            } else {
                replace_nb(u, x, v); replace_nb(v, y, u);
                replace_nb(x, u, y); replace_nb(y, v, x);
            }
            T *= 0.9994;
            if (T < 0.2) T = 0.2;
        }
    }
    printf("HUNTER_DONE N=%d seed=%s restarts=%lld steps=%lld zero_c4816=%lld best_E=%lld (c4=%d c8=%d c16=%d c32_v=%d)\n",
           N, argv[3], restarts, total_steps, zero_c4816_hits, best_global, best_c4, best_c8, best_c16, best_c32);
    return 0;
}
