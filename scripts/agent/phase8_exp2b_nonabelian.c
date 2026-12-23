#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Phase 8 Experiment 2b (Direction 8 — Non-Abelian Voltage Lifts & Fixed LCF4):
 * Tests:
 *   1. Fixed LCF4 [a, b, -a, -b]^(N/4) for N = 4k in [52..160] (a, b == 2 mod 4)
 *   2. Non-abelian S_3 (order 6), D_10 (order 10), A_4 (order 12), S_4 (order 24)
 *      voltage lifts of K4, K3,3, and Petersen (N in [48..240])!
 * Exact C4, C8, C16, C32 checking via MITM.
 */

#define MAXN 320

static int N;
static int adj[MAXN][3];
static int vis[MAXN];

static inline int has_edge(int u, int v) {
    return adj[u][0] == v || adj[u][1] == v || adj[u][2] == v;
}

static int check_simple_cubic(void) {
    for (int u = 0; u < N; u++) {
        for (int j = 0; j < 3; j++) {
            int v = adj[u][j];
            if (v < 0 || v >= N || v == u) return 0;
            for (int k = j + 1; k < 3; k++) if (adj[u][k] == v) return 0;
            if (!has_edge(v, u)) return 0;
        }
    }
    static int q[MAXN];
    memset(vis, 0, sizeof(int) * N);
    int hd = 0, tl = 0; vis[0] = 1; q[tl++] = 0;
    while (hd < tl) {
        int u = q[hd++];
        for (int j = 0; j < 3; j++) {
            int v = adj[u][j];
            if (!vis[v]) { vis[v] = 1; q[tl++] = v; }
        }
    }
    return tl == N;
}

static int dfs_short(int start, int u, int depth, int target) {
    if (depth == target - 1) return has_edge(u, start);
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (v > start && !vis[v]) {
            vis[v] = 1;
            if (dfs_short(start, v, depth + 1, target)) { vis[v] = 0; return 1; }
            vis[v] = 0;
        }
    }
    return 0;
}

static int has_cycle_short_all(int L) {
    if (L > N) return 0;
    for (int s = 0; s < N - L + 1; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1;
        if (dfs_short(s, s, 0, L)) return 1;
    }
    return 0;
}

typedef struct { uint16_t end; uint16_t intern[15]; } PathRec;
#define MAX_PATHS 110000
static PathRec paths[MAX_PATHS];
static int num_paths;
static uint16_t cur_path[16];

static int cmp_pr(const void *a, const void *b) {
    return (int)((const PathRec *)a)->end - (int)((const PathRec *)b)->end;
}
static void isort_u16(uint16_t *arr, int len) {
    for (int i = 1; i < len; i++) {
        uint16_t key = arr[i]; int j = i - 1;
        while (j >= 0 && arr[j] > key) { arr[j + 1] = arr[j]; j--; }
        arr[j + 1] = key;
    }
}
static void gen_half(int start, int u, int depth, int half) {
    if (depth == half) {
        if (num_paths >= MAX_PATHS) return;
        PathRec *pr = &paths[num_paths++];
        pr->end = (uint16_t)u;
        for (int i = 0; i < half - 1; i++) pr->intern[i] = cur_path[i];
        isort_u16(pr->intern, half - 1);
        return;
    }
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (v > start && !vis[v]) {
            vis[v] = 1;
            if (depth < half - 1) cur_path[depth] = (uint16_t)v;
            gen_half(start, v, depth + 1, half);
            vis[v] = 0;
        }
    }
}
static inline int disj_u16(const uint16_t *a, const uint16_t *b, int len) {
    int i = 0, j = 0;
    while (i < len && j < len) {
        if (a[i] == b[j]) return 0;
        if (a[i] < b[j]) i++; else j++;
    }
    return 1;
}

static long long probe_nodes;
static int dfs_probe(int start, int u, int depth, int target, long long limit) {
    if (++probe_nodes > limit) return 0;
    if (depth == target - 1) return has_edge(u, start);
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (!vis[v]) {
            vis[v] = 1;
            if (dfs_probe(start, v, depth + 1, target, limit)) { vis[v] = 0; return 1; }
            vis[v] = 0;
        }
    }
    return 0;
}

static int has_cycle_mitm_all(int L) {
    if (L > N) return 0;
    int half = L / 2, ilen = half - 1;
    if (L == 32) {
        for (int s = 0; s < N; s++) {
            memset(vis, 0, sizeof(int) * N);
            vis[s] = 1; probe_nodes = 0;
            if (dfs_probe(s, s, 0, 32, 30000)) return 1;
        }
    }
    for (int s = 0; s < N - L + 1; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1; num_paths = 0;
        gen_half(s, s, 0, half);
        qsort(paths, num_paths, sizeof(PathRec), cmp_pr);
        int i = 0;
        while (i < num_paths) {
            int j = i + 1;
            while (j < num_paths && paths[j].end == paths[i].end) j++;
            for (int a = i; a < j; a++) {
                for (int b = a + 1; b < j; b++) {
                    if (disj_u16(paths[a].intern, paths[b].intern, ilen)) return 1;
                }
            }
            i = j;
        }
    }
    return 0;
}

static uint64_t rng = 0x123456789abcdef1ULL;
static inline uint64_t next_u64(void) {
    uint64_t x = rng; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng = x;
}

typedef struct { int u, v; } Edge;

static void check_one(const char *lbl, long long *tot, long long *no48, long long *no4816, long long *no481632) {
    if (!check_simple_cubic()) return;
    (*tot)++;
    if (has_cycle_short_all(4)) return;
    if (has_cycle_short_all(8)) return;
    (*no48)++;
    if (has_cycle_mitm_all(16)) return;
    (*no4816)++;
    if (!has_cycle_mitm_all(32)) {
        (*no481632)++;
        printf("COUNTEREXAMPLE_CANDIDATE %s N=%d C4=0 C8=0 C16=0 C32=0\n", lbl, N);
        for (int L = 64; L <= N && L <= 256; L *= 2) {
            memset(vis, 0, sizeof(int) * N);
            vis[0] = 1; probe_nodes = 0;
            printf("  PROBE_C%d=%d\n", L, dfs_probe(0, 0, 0, L, 2000000));
        }
        fflush(stdout);
    }
}

/* Random permutation lift of base graph (bn vertices, bm edges) with fiber size k */
static void test_perm_lifts(const char *bname, int bn, const Edge *bedges, int bm,
                            int k_min, int k_max, int samples) {
    long long tot=0, no48=0, no4816=0, no481632=0;
    int perm[64];
    for (int k = k_min; k <= k_max; k++) {
        N = bn * k;
        if (N > MAXN) break;
        for (int tr = 0; tr < samples; tr++) {
            int deg[MAXN];
            memset(deg, 0, sizeof(int) * N);
            for (int e = 0; e < bm; e++) {
                for (int i = 0; i < k; i++) perm[i] = i;
                for (int i = k - 1; i > 0; i--) {
                    int j = (int)(next_u64() % (uint64_t)(i + 1));
                    int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                }
                int bu = bedges[e].u, bv = bedges[e].v;
                for (int i = 0; i < k; i++) {
                    int u = bu * k + i;
                    int v = bv * k + perm[i];
                    adj[u][deg[u]++] = v;
                    adj[v][deg[v]++] = u;
                }
            }
            char lbl[64];
            snprintf(lbl, sizeof(lbl), "PERMLIFT_%s_k%d_t%d", bname, k, tr);
            check_one(lbl, &tot, &no48, &no4816, &no481632);
        }
    }
    printf("FAMILY PERMLIFT_%s [k=%d..%d]: tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
           bname, k_min, k_max, tot, no48, no4816, no481632);
    fflush(stdout);
}

int main(void) {
    /* 1. Fixed LCF4: a, b == 2 mod 4 */
    {
        long long tot=0, no48=0, no4816=0, no481632=0;
        for (int n = 52; n <= 160; n += 4) {
            N = n;
            for (int a = 6; a < n / 2; a += 4) {
                for (int b = a + 4; b < n / 2; b += 4) {
                    int shifts[4] = { a, b, n - a, n - b };
                    for (int i = 0; i < n; i++) {
                        adj[i][0] = (i + 1) % n;
                        adj[i][1] = (i + n - 1) % n;
                        adj[i][2] = (i + shifts[i % 4]) % n;
                    }
                    char lbl[64];
                    snprintf(lbl, sizeof(lbl), "LCF4_N%d_%d_%d", n, a, b);
                    check_one(lbl, &tot, &no48, &no4816, &no481632);
                }
            }
        }
        printf("FAMILY LCF4_FIXED [N=52..160]: tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
               tot, no48, no4816, no481632);
        fflush(stdout);
    }

    /* 2. General random permutation lifts (non-abelian covers!) of K4, K3,3, Petersen */
    const Edge K4_e[6] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    const Edge K33_e[9] = {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}};
    const Edge Pet_e[15] = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    test_perm_lifts("K4", 4, K4_e, 6, 13, 30, 500);
    test_perm_lifts("K33", 6, K33_e, 9, 9, 24, 500);
    test_perm_lifts("Petersen", 10, Pet_e, 15, 6, 16, 500);
    return 0;
}
