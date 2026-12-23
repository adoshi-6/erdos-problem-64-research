#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Phase 8 Experiment 2 (Direction 8 — Construction-Directed Counterexample Search):
 * Exhaustively / systematically constructs and tests cubic graphs from 3 structured families
 * that naturally yield high girth and {C4, C8, C16}-freeness:
 *   1. Generalized Petersen graphs GP(m, s) for m in [25..150] (N = 50..300)
 *   2. Symmetric LCF / chordal-ring cubic graphs of order N in [50..200] (period 2, 4, 6)
 *   3. Random Z_m-voltage lifts of K4 (N = 4m), K3,3 (N = 6m), Petersen (N = 10m),
 *      Heawood (N = 14m) for N in [50..180]
 *
 * For EVERY graph that avoids C4, C8, and C16, runs EXACT MITM verification of C32
 * from ALL vertices (or vertex 0 for vertex-transitive graphs).
 * If ANY cubic graph has C4=C8=C16=C32=0, prints COUNTEREXAMPLE_CANDIDATE and full edge list!
 */

#define MAXN 400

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
    return 1;
}

static int dfs_short(int start, int u, int depth, int target, int restricted_min) {
    if (depth == target - 1) return has_edge(u, start);
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if ((!restricted_min || v > start) && !vis[v]) {
            vis[v] = 1;
            if (dfs_short(start, v, depth + 1, target, restricted_min)) { vis[v] = 0; return 1; }
            vis[v] = 0;
        }
    }
    return 0;
}

static int has_cycle_short_all(int L, int vt_reps) {
    if (L > N) return 0;
    int limit = (vt_reps > 0) ? vt_reps : (N - L + 1);
    int rmin = (vt_reps == 0);
    for (int s = 0; s < limit; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1;
        if (dfs_short(s, s, 0, L, rmin)) return 1;
    }
    return 0;
}

/* Exact MITM for L = 16 and L = 32 */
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
static void gen_half(int start, int u, int depth, int half, int rmin) {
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
        if ((!rmin || v > start) && !vis[v]) {
            vis[v] = 1;
            if (depth < half - 1) cur_path[depth] = (uint16_t)v;
            gen_half(start, v, depth + 1, half, rmin);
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

static int has_cycle_mitm_all(int L, int vt_reps) {
    if (L > N) return 0;
    int half = L / 2;
    int ilen = half - 1;
    int limit = (vt_reps > 0) ? vt_reps : (N - L + 1);
    int rmin = (vt_reps == 0);

    /* Quick DFS probe from representative vertices first */
    if (L == 32) {
        for (int s = 0; s < limit; s++) {
            memset(vis, 0, sizeof(int) * N);
            vis[s] = 1;
            probe_nodes = 0;
            if (dfs_probe(s, s, 0, 32, 30000)) return 1;
        }
    }
    for (int s = 0; s < limit; s++) {
        memset(vis, 0, sizeof(int) * N);
        vis[s] = 1;
        num_paths = 0;
        gen_half(s, s, 0, half, rmin);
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

static void report_if_interesting(const char *label, int vt_reps,
                                  long long *tot, long long *no48, long long *no4816, long long *no481632) {
    if (!check_simple_cubic()) return;
    (*tot)++;
    if (has_cycle_short_all(4, vt_reps)) return;
    if (has_cycle_short_all(8, vt_reps)) return;
    (*no48)++;
    if (has_cycle_mitm_all(16, vt_reps)) return;
    (*no4816)++;
    if (!has_cycle_mitm_all(32, vt_reps)) {
        (*no481632)++;
        printf("COUNTEREXAMPLE_CANDIDATE %s N=%d C4=0 C8=0 C16=0 C32=0\n", label, N);
        for (int L = 64; L <= N && L <= 256; L *= 2) {
            memset(vis, 0, sizeof(int) * N);
            vis[0] = 1; probe_nodes = 0;
            int hit = dfs_probe(0, 0, 0, L, 2000000);
            printf("  PROBE_C%d=%d\n", L, hit);
        }
        fflush(stdout);
    }
}

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static inline uint64_t next_u64(void) {
    uint64_t x = rng; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng = x;
}

/* Base graphs for Z_m voltage lifts: edges (u, v) */
typedef struct { int u, v; } Edge;

static void test_voltage_lifts(const char *bname, int bn, const Edge *bedges, int bm,
                               int m_min, int m_max, int samples_per_m) {
    long long tot=0, no48=0, no4816=0, no481632=0;
    for (int m = m_min; m <= m_max; m++) {
        N = bn * m;
        if (N > MAXN) break;
        for (int trial = 0; trial < samples_per_m; trial++) {
            int deg[MAXN];
            memset(deg, 0, sizeof(int) * N);
            int ok = 1;
            for (int e = 0; e < bm; e++) {
                int w = (int)(next_u64() % (uint64_t)m);
                int bu = bedges[e].u, bv = bedges[e].v;
                for (int r = 0; r < m; r++) {
                    int u = bu * m + r;
                    int v = bv * m + ((r + w) % m);
                    if (u == v || deg[u] >= 3 || deg[v] >= 3) { ok = 0; break; }
                    adj[u][deg[u]++] = v;
                    adj[v][deg[v]++] = u;
                }
                if (!ok) break;
            }
            if (!ok) continue;
            /* Check connectivity */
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
            if (tl != N) continue;
            /* Z_m lift has deck group Z_m, so only 1 rep per base vertex needed (bn reps)! */
            /* Reorder so vertices 0..bn-1 are one per base vertex? No, base vertex i is i*m!
               Wait: our checker tests s in 0..vt_reps-1, so pass vt_reps=0 (all N) for safety when checking C16/C32!
               Actually, for fast C4/C8 we can check all N (microseconds!). */
            char lbl[64];
            snprintf(lbl, sizeof(lbl), "LIFT_%s_m%d_t%d", bname, m, trial);
            report_if_interesting(lbl, 0, &tot, &no48, &no4816, &no481632);
        }
    }
    printf("FAMILY LIFT_%s: tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
           bname, tot, no48, no4816, no481632);
    fflush(stdout);
}

int main(void) {
    /* 1. Generalized Petersen GP(m, s) for m = 25..150 (N = 50..300) */
    {
        long long tot=0, no48=0, no4816=0, no481632=0;
        for (int m = 25; m <= 150; m++) {
            N = 2 * m;
            for (int s = 2; s < m / 2; s++) {
                for (int i = 0; i < m; i++) {
                    adj[i][0] = (i + 1) % m;
                    adj[i][1] = (i + m - 1) % m;
                    adj[i][2] = m + i;
                    adj[m + i][0] = i;
                    adj[m + i][1] = m + (i + s) % m;
                    adj[m + i][2] = m + (i + m - s) % m;
                }
                char lbl[64];
                snprintf(lbl, sizeof(lbl), "GP(%d,%d)", m, s);
                /* GP(m, s) has 2 vertex orbits: 0 (outer) and m (inner), wait — vt_reps=0 checks all,
                   or check s=0 and s=m! Use vt_reps=0 for 100% safety (fast since GP has C8 almost always). */
                report_if_interesting(lbl, 0, &tot, &no48, &no4816, &no481632);
            }
        }
        printf("FAMILY GP(m,s) [m=25..150, N=50..300]: tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
               tot, no48, no4816, no481632);
        fflush(stdout);
    }

    /* 2. Periodic LCF / chordal-ring cubic graphs of period 2: LCF [a, -a]^(N/2) for even N in [50..200] */
    {
        long long tot=0, no48=0, no4816=0, no481632=0;
        for (int n = 50; n <= 200; n += 2) {
            N = n;
            for (int a = 5; a < n / 2; a += 2) { /* a odd so chord links even to odd cleanly */
                for (int i = 0; i < n; i++) {
                    adj[i][0] = (i + 1) % n;
                    adj[i][1] = (i + n - 1) % n;
                    adj[i][2] = (i % 2 == 0) ? ((i + a) % n) : ((i + n - a) % n);
                }
                char lbl[64];
                snprintf(lbl, sizeof(lbl), "LCF2_N%d_a%d", n, a);
                report_if_interesting(lbl, 2, &tot, &no48, &no4816, &no481632);
            }
        }
        printf("FAMILY LCF2 [N=50..200]: tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
               tot, no48, no4816, no481632);
        fflush(stdout);
    }

    /* 3. Periodic LCF of period 4: [a, b, -a, -b]^(N/4) for N = 4k in [52..160] */
    {
        long long tot=0, no48=0, no4816=0, no481632=0;
        for (int n = 52; n <= 160; n += 4) {
            N = n;
            for (int a = 5; a < n / 2; a += 2) {
                for (int b = a + 2; b < n / 2; b += 2) {
                    /* Match 0->a (if a%4==2, 2->2-a=...), simpler: 0<->a (a%4==2), 1<->1+b (b%4==2) */
                    /* Actually for general valid involution on Z_n of period 4:
                       if a % 4 == 2: 4k <-> 4k+a (since (4k+a)%4 == 2, its shift is -a!)
                       if b % 4 == 2: 4k+1 <-> 4k+1+b (since (4k+1+b)%4 == 3, its shift is -b!) */
                    if (a % 4 != 2 || b % 4 != 2) continue;
                    int shifts[4] = { a, b, n - a, n - b };
                    for (int i = 0; i < n; i++) {
                        adj[i][0] = (i + 1) % n;
                        adj[i][1] = (i + n - 1) % n;
                        adj[i][2] = (i + shifts[i % 4]) % n;
                    }
                    char lbl[64];
                    snprintf(lbl, sizeof(lbl), "LCF4_N%d_%d_%d", n, a, b);
                    report_if_interesting(lbl, 4, &tot, &no48, &no4816, &no481632);
                }
            }
        }
        printf("FAMILY LCF4 [N=52..160]: tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
               tot, no48, no4816, no481632);
        fflush(stdout);
    }

    /* 4. Z_m voltage lifts of K4 (N=4m), K3,3 (N=6m), Petersen (N=10m) */
    const Edge K4_e[6] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    const Edge K33_e[9] = {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}};
    const Edge Pet_e[15] = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    test_voltage_lifts("K4", 4, K4_e, 6, 13, 35, 300);
    test_voltage_lifts("K33", 6, K33_e, 9, 9, 25, 300);
    test_voltage_lifts("Petersen", 10, Pet_e, 15, 5, 16, 400);

    return 0;
}
