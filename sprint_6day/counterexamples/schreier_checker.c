#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Exact all-vertices C4, C8, C16, C32 checker for non-vertex-transitive cubic graphs
 * (e.g., Schreier coset graphs of order N <= 512).
 */
#define MAXN 512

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

static int has_cycle_short(int L) {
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

static int has_cycle_mitm(int L) {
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

int main(void) {
    char tag[64], gid[128], meta[128];
    long long tot = 0, no48 = 0, no4816 = 0, no481632 = 0;
    while (scanf("%63s", tag) == 1) {
        if (strcmp(tag, "END") == 0) break;
        if (strcmp(tag, "GRAPH") != 0) continue;
        if (scanf("%127s %d %127s", gid, &N, meta) != 3) break;
        for (int u = 0; u < N; u++) {
            if (scanf("%d %d %d", &adj[u][0], &adj[u][1], &adj[u][2]) != 3) return 3;
        }
        if (!check_simple_cubic()) continue;
        tot++;
        if (has_cycle_short(4)) continue;
        if (has_cycle_short(8)) continue;
        no48++;
        if (has_cycle_mitm(16)) continue;
        no4816++;
        printf("NO4816_HIT %s N=%d %s\n", gid, N, meta);
        fflush(stdout);
        if (!has_cycle_mitm(32)) {
            no481632++;
            printf("COUNTEREXAMPLE_CANDIDATE %s N=%d %s\n", gid, N, meta);
            for (int u = 0; u < N; u++) printf("  ADJ %d: %d %d %d\n", u, adj[u][0], adj[u][1], adj[u][2]);
            for (int L = 64; L <= N && L <= 256; L *= 2) {
                int hit = 0;
                for (int s = 0; s < N && !hit; s++) {
                    memset(vis, 0, sizeof(int) * N);
                    vis[s] = 1; probe_nodes = 0;
                    if (dfs_probe(s, s, 0, L, 500000)) hit = 1;
                }
                printf("  PROBE_C%d=%d\n", L, hit);
            }
            fflush(stdout);
        }
    }
    printf("SCHREIER_SUMMARY tested=%lld no48=%lld no4816=%lld no481632=%lld\n",
           tot, no48, no4816, no481632);
    return 0;
}
