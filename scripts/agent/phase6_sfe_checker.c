#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Exact Symmetric Figure-Eight (SFE) Checker for Cayley graphs Cay(G, S).
 * Supports degree d in {1, 2, 3} (for both cubic graphs and quotient graphs G/A!).
 * Input format:
 *   GRAPH <id_str> <n> <deg> <meta_str>
 *   <n lines of deg space-separated 0-indexed neighbors, vertex 0 = identity>
 *   END
 *
 * Reconstructs exact left-regular action L[g][u] = g * u via colored BFS from 0.
 * A simple 2^k-cycle C (k >= 2) has an SFE iff there exists g in G with |V(C) cap g V(C)| = 1,
 * equivalently some g in G has multiplicity 1 in { u * v^-1 : u, v in V(C) }.
 */

#define MAXN 2048

static int adj[MAXN][3];
static int N, DEG;
static uint16_t *Lmat = NULL; /* N * N */
static uint16_t inv_elm[MAXN];
static int vis[MAXN];
static uint16_t cyc[MAXN];
static int diff_cnt[MAXN];
static uint16_t touched[MAXN];

static int build_group_table(void) {
    static int q[MAXN];
    static int seen[MAXN];
    /* Verify connectivity first */
    memset(seen, 0, sizeof(int) * N);
    int head = 0, tail = 0;
    seen[0] = 1; q[tail++] = 0;
    while (head < tail) {
        int u = q[head++];
        for (int j = 0; j < DEG; j++) {
            int v = adj[u][j];
            if (v < 0 || v >= N) return 0;
            if (!seen[v]) { seen[v] = 1; q[tail++] = v; }
        }
    }
    if (tail != N) return 0;

    /* For each g in 0..N-1, compute L[g][u] = g * u by colored BFS */
    for (int g = 0; g < N; g++) {
        uint16_t *row = Lmat + (size_t)g * N;
        for (int u = 0; u < N; u++) row[u] = 0xFFFF;
        row[0] = (uint16_t)g;
        head = 0; tail = 0;
        q[tail++] = 0;
        while (head < tail) {
            int u = q[head++];
            int gu = row[u];
            for (int j = 0; j < DEG; j++) {
                int v = adj[u][j];
                int gv = adj[gu][j];
                if (row[v] == 0xFFFF) {
                    row[v] = (uint16_t)gv;
                    q[tail++] = v;
                } else if (row[v] != (uint16_t)gv) {
                    return 0; /* not a valid colored Cayley graph */
                }
            }
        }
        if (tail != N) return 0;
    }
    /* Compute inverses: inv_elm[u] is unique w with L[u][w] == 0 */
    for (int u = 0; u < N; u++) {
        uint16_t *row = Lmat + (size_t)u * N;
        int found = -1;
        for (int w = 0; w < N; w++) {
            if (row[w] == 0) { found = w; break; }
        }
        if (found < 0) return 0;
        inv_elm[u] = (uint16_t)found;
    }
    return 1;
}

static int cycle_has_sfe(const uint16_t *verts, int len) {
    if (2 * len - 1 > N) return 0;
    int nt = 0;
    for (int i = 0; i < len; i++) {
        uint16_t *row = Lmat + (size_t)verts[i] * N;
        for (int j = 0; j < len; j++) {
            uint16_t g = row[inv_elm[verts[j]]];
            if (diff_cnt[g] == 0) touched[nt++] = g;
            diff_cnt[g]++;
        }
    }
    int ok = 0;
    for (int i = 0; i < nt; i++) {
        if (diff_cnt[touched[i]] == 1) ok = 1;
        diff_cnt[touched[i]] = 0;
    }
    return ok;
}

/* Exhaustive DFS for SFE of length L (used for L = 4, 8, and bounded for 16/32) */
static long long dfs_nodes;
static long long dfs_limit;
static int sfe_found;

static void dfs_sfe(int u, int depth, int target) {
    if (sfe_found) return;
    if (dfs_limit > 0 && ++dfs_nodes > dfs_limit) return;
    if (depth == target - 1) {
        for (int j = 0; j < DEG; j++) {
            if (adj[u][j] == 0) {
                if (cycle_has_sfe(cyc, target)) {
                    sfe_found = 1;
                }
                return;
            }
        }
        return;
    }
    for (int j = 0; j < DEG; j++) {
        int v = adj[u][j];
        if (!vis[v]) {
            vis[v] = 1;
            cyc[depth + 1] = (uint16_t)v;
            dfs_sfe(v, depth + 1, target);
            vis[v] = 0;
            if (sfe_found) return;
        }
    }
}

/* Exact Meet-in-the-Middle for SFE at L = 16 (and L = 32) */
typedef struct {
    uint16_t end;
    uint16_t intern[15]; /* path vertices 1..half-1 in path order */
    uint16_t sorted[15]; /* sorted copy for fast disjoint check */
} PathRec;

#define MAX_PATHS 110000
static PathRec paths[MAX_PATHS];
static int num_paths;
static uint16_t cur_path[16];

static int cmp_pathrec(const void *a, const void *b) {
    return (int)((const PathRec *)a)->end - (int)((const PathRec *)b)->end;
}

static void insert_sort_u16(uint16_t *arr, int len) {
    for (int i = 1; i < len; i++) {
        uint16_t key = arr[i];
        int j = i - 1;
        while (j >= 0 && arr[j] > key) { arr[j + 1] = arr[j]; j--; }
        arr[j + 1] = key;
    }
}

static void gen_half_paths(int u, int depth, int half) {
    if (depth == half) {
        if (num_paths >= MAX_PATHS) return;
        PathRec *pr = &paths[num_paths++];
        pr->end = (uint16_t)u;
        for (int i = 0; i < half - 1; i++) {
            pr->intern[i] = cur_path[i];
            pr->sorted[i] = cur_path[i];
        }
        insert_sort_u16(pr->sorted, half - 1);
        return;
    }
    for (int j = 0; j < DEG; j++) {
        int v = adj[u][j];
        if (!vis[v]) {
            vis[v] = 1;
            if (depth < half - 1) cur_path[depth] = (uint16_t)v;
            gen_half_paths(v, depth + 1, half);
            vis[v] = 0;
        }
    }
}

static inline int disjoint_sorted(const uint16_t *a, const uint16_t *b, int len) {
    int i = 0, j = 0;
    while (i < len && j < len) {
        if (a[i] == b[j]) return 0;
        if (a[i] < b[j]) i++;
        else j++;
    }
    return 1;
}

static int find_sfe_mitm(int L) {
    if (2 * L - 1 > N) return 0;
    int half = L / 2;
    /* Quick DFS probe first for L >= 16 */
    memset(vis, 0, sizeof(int) * N);
    vis[0] = 1;
    cyc[0] = 0;
    dfs_nodes = 0;
    dfs_limit = (L == 16) ? 50000 : 200000;
    sfe_found = 0;
    dfs_sfe(0, 0, L);
    if (sfe_found) return 1;

    /* Exact MITM fallback */
    memset(vis, 0, sizeof(int) * N);
    vis[0] = 1;
    num_paths = 0;
    gen_half_paths(0, 0, half);
    qsort(paths, num_paths, sizeof(PathRec), cmp_pathrec);
    int ilen = half - 1;
    uint16_t vbuf[32];
    int i = 0;
    while (i < num_paths) {
        int j = i + 1;
        while (j < num_paths && paths[j].end == paths[i].end) j++;
        for (int a = i; a < j; a++) {
            for (int b = a + 1; b < j; b++) {
                if (disjoint_sorted(paths[a].sorted, paths[b].sorted, ilen)) {
                    vbuf[0] = 0;
                    for (int k = 0; k < ilen; k++) vbuf[1 + k] = paths[a].intern[k];
                    vbuf[half] = paths[a].end;
                    for (int k = 0; k < ilen; k++) vbuf[half + 1 + k] = paths[b].intern[k];
                    if (cycle_has_sfe(vbuf, L)) return 1;
                }
            }
        }
        i = j;
    }
    return 0;
}

static int find_sfe_any(void) {
    if (DEG < 2) return 0;
    /* L = 4 (exact DFS) */
    if (2 * 4 - 1 <= N) {
        memset(vis, 0, sizeof(int) * N);
        vis[0] = 1; cyc[0] = 0;
        dfs_nodes = 0; dfs_limit = 0; sfe_found = 0;
        dfs_sfe(0, 0, 4);
        if (sfe_found) return 4;
    }
    /* L = 8 (exact DFS) */
    if (2 * 8 - 1 <= N) {
        memset(vis, 0, sizeof(int) * N);
        vis[0] = 1; cyc[0] = 0;
        dfs_nodes = 0; dfs_limit = 0; sfe_found = 0;
        dfs_sfe(0, 0, 8);
        if (sfe_found) return 8;
    }
    /* L = 16 (exact MITM) */
    if (find_sfe_mitm(16)) return 16;
    /* L = 32 (exact MITM) */
    if (find_sfe_mitm(32)) return 32;
    /* L = 64, 128 (DFS probe) */
    for (int L = 64; 2 * L - 1 <= N && L <= 128; L *= 2) {
        memset(vis, 0, sizeof(int) * N);
        vis[0] = 1; cyc[0] = 0;
        dfs_nodes = 0; dfs_limit = 500000; sfe_found = 0;
        dfs_sfe(0, 0, L);
        if (sfe_found) return L;
    }
    return 0;
}

int main(void) {
    Lmat = (uint16_t *)malloc((size_t)MAXN * MAXN * sizeof(uint16_t));
    if (!Lmat) { fprintf(stderr, "OOM\n"); return 1; }

    char tag[64], gid[160], meta[256];
    long long total = 0, has_sfe = 0, no_sfe = 0;
    while (scanf("%63s", tag) == 1) {
        if (strcmp(tag, "END") == 0) break;
        if (strcmp(tag, "GRAPH") != 0) continue;
        if (scanf("%159s %d %d %255s", gid, &N, &DEG, meta) != 4) break;
        if (N > MAXN || DEG < 0 || DEG > 3) {
            fprintf(stderr, "ERROR: bad N=%d DEG=%d for %s\n", N, DEG, gid);
            return 2;
        }
        for (int u = 0; u < N; u++) {
            for (int j = 0; j < DEG; j++) {
                if (scanf("%d", &adj[u][j]) != 1) return 3;
            }
        }
        if (DEG == 0) {
            total++; no_sfe++;
            printf("SFE_RESULT %s N=%d DEG=%d %s SFE=0\n", gid, N, DEG, meta);
            continue;
        }
        if (!build_group_table()) {
            fprintf(stderr, "ERROR: build_group_table failed for %s\n", gid);
            return 4;
        }
        int sfe_len = find_sfe_any();
        total++;
        if (sfe_len > 0) has_sfe++;
        else no_sfe++;
        printf("SFE_RESULT %s N=%d DEG=%d %s SFE=%d\n", gid, N, DEG, meta, sfe_len);
    }
    printf("SFE_SUMMARY total=%lld has_sfe=%lld no_sfe=%lld\n", total, has_sfe, no_sfe);
    free(Lmat);
    return 0;
}
