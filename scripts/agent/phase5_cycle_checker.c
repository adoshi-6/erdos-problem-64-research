#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 4096

static int adj[MAXN][3];
static int vis[MAXN];
static int N;

/* BFS connectivity check */
static int check_graph(void) {
    for (int u = 0; u < N; u++) {
        for (int j = 0; j < 3; j++) {
            int v = adj[u][j];
            if (v < 0 || v >= N || v == u) return 0;
            /* check distinct neighbors */
            for (int k = j + 1; k < 3; k++) {
                if (adj[u][k] == v) return 0;
            }
            /* check symmetry */
            int ok = 0;
            for (int k = 0; k < 3; k++) {
                if (adj[v][k] == u) ok = 1;
            }
            if (!ok) return 0;
        }
    }
    static int q[MAXN];
    memset(vis, 0, sizeof(int) * N);
    int head = 0, tail = 0;
    vis[0] = 1;
    q[tail++] = 0;
    while (head < tail) {
        int u = q[head++];
        for (int j = 0; j < 3; j++) {
            int v = adj[u][j];
            if (!vis[v]) {
                vis[v] = 1;
                q[tail++] = v;
            }
        }
    }
    return tail == N;
}

/* Exact DFS for short cycles (L = 4, 8) starting at 0 */
static int dfs_short(int u, int depth, int target) {
    if (depth == target - 1) {
        for (int j = 0; j < 3; j++) {
            if (adj[u][j] == 0) return 1;
        }
        return 0;
    }
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (!vis[v]) {
            vis[v] = 1;
            if (dfs_short(v, depth + 1, target)) {
                vis[v] = 0;
                return 1;
            }
            vis[v] = 0;
        }
    }
    return 0;
}

static int has_cycle_short(int L) {
    if (L > N) return 0;
    memset(vis, 0, sizeof(int) * N);
    vis[0] = 1;
    /* Break symmetry by only starting with adj[0][0] or adj[0][1]? No, vertex-transitive but not edge-transitive! Try all 3. */
    return dfs_short(0, 0, L);
}

/* Bounded DFS probe for fast positive hit on L=32 (or larger) */
static long long probe_nodes;
static int dfs_probe(int u, int depth, int target, long long limit) {
    if (++probe_nodes > limit) return 0;
    if (depth == target - 1) {
        for (int j = 0; j < 3; j++) {
            if (adj[u][j] == 0) return 1;
        }
        return 0;
    }
    for (int j = 0; j < 3; j++) {
        int v = adj[u][j];
        if (!vis[v]) {
            vis[v] = 1;
            if (dfs_probe(v, depth + 1, target, limit)) {
                vis[v] = 0;
                return 1;
            }
            vis[v] = 0;
        }
    }
    return 0;
}

/* Exact Meet-in-the-Middle for L=16 (half=8) and L=32 (half=16) */
typedef struct {
    uint16_t end;
    uint16_t intern[15]; /* sorted internal vertices (len = half - 1) */
} PathRec;

#define MAX_PATHS 110000
static PathRec paths[MAX_PATHS];
static int num_paths;
static uint16_t cur_path[16];

static int cmp_pathrec(const void *a, const void *b) {
    const PathRec *pa = (const PathRec *)a;
    const PathRec *pb = (const PathRec *)b;
    return (int)pa->end - (int)pb->end;
}

static void insert_sort_u16(uint16_t *arr, int len) {
    for (int i = 1; i < len; i++) {
        uint16_t key = arr[i];
        int j = i - 1;
        while (j >= 0 && arr[j] > key) {
            arr[j + 1] = arr[j];
            j--;
        }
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
        }
        insert_sort_u16(pr->intern, half - 1);
        return;
    }
    for (int j = 0; j < 3; j++) {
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

static int has_cycle_mitm(int L) {
    if (L > N) return 0;
    int half = L / 2;
    /* For L=32, try quick DFS probe first (instant if C32 exists) */
    if (L == 32) {
        memset(vis, 0, sizeof(int) * N);
        vis[0] = 1;
        probe_nodes = 0;
        if (dfs_probe(0, 0, 32, 100000)) return 1;
    }
    memset(vis, 0, sizeof(int) * N);
    vis[0] = 1;
    num_paths = 0;
    gen_half_paths(0, 0, half);
    qsort(paths, num_paths, sizeof(PathRec), cmp_pathrec);
    int ilen = half - 1;
    int i = 0;
    while (i < num_paths) {
        int j = i + 1;
        while (j < num_paths && paths[j].end == paths[i].end) j++;
        for (int a = i; a < j; a++) {
            for (int b = a + 1; b < j; b++) {
                if (disjoint_sorted(paths[a].intern, paths[b].intern, ilen)) {
                    return 1;
                }
            }
        }
        i = j;
    }
    return 0;
}

int main(void) {
    char tag[64], gid[128], gtype[32], gdesc[256];
    long long total = 0, cnt4 = 0, cnt8 = 0, cnt16 = 0, cnt32 = 0;
    long long no4816 = 0, no481632 = 0;

    while (scanf("%63s", tag) == 1) {
        if (strcmp(tag, "END") == 0) break;
        if (strcmp(tag, "GRAPH") != 0) continue;
        if (scanf("%127s %d %31s %255s", gid, &N, gtype, gdesc) != 4) break;
        if (N > MAXN) {
            fprintf(stderr, "ERROR: N=%d exceeds MAXN=%d\n", N, MAXN);
            return 2;
        }
        for (int u = 0; u < N; u++) {
            if (scanf("%d %d %d", &adj[u][0], &adj[u][1], &adj[u][2]) != 3) {
                fprintf(stderr, "ERROR: truncated adj for %s\n", gid);
                return 3;
            }
        }
        if (!check_graph()) {
            fprintf(stderr, "ERROR: invalid/disconnected 3-regular graph %s\n", gid);
            return 4;
        }
        int c4 = has_cycle_short(4);
        int c8 = has_cycle_short(8);
        int c16 = has_cycle_mitm(16);
        int c32 = has_cycle_mitm(32);
        total++;
        cnt4 += c4; cnt8 += c8; cnt16 += c16; cnt32 += c32;
        if (!c4 && !c8 && !c16) {
            no4816++;
            printf("ALERT_NO_C4_C8_C16 %s N=%d %s %s C4=%d C8=%d C16=%d C32=%d\n",
                   gid, N, gtype, gdesc, c4, c8, c16, c32);
            fflush(stdout);
        }
        if (!c4 && !c8 && !c16 && !c32) {
            no481632++;
            printf("COUNTEREXAMPLE_CANDIDATE %s N=%d %s %s\n", gid, N, gtype, gdesc);
            for (int L = 64; L <= N; L *= 2) {
                memset(vis, 0, sizeof(int) * N);
                vis[0] = 1;
                probe_nodes = 0;
                int hit = dfs_probe(0, 0, L, 2000000);
                printf("  PROBE_C%d=%d\n", L, hit);
            }
            fflush(stdout);
        }
        printf("RESULT %s N=%d %s %s C4=%d C8=%d C16=%d C32=%d\n",
               gid, N, gtype, gdesc, c4, c8, c16, c32);
    }
    printf("SUMMARY total=%lld C4=%lld C8=%lld C16=%lld C32=%lld no_4_8_16=%lld no_4_8_16_32=%lld\n",
           total, cnt4, cnt8, cnt16, cnt32, no4816, no481632);
    return 0;
}
