#include "gtools.h"
static int adj[64][3], deg[64];
static int dfs(int v, int depth, unsigned long long vis, int root) {
    for (int i = 0; i < deg[v]; i++) {
        int w = adj[v][i];
        if (depth == 7) {
            if (w == root) return 1;
            continue;
        }
        if (w == root || (vis & (1ULL << w))) continue;
        if (dfs(w, depth + 1, vis | (1ULL << w), root)) return 1;
    }
    return 0;
}
int c8prune(graph *g, int n, int maxn) {
    int root = n - 1;
    setword w;
    int j;
    for (int i = 0; i < n; i++) {
        deg[i] = 0;
        w = g[i];
        while (w) {
            j = FIRSTBITNZ(w);
            w ^= bit[j];
            if (deg[i] < 3) adj[i][deg[i]++] = j;
        }
    }
    if (deg[root] < 2) return 0;
    return dfs(root, 0, 1ULL << root, root);
}
