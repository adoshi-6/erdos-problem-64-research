#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <algorithm>
#include <iomanip>

using namespace std;

int n;
int adj[32][3];
int deg[32];
uint32_t adj_mask[32];

bool parse_g6(const string& s) {
    if (s.empty()) return false;
    int pos = 0;
    n = s[pos++] - 63;
    if (n > 32) return false;
    for (int i = 0; i < n; ++i) { deg[i] = 0; adj_mask[i] = 0; }
    int bit_idx = 0, cur = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_idx == 0) { cur = s[pos++] - 63; bit_idx = 6; }
            bit_idx--;
            if ((cur >> bit_idx) & 1) {
                adj[i][deg[i]++] = j;
                adj[j][deg[j]++] = i;
                adj_mask[i] |= (1u << j);
                adj_mask[j] |= (1u << i);
            }
        }
    }
    return true;
}

// Check if H = K - (u,v) is 2-connected (no cut vertex)
bool is_2conn_minus_edge(int u, int v) {
    for (int skip = 0; skip < n; ++skip) {
        int start = (skip == 0) ? 1 : 0;
        uint32_t vis = (1u << start) | (1u << skip);
        int q[32], qh = 0, qt = 0;
        q[qt++] = start;
        while (qh < qt) {
            int x = q[qh++];
            uint32_t m = adj_mask[x];
            if (x == u) m &= ~(1u << v);
            if (x == v) m &= ~(1u << u);
            m &= ~vis;
            while (m) {
                int y = __builtin_ctz(m);
                m &= m - 1;
                vis |= (1u << y);
                q[qt++] = y;
            }
        }
        if (__builtin_popcount(vis) != n) return false;
    }
    return true;
}

bool is_bipartite_minus_edge(int u, int v) {
    int col[32];
    for (int i = 0; i < n; ++i) col[i] = -1;
    int q[32], qh = 0, qt = 0;
    col[0] = 0; q[qt++] = 0;
    while (qh < qt) {
        int x = q[qh++];
        uint32_t m = adj_mask[x];
        if (x == u) m &= ~(1u << v);
        if (x == v) m &= ~(1u << u);
        while (m) {
            int y = __builtin_ctz(m);
            m &= m - 1;
            if (col[y] == -1) { col[y] = 1 - col[x]; q[qt++] = y; }
            else if (col[y] == col[x]) return false;
        }
    }
    return true;
}

bool has_cycle_len_dfs(int start, int cur, int depth, int target, uint32_t vis, int eu, int ev) {
    if (depth == target - 1) {
        uint32_t m = adj_mask[cur];
        if (cur == eu) m &= ~(1u << ev);
        if (cur == ev) m &= ~(1u << eu);
        return (m & (1u << start)) != 0;
    }
    uint32_t m = adj_mask[cur];
    if (cur == eu) m &= ~(1u << ev);
    if (cur == ev) m &= ~(1u << eu);
    m &= ~vis;
    while (m) {
        int nxt = __builtin_ctz(m);
        m &= m - 1;
        if (nxt > start) {
            if (has_cycle_len_dfs(start, nxt, depth + 1, target, vis | (1u << nxt), eu, ev))
                return true;
        }
    }
    return false;
}

bool is_c4_c8_free_minus_edge(int eu, int ev) {
    for (int s = 0; s < n; ++s) {
        if (has_cycle_len_dfs(s, s, 0, 4, (1u << s), eu, ev)) return false;
    }
    for (int s = 0; s < n; ++s) {
        if (has_cycle_len_dfs(s, s, 0, 8, (1u << s), eu, ev)) return false;
    }
    return true;
}

uint32_t spec_mask;
int target_v, forbid_u, forbid_v;

void dfs_paths(int cur, int len, uint32_t vis) {
    uint32_t m = adj_mask[cur];
    if (cur == forbid_u) m &= ~(1u << forbid_v);
    if (cur == forbid_v) m &= ~(1u << forbid_u);
    if (m & (1u << target_v)) {
        spec_mask |= (1u << (len + 1));
    }
    m &= ~(vis | (1u << target_v));
    while (m) {
        int nxt = __builtin_ctz(m);
        m &= m - 1;
        dfs_paths(nxt, len + 1, vis | (1u << nxt));
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    long long total_graphs = 0, tested_gadgets = 0;
    long long fail_half = 0, fail_third = 0, fail_top2 = 0;
    double max_cstar = 0.0;
    string worst_g6;
    int worst_u = -1, worst_v = -1, worst_L = 0, worst_miss = 0;
    uint32_t worst_spec = 0;

    while (getline(cin, line)) {
        if (line.empty()) continue;
        if (!parse_g6(line)) continue;
        total_graphs++;

        // Quick pre-filter: if K itself has > 2 edge-disjoint C4s, removing 1 edge can't kill all C4s
        // Even faster: just test each edge (u, v) with u < v
        for (int u = 0; u < n; ++u) {
            for (int idx = 0; idx < deg[u]; ++idx) {
                int v = adj[u][idx];
                if (u >= v) continue;
                if (!is_c4_c8_free_minus_edge(u, v)) continue;
                if (is_bipartite_minus_edge(u, v)) continue;
                if (!is_2conn_minus_edge(u, v)) continue;

                tested_gadgets++;
                spec_mask = 0;
                target_v = v; forbid_u = u; forbid_v = v;
                dfs_paths(u, 0, (1u << u));

                int L = 31 - __builtin_clz(spec_mask);
                int max_miss_same = -1;
                for (int x = L - 2; x >= 1; x -= 2) {
                    if (!(spec_mask & (1u << x))) {
                        max_miss_same = x;
                        break;
                    }
                }
                if (max_miss_same == L - 2) fail_top2++;
                double cstar = (max_miss_same > 0) ? (double)max_miss_same / (double)L : 0.0;
                if (cstar >= 0.5) fail_half++;
                if (cstar >= 1.0 / 3.0) fail_third++;
                if (cstar > max_cstar) {
                    max_cstar = cstar;
                    worst_g6 = line;
                    worst_u = u; worst_v = v;
                    worst_L = L; worst_miss = max_miss_same;
                    worst_spec = spec_mask;
                }
            }
        }
    }

    cout << "n=" << n << " graphs=" << total_graphs
         << " valid_gadgets=" << tested_gadgets
         << " fail_L-2=" << fail_top2
         << " fail_c>=0.5=" << fail_half
         << " fail_c>=1/3=" << fail_third
         << " max_cstar=" << fixed << setprecision(4) << max_cstar;
    if (worst_L > 0) {
        cout << " (worst: miss=" << worst_miss << "/L=" << worst_L
             << " g6=" << worst_g6 << " uv=(" << worst_u << "," << worst_v << ") spec={";
        bool first = true;
        for (int i = 1; i <= worst_L; ++i) {
            if (worst_spec & (1u << i)) {
                if (!first) cout << ",";
                cout << i; first = false;
            }
        }
        cout << "})";
    }
    cout << "\n";
    return 0;
}
