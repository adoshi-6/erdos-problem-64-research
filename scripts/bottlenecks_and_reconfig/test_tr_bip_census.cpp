#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <algorithm>
#include <iomanip>

using namespace std;

int n;
int adj[32][3], deg[32];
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
                adj[i][deg[i]++] = j; adj[j][deg[j]++] = i;
                adj_mask[i] |= (1u << j); adj_mask[j] |= (1u << i);
            }
        }
    }
    return true;
}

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
                int y = __builtin_ctz(m); m &= m - 1;
                vis |= (1u << y); q[qt++] = y;
            }
        }
        if (__builtin_popcount(vis) != n) return false;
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
        int nxt = __builtin_ctz(m); m &= m - 1;
        if (nxt > start && has_cycle_len_dfs(start, nxt, depth + 1, target, vis | (1u << nxt), eu, ev))
            return true;
    }
    return false;
}

bool is_c4_c8_free_minus_edge(int eu, int ev) {
    for (int s = 0; s < n; ++s) if (has_cycle_len_dfs(s, s, 0, 4, (1u << s), eu, ev)) return false;
    for (int s = 0; s < n; ++s) if (has_cycle_len_dfs(s, s, 0, 8, (1u << s), eu, ev)) return false;
    return true;
}

int bfs_dist_minus_edge(int u, int v) {
    int d[32]; for (int i = 0; i < n; ++i) d[i] = -1;
    int q[32], qh = 0, qt = 0; d[u] = 0; q[qt++] = u;
    while (qh < qt) {
        int x = q[qh++];
        uint32_t m = adj_mask[x];
        if (x == u) m &= ~(1u << v);
        if (x == v) m &= ~(1u << u);
        while (m) {
            int y = __builtin_ctz(m); m &= m - 1;
            if (d[y] == -1) { d[y] = d[x] + 1; if (y == v) return d[y]; q[qt++] = y; }
        }
    }
    return -1;
}

uint32_t spec_mask;
int target_v, forbid_u, forbid_v;
void dfs_paths(int cur, int len, uint32_t vis) {
    uint32_t m = adj_mask[cur];
    if (cur == forbid_u) m &= ~(1u << forbid_v);
    if (cur == forbid_v) m &= ~(1u << forbid_u);
    if (m & (1u << target_v)) spec_mask |= (1u << (len + 1));
    m &= ~(vis | (1u << target_v));
    while (m) { int nxt = __builtin_ctz(m); m &= m - 1; dfs_paths(nxt, len + 1, vis | (1u << nxt)); }
}

int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string line;
    long long graphs = 0, valid = 0, viol_tr = 0, viol_dist = 0;
    int min_slack = 1e9, max_dist = 0;
    double min_ratio = 1e9;
    string worst_info;

    while (getline(cin, line)) {
        if (line.empty() || !parse_g6(line)) continue;
        graphs++;
        for (int u = 0; u < n; ++u) {
            for (int idx = 0; idx < deg[u]; ++idx) {
                int v = adj[u][idx];
                if (u >= v) continue;
                if (!is_c4_c8_free_minus_edge(u, v)) continue;
                if (!is_2conn_minus_edge(u, v)) continue;
                valid++;
                int dist = bfs_dist_minus_edge(u, v);
                if (dist > max_dist) max_dist = dist;

                spec_mask = 0; target_v = v; forbid_u = u; forbid_v = v;
                dfs_paths(u, 0, (1u << u));

                int L = 31 - __builtin_clz(spec_mask);
                int a = L;
                while (a - 2 >= 1 && (spec_mask & (1u << (a - 2)))) a -= 2;
                int sl = L - 2 * a;
                double rat = (double)L / a;
                if (sl <= 0) viol_tr++;
                if (dist > (L - 1) / 2 - 2) viol_dist++;
                if (sl < min_slack || (sl == min_slack && rat < min_ratio)) {
                    min_slack = sl; min_ratio = rat;
                    string sp;
                    for (int x = 1; x <= L; x += 2) if (spec_mask & (1u << x)) { if (!sp.empty()) sp += ","; sp += to_string(x); }
                    worst_info = "g6=" + line + " uv=(" + to_string(u) + "," + to_string(v) + ") dist=" + to_string(dist)
                               + " [" + to_string(a) + "," + to_string(L) + "] slack=" + to_string(sl)
                               + " ratio=" + to_string(rat) + " spec={" + sp + "}";
                }
            }
        }
    }
    cout << "n=" << n << " graphs=" << graphs << " valid_bip_gadgets=" << valid
         << " viol_TR=" << viol_tr << " viol_dist=" << viol_dist
         << " max_dist=" << max_dist << " min_slack=" << (valid ? min_slack : 0);
    if (valid) cout << " | worst: " << worst_info;
    cout << "\n";
    return 0;
}
