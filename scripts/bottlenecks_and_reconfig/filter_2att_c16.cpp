#include <iostream>
#include <vector>
#include <string>
#include <cstdint>

using namespace std;

// Exact C++ filter for geng_c8 -c -d2 -D3 -f n e:e (e = (3n-2)/2):
// Checks: (1) exactly 2 degree-2 vertices u, v with uv not an edge, (2) 2-connected,
// (3) non-bipartite, (4) exact C_16-freeness via bitmask meet-in-the-middle!

int n;
uint32_t adj_mask[32];
int deg[32];

bool parse_g6(const string& s) {
    if (s.empty()) return false;
    int pos = 0;
    n = s[pos++] - 63;
    if (n > 32) return false;
    for (int i = 0; i < n; ++i) { adj_mask[i] = 0; deg[i] = 0; }
    int b = 0, cur = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i) {
            if (b == 0) { cur = s[pos++] - 63; b = 6; }
            b--;
            if ((cur >> b) & 1) {
                adj_mask[i] |= (1u << j); adj_mask[j] |= (1u << i);
                deg[i]++; deg[j]++;
            }
        }
    return true;
}

bool is_2conn() {
    for (int skip = 0; skip < n; ++skip) {
        int st = (skip == 0) ? 1 : 0;
        uint32_t vis = (1u << st) | (1u << skip);
        int q[32], h = 0, t = 0; q[t++] = st;
        while (h < t) {
            int u = q[h++];
            uint32_t m = adj_mask[u] & ~vis;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; vis |= (1u << v); q[t++] = v; }
        }
        if (__builtin_popcount(vis) != n) return false;
    }
    return true;
}

bool is_bipartite() {
    int col[32]; for (int i = 0; i < n; ++i) col[i] = -1;
    int q[32], h = 0, t = 0; col[0] = 0; q[t++] = 0;
    while (h < t) {
        int u = q[h++];
        uint32_t m = adj_mask[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (col[v] == -1) { col[v] = 1 - col[u]; q[t++] = v; }
            else if (col[v] == col[u]) return false;
        }
    }
    return true;
}

// Meet-in-the-middle exact C_16 check (half = 8)
vector<uint32_t> half_paths[32];
void dfs_half8(int root, int u, int d, uint32_t vis) {
    if (d == 8) {
        half_paths[u].push_back(vis);
        return;
    }
    uint32_t m = adj_mask[u] & ~vis;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        if (v > root) dfs_half8(root, v, d + 1, vis | (1u << v));
    }
}

bool has_c16() {
    if (n < 16) return false;
    for (int s = 0; s <= n - 16; ++s) {
        for (int i = s + 1; i < n; ++i) half_paths[i].clear();
        dfs_half8(s, s, 0, 1u << s);
        for (int e = s + 1; e < n; ++e) {
            const auto &vec = half_paths[e];
            size_t sz = vec.size();
            if (sz < 2) continue;
            uint32_t shared = (1u << s) | (1u << e);
            for (size_t i = 0; i < sz; ++i) {
                uint32_t m1 = vec[i];
                for (size_t j = i + 1; j < sz; ++j) {
                    if ((m1 & vec[j]) == shared) return true;
                }
            }
        }
    }
    return false;
}

int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string line;
    long long raw = 0, valid_2att = 0, c16_free = 0;
    while (getline(cin, line)) {
        if (line.empty() || !parse_g6(line)) continue;
        raw++;
        int t[4], tc = 0;
        for (int i = 0; i < n; ++i) if (deg[i] == 2) { if (tc < 4) t[tc] = i; tc++; }
        if (tc != 2) continue;
        // Note: allow uv in E or not? For 2-attachment gadget, uv not in E(H) (Wait: geng -d2 -D3 e=(3n-2)/2 can have uv in E(H) or not; check both!)
        bool uv_edge = (adj_mask[t[0]] & (1u << t[1])) != 0;
        if (uv_edge) continue;
        if (!is_2conn()) continue;
        if (is_bipartite()) continue;
        valid_2att++;
        if (!has_c16()) {
            c16_free++;
            cout << "SURVIVOR_C16_FREE n=" << n << " g6=" << line << "\n" << flush;
        }
    }
    cout << "SUMMARY n=" << n << " raw=" << raw << " valid_2conn_nonbip_2att=" << valid_2att << " c16_free=" << c16_free << "\n";
    return 0;
}
