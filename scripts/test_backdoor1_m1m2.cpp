#include <bits/stdc++.h>
using namespace std;

// Fast Backdoor 1 stress-tester:
// Tests BOTH:
//   (1) Weak Backdoor 1: exists M1, M2 perfect matchings such that M1 xor M2 contains C_{2^k} (k >= 2)
//   (2) Strong Backdoor 1: for EVERY perfect matching M1, exists M2 such that M1 xor M2 contains C_{2^k}
// Note: an M1-alternating cycle of length 2^k exists iff there is a simple cycle C of length 2^k
// alternating between M1 and E \ M1! We don't even need to enumerate all pairs (M1, M2) —
// for a fixed perfect matching M1, we just DFS M1-alternating cycles of length 4, 8, 16, 32!
// (Wait: an M1-alternating cycle C IS a component of M1 xor M2 where M2 = M1 xor C, which IS a valid perfect matching!)

bool is_connected(int n, const uint32_t nbr[32], uint32_t banned) {
    uint32_t allowed = ((1u << n) - 1u) & ~banned;
    if (!allowed) return true;
    uint32_t start = allowed & -allowed;
    uint32_t vis = start, q = start;
    while (q) {
        uint32_t lsb = q & -q; q ^= lsb;
        int u = __builtin_ctz(lsb);
        uint32_t nxt = nbr[u] & allowed & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == allowed;
}

bool is_3_connected(int n, const uint32_t nbr[32]) {
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!is_connected(n, nbr, (1u << i) | (1u << j)))
                return false;
    return true;
}

bool parse_g6(const string &s, int &n, uint32_t nbr[32]) {
    if (s.empty() || s[0] == 126) return false;
    n = s[0] - 63;
    if (n > 32) return false;
    fill(nbr, nbr + n, 0);
    int idx = 1, bit = 0, val = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit == 0) {
                if (idx >= (int)s.size()) return false;
                val = s[idx++] - 63; bit = 6;
            }
            --bit;
            if ((val >> bit) & 1) {
                nbr[i] |= (1u << j);
                nbr[j] |= (1u << i);
            }
        }
    }
    return true;
}

// Check if a fixed perfect matching mate[0..n-1] admits ANY M-alternating simple cycle of length 2^k (k >= 2).
// In an M-alternating cycle: start at s, take M-edge to mate[s], then non-M edge to w, then M-edge to mate[w], etc.
// Notice: each step adds TWO vertices (u -> mate[u]) -> length grows by 2 per contracted vertex!
// So a cycle of length 2^k in G is a cycle of length 2^(k-1) in the contracted 4-regular multigraph G/M
// (taking ONLY opposite-endpoint transitions: enter at u, leave from mate[u])!
bool has_alt_pow2_cycle(int n, const uint32_t nbr[32], const int mate[32]) {
    for (int target_pairs : {2, 4, 8, 16}) { // cycle lengths 4, 8, 16, 32
        if (2 * target_pairs > n) break;
        for (int s = 0; s < n; ++s) {
            if (mate[s] < s) continue; // canonicalize starting M-edge by smaller endpoint
            // Start: edge s -> mate[s], now at curr = mate[s], visited pair-mask
            uint32_t vis0 = (1u << s) | (1u << mate[s]);
            function<bool(int, uint32_t, int)> dfs = [&](int curr, uint32_t vis, int pairs) -> bool {
                if (pairs == target_pairs) {
                    // Need non-M edge from curr back to s!
                    return ((nbr[curr] >> s) & 1) && (curr != mate[s]);
                }
                // Try all non-M neighbors w of curr with w > s (or mate[w] > s) to break symmetry
                uint32_t m = nbr[curr] & ~vis;
                while (m) {
                    uint32_t lsb = m & -m; m ^= lsb;
                    int w = __builtin_ctz(lsb);
                    int mw = mate[w];
                    if (min(w, mw) < s) continue; // canonical start edge
                    if (dfs(mw, vis | (1u << w) | (1u << mw), pairs + 1))
                        return true;
                }
                return false;
            };
            if (dfs(mate[s], vis0, 1)) return true;
        }
    }
    return false;
}

// Count cycles and check if all cycles in G \ M are even
pair<int, bool> analyze_2factor(int n, const uint32_t nbr[32], const int mate[32]) {
    bool vis[32] = {false};
    int cycs = 0;
    bool all_even = true;
    for (int s = 0; s < n; ++s) {
        if (vis[s]) continue;
        ++cycs;
        int cnt = 0, u = s, prev = -1;
        while (true) {
            vis[u] = true; ++cnt;
            int nxt = -1;
            uint32_t m = nbr[u];
            while (m) {
                int w = __builtin_ctz(m); m &= m - 1;
                if (w != mate[u] && w != prev) { nxt = w; break; }
            }
            if (nxt == -1 || nxt == s) break;
            prev = u; u = nxt;
        }
        if (cnt & 1) all_even = false;
    }
    return {cycs, all_even};
}

// Enumerate all perfect matchings (up to max_pm) and check weak & strong Backdoor 1 + canonical subclasses
void check_graph_backdoor1(const string &name, int n, const uint32_t nbr[32], int max_pm,
                           long long &fail_weak, long long &fail_strong,
                           long long &fail_ham, long long &fail_odd2f, bool verbose) {
    int mate[32];
    fill(mate, mate + n, -1);
    int pm_cnt = 0, pm_hits = 0, pm_fails = 0;
    int ham_fails = 0, odd2f_fails = 0;
    function<void(uint32_t)> enum_pm = [&](uint32_t used) {
        if (pm_cnt >= max_pm) return;
        uint32_t rem = ((1u << n) - 1u) ^ used;
        if (!rem) {
            ++pm_cnt;
            if (has_alt_pow2_cycle(n, nbr, mate)) {
                ++pm_hits;
            } else {
                ++pm_fails;
                auto [cycs, all_even] = analyze_2factor(n, nbr, mate);
                if (cycs == 1) ++ham_fails;
                if (!all_even) ++odd2f_fails;
            }
            return;
        }
        int u = __builtin_ctz(rem);
        uint32_t m = nbr[u] & rem;
        while (m) {
            uint32_t lsb = m & -m; m ^= lsb;
            int v = __builtin_ctz(lsb);
            mate[u] = v; mate[v] = u;
            enum_pm(used | (1u << u) | (1u << v));
            mate[u] = -1; mate[v] = -1;
            if (pm_cnt >= max_pm) return;
        }
    };
    enum_pm(0);
    if (pm_hits == 0) ++fail_weak;
    if (pm_fails > 0) ++fail_strong;
    if (ham_fails > 0) ++fail_ham;
    if (odd2f_fails > 0) ++fail_odd2f;
    if (verbose || pm_hits == 0) {
        cout << "  " << name << " (n=" << n << "): PMs=" << pm_cnt
             << " hits=" << pm_hits << " fails=" << pm_fails
             << " ham_fails=" << ham_fails << " odd2f_fails=" << odd2f_fails << endl;
    }
}

int main(int argc, char** argv) {
    ifstream fin(argv[1]);
    string line;
    long long g_cnt = 0, g3_cnt = 0, fw = 0, fs = 0, fh = 0, fo = 0;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        int n; uint32_t nbr[32];
        if (!parse_g6(line, n, nbr)) continue;
        ++g_cnt;
        if (!is_3_connected(n, nbr)) continue;
        ++g3_cnt;
        check_graph_backdoor1(line, n, nbr, 1000, fw, fs, fh, fo, false);
    }
    cout << "SUMMARY (" << argv[1] << "): graphs=" << g_cnt << " 3conn=" << g3_cnt
         << " fail_weak=" << fw << " fail_strong=" << fs
         << " fail_ham_complement=" << fh << " fail_odd_2factor=" << fo << endl;
    return 0;
}
