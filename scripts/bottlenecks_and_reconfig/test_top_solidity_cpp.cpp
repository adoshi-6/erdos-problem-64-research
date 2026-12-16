#include <bits/stdc++.h>
using namespace std;

// Fast exact u-v simple path spectrum for n <= 32 using bitmask DFS + reachability pruning
struct Graph {
    int n;
    uint32_t nbr[32];
    vector<int> adj[32];
};

bool is_connected(int n, const uint32_t nbr[32], uint32_t banned) {
    uint32_t allowed = ((1u << n) - 1u) & ~banned;
    if (!allowed) return true;
    uint32_t start = allowed & -allowed;
    uint32_t vis = start, q = start;
    while (q) {
        uint32_t lsb = q & -q;
        q ^= lsb;
        int u = __builtin_ctz(lsb);
        uint32_t nxt = nbr[u] & allowed & ~vis;
        vis |= nxt;
        q |= nxt;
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

bool is_bipartite(int n, const uint32_t nbr[32]) {
    int col[32];
    fill(col, col + n, -1);
    for (int s = 0; s < n; ++s) {
        if (col[s] != -1) continue;
        col[s] = 0;
        queue<int> q;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t m = nbr[u];
            while (m) {
                int w = __builtin_ctz(m);
                m &= m - 1;
                if (col[w] == -1) { col[w] = 1 - col[u]; q.push(w); }
                else if (col[w] == col[u]) return false;
            }
        }
    }
    return true;
}

bool has_c4(int n, const uint32_t nbr[32]) {
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (__builtin_popcount(nbr[i] & nbr[j]) >= 2)
                return true;
    return false;
}

bool has_c8(int n, const uint32_t nbr[32]) {
    for (int s = 0; s < n; ++s) {
        uint32_t allowed = ~((1u << s) - 1u);
        function<bool(int, uint32_t, int)> dfs = [&](int u, uint32_t vis, int len) -> bool {
            if (len == 7) return (nbr[u] >> s) & 1;
            uint32_t m = nbr[u] & allowed & ~vis;
            while (m) {
                uint32_t lsb = m & -m;
                if (dfs(__builtin_ctz(lsb), vis | lsb, len + 1)) return true;
                m ^= lsb;
            }
            return false;
        };
        if (dfs(s, 1u << s, 0)) return true;
    }
    return false;
}

// Compute bitmask of all u-v simple path lengths in G - uv.
// Also optionally compute max length through each vertex w (for bipartite+triangle hostile check).
uint32_t uv_spectrum(int n, const uint32_t nbr_in[32], int u, int v, bool track_max_per_v = false, int max_through[32] = nullptr) {
    uint32_t nbr[32];
    for (int i = 0; i < n; ++i) nbr[i] = nbr_in[i];
    nbr[u] &= ~(1u << v);
    nbr[v] &= ~(1u << u);

    uint32_t full = (n == 32) ? ~0u : ((1u << n) - 1u);
    uint32_t v_bit = 1u << v;
    uint32_t spec = 0;
    if (track_max_per_v && max_through) fill(max_through, max_through + n, -1);

    // Iterative or recursive DFS with reachability pruning
    function<void(int, uint32_t, int)> dfs = [&](int curr, uint32_t vis, int len) {
        if (nbr[curr] & v_bit) {
            int L = len + 1;
            spec |= (1u << L);
            if (track_max_per_v && max_through) {
                uint32_t m = vis | v_bit;
                while (m) {
                    int w = __builtin_ctz(m);
                    m &= m - 1;
                    if (L > max_through[w]) max_through[w] = L;
                }
            }
        }
        uint32_t unvis = full ^ vis;
        if (!(nbr[v] & (unvis | (1u << curr)))) return;
        // Quick reachability BFS from v when remaining >= 6 and len >= 4
        if (len >= 6 && __builtin_popcount(unvis) >= 6) {
            uint32_t reach = v_bit, q = v_bit;
            uint32_t allow = unvis | (1u << curr);
            while (q) {
                int x = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = nbr[x] & allow & ~reach;
                reach |= nxt;
                q |= nxt;
            }
            if (!(reach & (1u << curr))) return;
            // Also if all achievable lengths from curr are already in spec (not tracking per-vertex):
            if (!track_max_per_v) {
                int max_rem = __builtin_popcount(reach) - 1;
                uint32_t possible_mask = 0;
                for (int d = 1; d <= max_rem; ++d) possible_mask |= (1u << (len + d));
                if ((possible_mask & ~spec) == 0) return;
            }
        }
        uint32_t m = nbr[curr] & unvis & ~v_bit;
        while (m) {
            uint32_t lsb = m & -m;
            int nxt = __builtin_ctz(lsb);
            dfs(nxt, vis | lsb, len + 1);
            m ^= lsb;
        }
    };
    dfs(u, 1u << u, 0);
    return spec;
}

bool parse_g6(const string &s, int &n, uint32_t nbr[32]) {
    if (s.empty()) return false;
    int idx = 0;
    if (s[0] == 126) return false; // only n <= 62
    n = s[0] - 63;
    if (n > 32) return false;
    fill(nbr, nbr + n, 0);
    idx = 1;
    int bit = 0, val = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit == 0) {
                if (idx >= (int)s.size()) return false;
                val = s[idx++] - 63;
                bit = 6;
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

void print_spec(uint32_t spec) {
    cout << "[";
    bool first = true;
    for (int i = 0; i < 32; ++i) {
        if ((spec >> i) & 1) {
            if (!first) cout << ",";
            cout << i;
            first = false;
        }
    }
    cout << "]";
}

void test_coxeter() {
    int n = 28;
    uint32_t nbr[32] = {0};
    auto add = [&](int x, int y) { nbr[x] |= (1u << y); nbr[y] |= (1u << x); };
    for (int i = 0; i < 7; ++i) {
        add(i, (i + 1) % 7);
        add(7 + i, 7 + (i + 2) % 7);
        add(14 + i, 14 + (i + 3) % 7);
        add(21 + i, i);
        add(21 + i, 7 + i);
        add(21 + i, 14 + i);
    }
    cout << "=== Coxeter (n=28, 3-conn=" << is_3_connected(n, nbr)
         << ", bip=" << is_bipartite(n, nbr)
         << ", has_C4=" << has_c4(n, nbr) << ") ===" << endl;
    // Edge-transitive? Coxeter is arc-transitive (symmetric)! Check two edges just to be sure.
    vector<pair<int,int>> es = {{0, 1}, {0, 21}};
    for (auto [u, v] : es) {
        uint32_t spec = uv_spectrum(n, nbr, u, v);
        int L = 31 - __builtin_clz(spec);
        bool top3 = ((spec >> L) & 1) && ((spec >> (L - 1)) & 1) && ((spec >> (L - 2)) & 1);
        bool top2 = ((spec >> (L - 2)) & 1);
        cout << "  e=(" << u << "," << v << "): L=" << L << " top3=" << top3 << " L-2=" << top2 << " spec=";
        print_spec(spec);
        cout << endl;
    }
}

void test_flower_j7() {
    int k = 7, n = 28;
    uint32_t nbr[32] = {0};
    auto add = [&](int x, int y) { nbr[x] |= (1u << y); nbr[y] |= (1u << x); };
    for (int i = 0; i < k; ++i) {
        int a = 4*i, b = 4*i+1, c = 4*i+2, d = 4*i+3;
        add(a, b); add(a, c); add(a, d);
        int ni = (i + 1) % k;
        int nb = 4*ni+1, nc = 4*ni+2, nd = 4*ni+3;
        add(b, nb);
        if (i < k - 1) { add(c, nc); add(d, nd); }
        else { add(c, nd); add(d, nc); }
    }
    cout << "=== Flower J_7 (n=28, 3-conn=" << is_3_connected(n, nbr)
         << ", bip=" << is_bipartite(n, nbr)
         << ", has_C4=" << has_c4(n, nbr) << ") ===" << endl;
    vector<pair<int,int>> es = {{0, 1}, {0, 2}, {1, 5}, {2, 6}};
    for (auto [u, v] : es) {
        uint32_t spec = uv_spectrum(n, nbr, u, v);
        int L = 31 - __builtin_clz(spec);
        bool top3 = ((spec >> L) & 1) && ((spec >> (L - 1)) & 1) && ((spec >> (L - 2)) & 1);
        bool top2 = ((spec >> (L - 2)) & 1);
        cout << "  e=(" << u << "," << v << "): L=" << L << " top3=" << top3 << " L-2=" << top2 << " spec=";
        print_spec(spec);
        cout << endl;
    }
}

int main(int argc, char** argv) {
    if (argc > 1 && string(argv[1]) == "--special") {
        test_coxeter();
        test_flower_j7();
        return 0;
    }
    bool bip_tri_mode = false;
    bool c8_free_only = false;
    string filename = "";
    for (int i = 1; i < argc; ++i) {
        if (string(argv[i]) == "--bip-tri") bip_tri_mode = true;
        else if (string(argv[i]) == "--c8-free") c8_free_only = true;
        else filename = argv[i];
    }
    ifstream fin;
    istream* in = &cin;
    if (!filename.empty()) {
        fin.open(filename);
        if (!fin) { cerr << "Cannot open " << filename << endl; return 1; }
        in = &fin;
    }
    string line;
    long long g_cnt = 0, g3_cnt = 0, e_cnt = 0;
    long long fail_top3 = 0, fail_top2 = 0, fail_odd = 0, bip_tri_hits = 0;
    while (getline(*in, line)) {
        if (line.empty()) continue;
        int n; uint32_t nbr[32];
        if (!parse_g6(line, n, nbr)) continue;
        ++g_cnt;
        if (!is_3_connected(n, nbr)) continue;
        if (c8_free_only && has_c8(n, nbr)) continue;
        ++g3_cnt;
        bool bip = is_bipartite(n, nbr);
        for (int u = 0; u < n; ++u) {
            uint32_t m = nbr[u] >> (u + 1);
            int v = u + 1;
            while (m) {
                if (m & 1) {
                    ++e_cnt;
                    int max_thr[32];
                    uint32_t spec = uv_spectrum(n, nbr, u, v, bip_tri_mode && bip, max_thr);
                    int L = 31 - __builtin_clz(spec);
                    if (bip_tri_mode && bip) {
                        for (int w = 0; w < n; ++w) {
                            if (w == u || w == v) continue;
                            if (max_thr[w] <= L - 4) {
                                ++bip_tri_hits;
                                if (bip_tri_hits <= 5) {
                                    cout << "BIP_TRI_COUNTEREXAMPLE! g6=" << line
                                         << " e=(" << u << "," << v << ") w=" << w
                                         << " L_B=" << L << " L_B_w=" << max_thr[w] << endl;
                                }
                            }
                        }
                    } else if (!bip) {
                        bool top3 = ((spec >> (L - 1)) & 1) && ((spec >> (L - 2)) & 1);
                        bool top2 = ((spec >> (L - 2)) & 1);
                        if (!top3) {
                            ++fail_top3;
                            if (fail_top3 <= 10) {
                                cout << "FAIL_TOP3! g6=" << line << " e=(" << u << "," << v << ") L=" << L << " spec=";
                                print_spec(spec); cout << endl;
                            }
                        }
                        if (!top2) {
                            ++fail_top2;
                            if (fail_top2 <= 10) {
                                cout << "FAIL_TOP2! g6=" << line << " e=(" << u << "," << v << ") L=" << L << " spec=";
                                print_spec(spec); cout << endl;
                            }
                        }
                        bool miss_odd = false;
                        for (int x = L / 2 + 1; x <= L; ++x) {
                            if ((x & 1) && !((spec >> x) & 1)) { miss_odd = true; break; }
                        }
                        if (miss_odd) {
                            ++fail_odd;
                            if (fail_odd <= 10) {
                                cout << "FAIL_TOP_ODD! g6=" << line << " e=(" << u << "," << v << ") L=" << L << " spec=";
                                print_spec(spec); cout << endl;
                            }
                        }
                    } else {
                        // Bipartite: check L-2 and top_odd
                        bool top2 = ((spec >> (L - 2)) & 1);
                        if (!top2) {
                            ++fail_top2;
                            if (fail_top2 <= 10) {
                                cout << "FAIL_BIP_TOP2! g6=" << line << " e=(" << u << "," << v << ") L=" << L << " spec=";
                                print_spec(spec); cout << endl;
                            }
                        }
                        bool miss_odd = false;
                        for (int x = L / 2 + 1; x <= L; ++x) {
                            if ((x & 1) && !((spec >> x) & 1)) { miss_odd = true; break; }
                        }
                        if (miss_odd) {
                            ++fail_odd;
                            if (fail_odd <= 10) {
                                cout << "FAIL_BIP_TOP_ODD! g6=" << line << " e=(" << u << "," << v << ") L=" << L << " spec=";
                                print_spec(spec); cout << endl;
                            }
                        }
                    }
                }
                m >>= 1;
                ++v;
            }
        }
    }
    cout << "SUMMARY: graphs=" << g_cnt << " 3conn=" << g3_cnt << " edges=" << e_cnt
         << " fail_top3=" << fail_top3 << " fail_top2=" << fail_top2
         << " fail_top_odd=" << fail_odd << " bip_tri_hits=" << bip_tri_hits << endl;
    return 0;
}
