#include <bits/stdc++.h>
using namespace std;

// Exact C++ brute-force of non-periodic all-4-wide {C4, C8}-free bipartite cubic tubes:
// L_0 -M0- L_1 -M1- L_2 - ... - L_k
// Every internal layer L_1..L_{k-1} has degree 3, all layers have size 4, NO C4 or C8!
// Uses S_4 x S_4 isomorphism deduplication on M_0 so the entire search runs in < 2 seconds!

struct Mat4 {
    uint8_t r[4]; // 4-bit row masks
    uint8_t c[4]; // 4-bit col masks
    uint8_t rd[4];
    uint8_t cd[4];
};

vector<Mat4> gen_c4free_4x4(int num_edges) {
    vector<Mat4> res;
    int comb[16];
    for (int i = 0; i < 16; ++i) comb[i] = (i >= 16 - num_edges) ? 1 : 0;
    do {
        Mat4 M = {{0,0,0,0}, {0,0,0,0}, {0,0,0,0}, {0,0,0,0}};
        for (int idx = 0; idx < 16; ++idx) {
            if (comb[idx]) {
                int i = idx / 4, j = idx % 4;
                M.r[i] |= (1 << j);
                M.c[j] |= (1 << i);
            }
        }
        bool ok = true;
        for (int i = 0; i < 4; ++i) {
            M.rd[i] = __builtin_popcount(M.r[i]);
            M.cd[i] = __builtin_popcount(M.c[i]);
            if (M.rd[i] > 3 || M.cd[i] > 3) { ok = false; break; }
        }
        if (!ok) continue;
        // No C4 inside M
        for (int i = 0; i < 4 && ok; ++i)
            for (int j = i + 1; j < 4; ++j)
                if (__builtin_popcount(M.r[i] & M.r[j]) >= 2) { ok = false; break; }
        if (ok) res.push_back(M);
    } while (next_permutation(comb, comb + 16));
    return res;
}

uint16_t canonical_4x4(const Mat4 &M) {
    uint16_t best = 0xFFFF;
    int pr[4] = {0,1,2,3};
    do {
        int pc[4] = {0,1,2,3};
        do {
            uint16_t code = 0;
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    if ((M.r[pr[i]] >> pc[j]) & 1)
                        code |= (1u << (4*i + j));
            if (code < best) best = code;
        } while (next_permutation(pc, pc + 4));
    } while (next_permutation(pr, pr + 4));
    return best;
}

bool has_c8_touching(int n, const uint64_t nbr[64], int start_lo, int start_hi) {
    for (int s = start_lo; s < start_hi; ++s) {
        function<bool(int, uint64_t, int)> dfs = [&](int u, uint64_t vis, int len) -> bool {
            if (len == 7) return (nbr[u] >> s) & 1ULL;
            uint64_t m = nbr[u] & ~vis;
            while (m) {
                uint64_t lsb = m & -m; m ^= lsb;
                if (dfs(__builtin_ctzll(lsb), vis | lsb, len + 1)) return true;
            }
            return false;
        };
        if (dfs(s, 1ULL << s, 0)) return true;
    }
    return false;
}

void run_pair(int e0, int e1, int max_depth) {
    map<int, vector<Mat4>> mats;
    map<int, map<array<uint8_t,4>, vector<Mat4>>> by_rd;
    for (int e : {e0, e1}) {
        if (mats.count(e)) continue;
        mats[e] = gen_c4free_4x4(e);
        for (auto &M : mats[e]) {
            array<uint8_t,4> key = {M.rd[0], M.rd[1], M.rd[2], M.rd[3]};
            by_rd[e][key].push_back(M);
        }
    }
    // Deduplicate M0 up to S4 x S4 isomorphism!
    set<uint16_t> seen_iso;
    vector<Mat4> m0_list;
    for (auto &M : mats[e0]) {
        uint16_t can = canonical_4x4(M);
        if (seen_iso.insert(can).second) {
            // Check no 2-layer C8
            uint64_t nbr[64] = {0};
            for (int u = 0; u < 4; ++u)
                for (int v = 0; v < 4; ++v)
                    if ((M.r[u] >> v) & 1) {
                        nbr[u] |= (1ULL << (4 + v));
                        nbr[4 + v] |= (1ULL << u);
                    }
            if (!has_c8_touching(8, nbr, 0, 4))
                m0_list.push_back(M);
        }
    }

    int best_depth = 0;
    long long nodes = 0;
    uint64_t nbr[64] = {0};

    function<bool(int, const Mat4&)> dfs = [&](int depth, const Mat4 &prevM) -> bool {
        ++nodes;
        if (depth > best_depth) best_depth = depth;
        if (depth >= max_depth) return true;
        int e_next = (depth % 2 == 1) ? e1 : e0;
        array<uint8_t,4> need_rd = {
            (uint8_t)(3 - prevM.cd[0]), (uint8_t)(3 - prevM.cd[1]),
            (uint8_t)(3 - prevM.cd[2]), (uint8_t)(3 - prevM.cd[3])
        };
        auto it = by_rd[e_next].find(need_rd);
        if (it == by_rd[e_next].end()) return false;
        int base_c = 4 * depth;
        int base_n = 4 * (depth + 1);
        for (const auto &M : it->second) {
            // 3-layer C4 check: prevM * M has no entry >= 2
            bool bad = false;
            for (int u = 0; u < 4 && !bad; ++u)
                for (int w = 0; w < 4; ++w)
                    if (__builtin_popcount(prevM.r[u] & M.c[w]) >= 2) { bad = true; break; }
            if (bad) continue;
            // Add edges
            for (int u = 0; u < 4; ++u)
                for (int v = 0; v < 4; ++v)
                    if ((M.r[u] >> v) & 1) {
                        nbr[base_c + u] |= (1ULL << (base_n + v));
                        nbr[base_n + v] |= (1ULL << (base_c + u));
                    }
            bool c8 = has_c8_touching(base_n + 4, nbr, base_n, base_n + 4);
            bool hit = false;
            if (!c8) hit = dfs(depth + 1, M);
            // Undo edges
            for (int u = 0; u < 4; ++u)
                for (int v = 0; v < 4; ++v)
                    if ((M.r[u] >> v) & 1) {
                        nbr[base_c + u] &= ~(1ULL << (base_n + v));
                        nbr[base_n + v] &= ~(1ULL << (base_c + u));
                    }
            if (hit) return true;
        }
        return false;
    };

    for (const auto &M0 : m0_list) {
        fill(nbr, nbr + 64, 0);
        for (int u = 0; u < 4; ++u)
            for (int v = 0; v < 4; ++v)
                if ((M0.r[u] >> v) & 1) {
                    nbr[u] |= (1ULL << (4 + v));
                    nbr[4 + v] |= (1ULL << u);
                }
        if (dfs(1, M0)) break;
    }
    cout << "e=(" << e0 << "," << e1 << "): iso_M0=" << m0_list.size()
         << " max_matrices=" << best_depth << " (max internal deg-3 layers=" << max(0, best_depth - 1)
         << ") nodes=" << nodes << endl;
}

int main() {
    for (auto [e0, e1] : vector<pair<int,int>>{{3,9},{9,3},{4,8},{8,4},{5,7},{7,5},{6,6}}) {
        run_pair(e0, e1, 7);
    }
    return 0;
}
