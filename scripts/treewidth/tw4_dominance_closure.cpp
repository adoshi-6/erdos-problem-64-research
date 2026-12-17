#include <bits/stdc++.h>
using namespace std;

// Track 2: Dominance/subsumption-pruned rung+series 4-rail gadget closure (cap = 32)
// Soundness: both apply_rung and series_compose are monotone in every bitmask.
// If exists pi in S_4 with pi(S) <= T pointwise, then any {C4,C8,C16,C32}-free
// extension of T is also {C4,C8,C16,C32}-free for S; hence T is redundant and pruned.

static constexpr uint64_t POW2_MASK = (1ULL << 4) | (1ULL << 8) | (1ULL << 16) | (1ULL << 32);
static constexpr uint64_t MASK32 = (1ULL << 33) - 1ULL;

using State = array<uint64_t, 9>;

inline uint64_t add_masks(uint64_t m1, uint64_t m2, int shift) {
    uint64_t res = 0;
    while (m1) {
        int b = __builtin_ctzll(m1);
        m1 &= m1 - 1;
        int sh = b + shift;
        if (sh <= 32) res |= (m2 << sh);
    }
    return res & MASK32;
}

static const int PAIR_IDX[4][4] = {
    {-1, 0, 1, 2},
    { 0,-1, 3, 4},
    { 1, 3,-1, 5},
    { 2, 4, 5,-1}
};

inline int d_idx_of(int a, int b) {
    if ((a == 0 && b == 1) || (a == 1 && b == 0) || (a == 2 && b == 3) || (a == 3 && b == 2)) return 0;
    if ((a == 0 && b == 2) || (a == 2 && b == 0) || (a == 1 && b == 3) || (a == 3 && b == 1)) return 1;
    return 2;
}

static int PERMS[24][4];
void init_perms() {
    int p[4] = {0, 1, 2, 3};
    int k = 0;
    do {
        for (int i = 0; i < 4; ++i) PERMS[k][i] = p[i];
        ++k;
    } while (next_permutation(p, p + 4));
}

inline State permute_state(const State &st, const int p[4]) {
    State r;
    r[0] = st[PAIR_IDX[p[0]][p[1]]];
    r[1] = st[PAIR_IDX[p[0]][p[2]]];
    r[2] = st[PAIR_IDX[p[0]][p[3]]];
    r[3] = st[PAIR_IDX[p[1]][p[2]]];
    r[4] = st[PAIR_IDX[p[1]][p[3]]];
    r[5] = st[PAIR_IDX[p[2]][p[3]]];
    r[6] = st[6 + d_idx_of(p[0], p[1])];
    r[7] = st[6 + d_idx_of(p[0], p[2])];
    r[8] = st[6 + d_idx_of(p[0], p[3])];
    return r;
}

inline State canonical_state(const State &st) {
    State best = permute_state(st, PERMS[0]);
    for (int k = 1; k < 24; ++k) {
        State cur = permute_state(st, PERMS[k]);
        if (cur < best) best = cur;
    }
    return best;
}

inline int state_pop(const State &st) {
    int p = 0;
    for (int i = 0; i < 9; ++i) p += __builtin_popcountll(st[i]);
    return p;
}

inline bool subset_of(const State &a, const State &b) {
    for (int i = 0; i < 9; ++i)
        if ((a[i] & b[i]) != a[i]) return false;
    return true;
}

bool apply_rung(const State &st, State &out) {
    if (((st[0] << 3) & POW2_MASK) != 0) return false;
    out[0] = (1ULL << 1) | ((st[0] << 2) & MASK32);
    out[1] = ((st[1] << 1) | (st[3] << 2)) & MASK32;
    out[2] = ((st[2] << 1) | (st[4] << 2)) & MASK32;
    out[3] = ((st[3] << 1) | (st[1] << 2)) & MASK32;
    out[4] = ((st[4] << 1) | (st[2] << 2)) & MASK32;
    out[5] = (st[5] | (st[7] << 3) | (st[8] << 3)) & MASK32;
    out[6] = ((st[5] << 1) | (st[6] << 2)) & MASK32;
    out[7] = (st[7] << 2) & MASK32;
    out[8] = (st[8] << 2) & MASK32;
    return true;
}

bool series_compose(const State &a, const State &b, State &out) {
    if ((add_masks(a[5], b[0], 2) & POW2_MASK) != 0) return false;
    out[0] = (a[0] | add_masks(a[7] | a[8], b[0], 2)) & MASK32;
    out[5] = (b[5] | add_masks(b[7] | b[8], a[5], 2)) & MASK32;
    out[1] = (add_masks(a[1], b[1], 1) | add_masks(a[2], b[3], 1)) & MASK32;
    out[2] = (add_masks(a[1], b[2], 1) | add_masks(a[2], b[4], 1)) & MASK32;
    out[3] = (add_masks(a[3], b[1], 1) | add_masks(a[4], b[3], 1)) & MASK32;
    out[4] = (add_masks(a[3], b[2], 1) | add_masks(a[4], b[4], 1)) & MASK32;
    out[6] = add_masks(a[0], b[5], 0) & MASK32;
    out[7] = (add_masks(a[7], b[7], 2) | add_masks(a[8], b[8], 2)) & MASK32;
    out[8] = (add_masks(a[7], b[8], 2) | add_masks(a[8], b[7], 2)) & MASK32;
    return true;
}

bool glue_all4_hits_pow2(const State &a, const State &b) {
    for (int i = 0; i < 6; ++i)
        if ((add_masks(a[i], b[i], 2) & POW2_MASK) != 0) return true;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            if (i != j && (add_masks(a[6 + i], b[6 + j], 4) & POW2_MASK) != 0) return true;
    return false;
}

struct Entry {
    State c;
    int pop;
    vector<State> orients; // unique S_4 orientations of c
    bool alive;
};

int main() {
    init_perms();
    State base = {1ULL << 0, 1ULL << 1, 1ULL << 1, 1ULL << 1, 1ULL << 1, 1ULL << 0, 1ULL << 0, 0, 0};

    vector<Entry> antichain;
    set<State> seen_exact;
    // Bucket alive indices by popcount for fast subsumption check
    vector<vector<int>> buckets(300);

    auto make_orients = [&](const State &c) {
        vector<State> v;
        v.reserve(24);
        for (int k = 0; k < 24; ++k) v.push_back(permute_state(c, PERMS[k]));
        sort(v.begin(), v.end());
        v.erase(unique(v.begin(), v.end()), v.end());
        return v;
    };

    auto is_dominated = [&](const State &c, int p) -> bool {
        for (int q = 0; q <= p; ++q) {
            for (int idx : buckets[q]) {
                if (!antichain[idx].alive) continue;
                for (const auto &o : antichain[idx].orients) {
                    if (subset_of(o, c)) return true;
                }
            }
        }
        return false;
    };

    size_t alive_count = 0;
    auto try_add = [&](const State &raw, vector<int> &added_this_round) -> bool {
        State c = canonical_state(raw);
        if (!seen_exact.insert(c).second) return false;
        int p = state_pop(c);
        if (is_dominated(c, p)) return false;

        int new_idx = (int)antichain.size();
        auto ors = make_orients(c);
        antichain.push_back({c, p, std::move(ors), true});
        buckets[p].push_back(new_idx);
        alive_count++;
        added_this_round.push_back(new_idx);

        // Remove any existing alive states with pop > p dominated by new_idx
        const auto &new_ors = antichain[new_idx].orients;
        for (int q = p + 1; q < 300; ++q) {
            for (int idx : buckets[q]) {
                if (!antichain[idx].alive) continue;
                const State &u = antichain[idx].c;
                for (const auto &o : new_ors) {
                    if (subset_of(o, u)) {
                        antichain[idx].alive = false;
                        alive_count--;
                        break;
                    }
                }
            }
        }
        return true;
    };

    vector<int> frontier;
    try_add(base, frontier);
    cout << "Round 0: alive=" << alive_count << " exact_seen=" << seen_exact.size() << endl;

    const int PAIR6[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{1,2,0,3},{1,3,0,2},{2,3,0,1}};
    const size_t MAX_ALIVE = 200000; // hard cap for overnight memory/time safety

    for (int rnd = 1; rnd <= 10; ++rnd) {
        size_t prev_alive = alive_count;
        vector<int> next_frontier;
        auto t0 = chrono::steady_clock::now();

        // Filter frontier to still-alive indices
        vector<int> active_front;
        for (int idx : frontier) if (antichain[idx].alive) active_front.push_back(idx);

        // 1. Rung op on active_front
        for (int idx : active_front) {
            if (!antichain[idx].alive) continue;
            State cur_c = antichain[idx].c;
            for (int p = 0; p < 6; ++p) {
                State out;
                if (apply_rung(permute_state(cur_c, PAIR6[p]), out)) {
                    try_add(out, next_frontier);
                }
            }
            if (alive_count >= MAX_ALIVE) break;
        }

        // 2. Series op: pair each active_front state with ALL currently alive states
        vector<int> all_alive;
        all_alive.reserve(alive_count);
        for (int i = 0; i < (int)antichain.size(); ++i)
            if (antichain[i].alive) all_alive.push_back(i);

        for (int i_idx : active_front) {
            if (!antichain[i_idx].alive) continue;
            auto ors_i = antichain[i_idx].orients; // copy to avoid reallocation invalidation
            for (int j_idx : all_alive) {
                if (!antichain[j_idx].alive) continue;
                auto ors_j = antichain[j_idx].orients;
                for (const auto &oi : ors_i) {
                    for (const auto &oj : ors_j) {
                        State out;
                        if (series_compose(oi, oj, out)) try_add(out, next_frontier);
                        if (i_idx != j_idx && series_compose(oj, oi, out)) try_add(out, next_frontier);
                    }
                    if (alive_count >= MAX_ALIVE) break;
                }
                if (alive_count >= MAX_ALIVE) break;
            }
            if (alive_count >= MAX_ALIVE) break;
        }

        auto t1 = chrono::steady_clock::now();
        double dt = chrono::duration<double>(t1 - t0).count();
        double ratio = prev_alive ? (double)alive_count / (double)prev_alive : 0.0;
        cout << "Round " << rnd << ": alive=" << alive_count
             << " (new=" << next_frontier.size() << ", ratio=" << fixed << setprecision(2) << ratio
             << "x, exact_seen=" << seen_exact.size() << ", dt=" << dt << "s)" << endl;

        frontier = std::move(next_frontier);
        if (frontier.empty()) {
            cout << "CONVERGED! Finite antichain size = " << alive_count << endl;
            // Test all pairs of alive states under glue_all4_hits_pow2!
            vector<int> final_alive;
            for (int i = 0; i < (int)antichain.size(); ++i)
                if (antichain[i].alive) final_alive.push_back(i);
            long long pairs = 0, survivors = 0;
            for (size_t i = 0; i < final_alive.size(); ++i) {
                const State &si = antichain[final_alive[i]].c;
                for (size_t j = i; j < final_alive.size(); ++j) {
                    for (const auto &oj : antichain[final_alive[j]].orients) {
                        pairs++;
                        if (!glue_all4_hits_pow2(si, oj)) survivors++;
                    }
                }
            }
            cout << "GLUE CHECK: pairs=" << pairs << " survivors=" << survivors << endl;
            break;
        }
        if (alive_count >= MAX_ALIVE || (rnd >= 5 && ratio > 3.0)) {
            cout << "KILL-SWITCH TRIGGERED at Round " << rnd << " (alive=" << alive_count << ", ratio=" << ratio << "x)" << endl;
            break;
        }
    }
    return 0;
}
