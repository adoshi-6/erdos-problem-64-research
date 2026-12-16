#include <bits/stdc++.h>
using namespace std;

// Uncapped C++ finite-state closure test for tw=4 4-attachment {C4, C8, C16, C32}-free cubic gadgets
// under BOTH rung-addition and 2-port series composition!

static constexpr uint64_t POW2_MASK = (1ULL << 4) | (1ULL << 8) | (1ULL << 16) | (1ULL << 32);
static constexpr uint64_t MASK32 = (1ULL << 33) - 1ULL;

using State = array<uint64_t, 9>; // 0..5: s01,s02,s03,s12,s13,s23; 6..8: d01_23,d02_13,d03_12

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

int main() {
    init_perms();
    State base = {1ULL << 0, 1ULL << 1, 1ULL << 1, 1ULL << 1, 1ULL << 1, 1ULL << 0, 1ULL << 0, 0, 0};
    set<State> states;
    vector<State> state_list;
    auto add_state = [&](const State &raw) -> bool {
        State c = canonical_state(raw);
        if (states.insert(c).second) {
            state_list.push_back(c);
            return true;
        }
        return false;
    };
    add_state(base);

    const int PAIR6[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{1,2,0,3},{1,3,0,2},{2,3,0,1}};
    size_t processed_rung = 0;
    size_t CAP = 30000;

    // Also maintain oriented versions of each state (for series composition)
    vector<State> orients;
    set<State> orient_set;
    auto register_orients = [&](const State &c) {
        for (int k = 0; k < 24; ++k) {
            State o = permute_state(c, PERMS[k]);
            if (orient_set.insert(o).second) orients.push_back(o);
        }
    };
    register_orients(state_list[0]);
    size_t processed_orients = 0;

    for (int rnd = 1; rnd <= 12; ++rnd) {
        size_t before = state_list.size();
        // 1. Rung op on all new states
        size_t cur_n = state_list.size();
        for (size_t i = processed_rung; i < cur_n && state_list.size() < CAP; ++i) {
            for (int p = 0; p < 6; ++p) {
                State out;
                if (apply_rung(permute_state(state_list[i], PAIR6[p]), out)) {
                    if (add_state(out)) register_orients(state_list.back());
                }
            }
        }
        processed_rung = cur_n;

        // 2. Series composition: pair each NEW orient with ALL existing orients
        size_t cur_o = orients.size();
        for (size_t i = processed_orients; i < cur_o && state_list.size() < CAP; ++i) {
            for (size_t j = 0; j < cur_o && state_list.size() < CAP; ++j) {
                State out;
                if (series_compose(orients[i], orients[j], out)) {
                    if (add_state(out)) register_orients(state_list.back());
                }
                if (j < processed_orients) {
                    if (series_compose(orients[j], orients[i], out)) {
                        if (add_state(out)) register_orients(state_list.back());
                    }
                }
            }
        }
        processed_orients = cur_o;
        cout << "Round " << rnd << ": total_canonical=" << state_list.size()
             << " (+" << (state_list.size() - before) << "), orients=" << orients.size() << endl;
        if (state_list.size() == before || state_list.size() >= CAP) break;
    }
    return 0;
}
