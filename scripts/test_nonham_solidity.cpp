#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <string>

using namespace std;

struct Graph {
    int n;
    vector<vector<int>> adj;
    Graph(int n_) : n(n_), adj(n_) {}
    void add_edge(int u, int v) {
        if (find(adj[u].begin(), adj[u].end(), v) == adj[u].end()) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }
};

uint64_t spec_mask = 0;
int target_v;
int forb_u, forb_v;
const Graph* Gptr;

void dfs(int u, uint64_t vis, int d) {
    for (int w : Gptr->adj[u]) {
        if ((u == forb_u && w == forb_v) || (u == forb_v && w == forb_u)) continue;
        if (w == target_v) {
            spec_mask |= (1ULL << (d + 1));
        } else if (!(vis & (1ULL << w))) {
            dfs(w, vis | (1ULL << w), d + 1);
        }
    }
}

void analyze(const Graph& G, const string& name, int u, int v, bool remove_edge = true) {
    Gptr = &G;
    target_v = v;
    forb_u = remove_edge ? u : -1;
    forb_v = remove_edge ? v : -1;
    spec_mask = 0;
    dfs(u, 1ULL << u, 0);
    vector<int> S;
    for (int L = 1; L < 64; ++L) if (spec_mask & (1ULL << L)) S.push_back(L);
    // Find best solid run [c, d] maximizing d/c
    int best_c = S[0], best_d = S[0];
    int c = S[0], d = S[0];
    for (size_t i = 1; i < S.size(); ++i) {
        if (S[i] == d + 1) d = S[i];
        else {
            if ((double)d / c > (double)best_d / best_c) { best_c = c; best_d = d; }
            c = d = S[i];
        }
    }
    if ((double)d / c > (double)best_d / best_c) { best_c = c; best_d = d; }
    cout << name << " (n=" << G.n << ", u=" << u << ", v=" << v << "): maxS=" << S.back()
         << " (n-1=" << G.n - 1 << "), best_solid=[" << best_c << "," << best_d << "]"
         << " d/c=" << (double)best_d / best_c
         << " (d>=2c-1? " << (best_d >= 2 * best_c - 1 ? "YES" : "NO") << ")\n   S = [";
    for (size_t i = 0; i < S.size(); ++i) cout << S[i] << (i + 1 < S.size() ? ", " : "]\n");
}

int main() {
    // 1. Petersen (n=10, girth 5, non-Hamiltonian)
    Graph pet(10);
    int pe[][2] = {{0,1},{1,2},{2,3},{3,4},{4,0},{5,7},{7,9},{9,6},{6,8},{8,5},{0,5},{1,6},{2,7},{3,8},{4,9}};
    for (auto& e : pe) pet.add_edge(e[0], e[1]);
    analyze(pet, "Petersen - e", 0, 1);

    // 2. Flower snark J5 (n=20, girth 5, non-Hamiltonian, 3-connected cubic)
    // Vertices: 5 groups of 4: a_i = 4i, b_i = 4i+1, c_i = 4i+2, d_i = 4i+3
    // Star at a_i connected to b_i, c_i, d_i; b_i forms 5-cycle; c_i-d_{i+1} twisted 10-cycle
    Graph j5(20);
    for (int i = 0; i < 5; ++i) {
        int a = 4*i, b = 4*i+1, c = 4*i+2, d = 4*i+3;
        j5.add_edge(a, b); j5.add_edge(a, c); j5.add_edge(a, d);
        int ni = (i + 1) % 5;
        j5.add_edge(b, 4*ni + 1);
        if (i < 4) {
            j5.add_edge(c, 4*ni + 2);
            j5.add_edge(d, 4*ni + 3);
        } else {
            j5.add_edge(c, 4*ni + 3);
            j5.add_edge(d, 4*ni + 2);
        }
    }
    analyze(j5, "Flower Snark J5 - spoke(0,1)", 0, 1);
    analyze(j5, "Flower Snark J5 - rim(1,5)", 1, 5);
    analyze(j5, "Flower Snark J5 - outer(2,6)", 2, 6);

    // 3. Genuine non-Hamiltonian-path 2-attachment cubic graph (n=20):
    // Take 2 copies of Petersen - edge? Wait: Petersen - e has Ham path (len 9), so 2 copies joined by 1 edge = bridge.
    // To get a 2-connected 2-att cubic graph with maxS < n-1 strictly:
    // Take Petersen (10) and replace 3 vertices with triangles? Even simpler:
    // Take 3 copies of (Petersen - v) (each has 9 vertices, 3 deg-2 attachments!)...
    // Or take a single vertex of J5 (20) and check J5 - e: J5 is hypohamiltonian? Wait: let's check maxS of J5 - e!
    // Also test Coxeter (n=28, girth 7, non-Hamiltonian, 3-connected cubic)!
    Graph cox(28);
    for (int i = 0; i < 7; ++i) {
        cox.add_edge(i, 7 + i);
        cox.add_edge(i, 14 + i);
        cox.add_edge(i, 21 + i);
        cox.add_edge(7 + i, 7 + (i + 1) % 7);
        cox.add_edge(14 + i, 14 + (i + 2) % 7);
        cox.add_edge(21 + i, 21 + (i + 3) % 7);
    }
    analyze(cox, "Coxeter (n=28) - e(0,7)", 0, 7);

    // 4. Non-Hamiltonian-path 2-connected 2-att cubic graph (n=22):
    // Take 2 copies of (K_{3,3} or Petersen) in a 2-cut? Wait: Petersen has maxS(0,1) = 8 < 9 (Petersen - e has NO Ham path? Let's see!).
    // Build a 2-connected 2-attachment cubic graph on n=20 from TWO copies of (Petersen - e) joined in parallel?
    // Wait: Petersen - e has 2 deg-2 vertices (0, 1). Take TWO copies A, B of Petersen - e, add ONE edge (0_A, 0_B),
    // leaving 1_A and 1_B as the two deg-2 terminals? No, that has a bridge (0_A, 0_B).
    // Instead, take TWO copies of (Petersen - v) (9 vertices each, 3 deg-2 vertices a,b,c), join b_A-b_B and c_A-c_B,
    // leaving a_A and a_B as the 2 deg-2 terminals (n=18, 2-connected, non-bipartite, girth 5, NO Hamiltonian path!!)!
    Graph two_pet(18);
    // Copy A: vertices 0..8 = Petersen minus vertex 9 (neighbors of 9 in Petersen are 4, 6, 7 -> deg-2 attachments!)
    for (auto& e : pe) {
        if (e[0] != 9 && e[1] != 9) {
            two_pet.add_edge(e[0], e[1]);
            two_pet.add_edge(e[0] + 9, e[1] + 9);
        }
    }
    // Join 6_A - 6_B and 7_A - 7_B; terminals are 4_A (=4) and 4_B (=13)!
    two_pet.add_edge(6, 6 + 9);
    two_pet.add_edge(7, 7 + 9);
    analyze(two_pet, "2x(Petersen-v) 2-att (n=18, NO Ham path)", 4, 13, false);

    return 0;
}
