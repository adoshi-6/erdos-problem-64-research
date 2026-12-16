// 3-Attachment Cubic Gadget SAT + Static-CNF LRAT Certifier
// Extends Garcia Proposition 6.2(1) (arXiv:2609.04686v1):
//   Attachments: vertices 0, 1, 2 (exact degree 2)
//   Internal:    vertices 3..n-1 (exact degree 3), n odd.
//
// Build: g++ -O3 -std=c++17 three_attachment_gadgets.cpp -lcadical -o three_att_sat
// Usage:
//   ./three_att_sat --find-c4c8 n D [timeout_s] [--dump-cnf path]
//   ./three_att_sat --find-c4c8c16 n D [timeout_s] [--dump-cnf path]
//   (D = minimum pairwise distance among {0, 1, 2}; D=1 means no distance restriction.)

#include <cadical.hpp>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>
#include <queue>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Clock = chrono::steady_clock;

struct Encoder {
    int n;
    int next_var = 1;
    vector<vector<int>> evar;
    vector<vector<int>> all_clauses;
    bool record_clauses = false;
    CaDiCaL::Solver solver;

    Encoder(int n_, bool record_ = false) : n(n_), evar(n_, vector<int>(n_, 0)), record_clauses(record_) {
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                evar[i][j] = evar[j][i] = next_var++;
    }

    int new_var() { return next_var++; }

    void add_clause(const vector<int>& cl) {
        if (record_clauses) all_clauses.push_back(cl);
        for (int lit : cl) solver.add(lit);
        solver.add(0);
    }

    void write_dimacs(const string& path) const {
        ofstream out(path);
        out << "p cnf " << (next_var - 1) << " " << all_clauses.size() << "\n";
        for (const auto& cl : all_clauses) {
            for (int lit : cl) out << lit << " ";
            out << "0\n";
        }
    }

    void add_exact_k(const vector<int>& lits, int k) {
        int m = (int)lits.size();
        int cols = k + 1;
        vector<vector<int>> s(m, vector<int>(cols + 1, 0));
        for (int i = 0; i < m; ++i)
            for (int j = 1; j <= cols; ++j)
                s[i][j] = new_var();

        add_clause({-lits[0], s[0][1]});
        add_clause({lits[0], -s[0][1]});
        for (int j = 2; j <= cols; ++j)
            add_clause({-s[0][j]});

        for (int i = 1; i < m; ++i) {
            add_clause({-s[i - 1][1], s[i][1]});
            add_clause({-lits[i], s[i][1]});
            add_clause({-s[i][1], s[i - 1][1], lits[i]});
            for (int j = 2; j <= cols; ++j) {
                add_clause({-s[i - 1][j], s[i][j]});
                add_clause({-s[i - 1][j - 1], -lits[i], s[i][j]});
                add_clause({-s[i][j], s[i - 1][j], s[i - 1][j - 1]});
                add_clause({-s[i][j], s[i - 1][j], lits[i]});
            }
        }
        add_clause({s[m - 1][k]});
        add_clause({-s[m - 1][k + 1]});
    }

    void encode_base(int min_dist) {
        for (int v = 0; v < n; ++v) {
            vector<int> inc;
            for (int u = 0; u < n; ++u)
                if (u != v) inc.push_back(evar[v][u]);
            add_exact_k(inc, (v < 3) ? 2 : 3);
        }

        // Direct C4 exclusion
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c)
                    for (int d = c + 1; d < n; ++d) {
                        add_clause({-evar[a][b], -evar[b][c], -evar[c][d], -evar[d][a]});
                        add_clause({-evar[a][b], -evar[b][d], -evar[d][c], -evar[c][a]});
                        add_clause({-evar[a][c], -evar[c][b], -evar[b][d], -evar[d][a]});
                    }

        // Pairwise attachment distance constraints on {0, 1, 2}
        if (min_dist >= 2) {
            add_clause({-evar[0][1]});
            add_clause({-evar[0][2]});
            add_clause({-evar[1][2]});
        }
        if (min_dist >= 3) {
            for (int a = 3; a < n; ++a) {
                add_clause({-evar[0][a], -evar[a][1]});
                add_clause({-evar[0][a], -evar[a][2]});
                add_clause({-evar[1][a], -evar[a][2]});
            }
        }

        // Sound lex-leader symmetry breaking on interchangeable internal vertices 3..n-1
        for (int i = 3; i + 1 < n; ++i) {
            vector<int> cols;
            for (int k = 0; k < n; ++k)
                if (k != i && k != i + 1) cols.push_back(k);
            vector<int> dvars;
            for (size_t t = 0; t < cols.size(); ++t) {
                int k = cols[t];
                int d = new_var();
                add_clause({-d, evar[i][k]});
                add_clause({-d, -evar[i + 1][k]});
                vector<int> cl = dvars;
                cl.push_back(evar[i][k]);
                cl.push_back(-evar[i + 1][k]);
                add_clause(cl);
                dvars.push_back(d);
            }
        }
    }

    vector<vector<int>> extract_adj() {
        vector<vector<int>> adj(n);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (solver.val(evar[i][j]) > 0) {
                    adj[i].push_back(j);
                    adj[j].push_back(i);
                }
        return adj;
    }
};

vector<vector<int>> find_cycles_len(const vector<vector<int>>& adj, int L, int limit) {
    int n = (int)adj.size();
    vector<vector<int>> found;
    if (L > n) return found;
    vector<int> vis(n, 0), path;
    path.reserve(L);
    for (int s = 0; s < n && (int)found.size() < limit; ++s) {
        vector<int> dist(n, 1e9);
        queue<int> q;
        dist[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int w : adj[u])
                if (dist[w] > dist[u] + 1) { dist[w] = dist[u] + 1; q.push(w); }
        }
        vis[s] = 1;
        path.clear(); path.push_back(s);
        auto dfs = [&](auto&& self, int u, int depth) -> void {
            if ((int)found.size() >= limit) return;
            if (depth == L) {
                for (int w : adj[u]) if (w == s) { found.push_back(path); return; }
                return;
            }
            int rem = L - depth;
            for (int w : adj[u]) {
                if (w > s && !vis[w] && dist[w] <= rem) {
                    vis[w] = 1; path.push_back(w);
                    self(self, w, depth + 1);
                    path.pop_back(); vis[w] = 0;
                    if ((int)found.size() >= limit) return;
                }
            }
        };
        dfs(dfs, s, 1);
        vis[s] = 0;
    }
    return found;
}

vector<int> comp_of_0(const vector<vector<int>>& adj) {
    int n = (int)adj.size();
    vector<int> seen(n, 0);
    queue<int> q;
    seen[0] = 1; q.push(0);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (int w : adj[u])
            if (!seen[w]) { seen[w] = 1; q.push(w); }
    }
    return seen;
}

set<int> path_lens_pair(const vector<vector<int>>& adj, int src, int dst) {
    int n = (int)adj.size();
    set<int> lens;
    vector<int> vis(n, 0);
    vis[src] = 1;
    auto dfs = [&](auto&& self, int u, int d) -> void {
        if (u == dst) { lens.insert(d); return; }
        for (int w : adj[u]) {
            if (!vis[w]) { vis[w] = 1; self(self, w, d + 1); vis[w] = 0; }
        }
    };
    dfs(dfs, src, 0);
    return lens;
}

set<int> all_cycle_lens(const vector<vector<int>>& adj) {
    int n = (int)adj.size();
    set<int> clens;
    vector<int> vis(n, 0);
    for (int s = 0; s < n; ++s) {
        vis[s] = 1;
        auto dfs = [&](auto&& self, int u, int d) -> void {
            for (int w : adj[u]) {
                if (w == s && d >= 3) clens.insert(d);
                else if (w > s && !vis[w]) { vis[w] = 1; self(self, w, d + 1); vis[w] = 0; }
            }
        };
        dfs(dfs, s, 1);
        vis[s] = 0;
    }
    return clens;
}

int main(int argc, char** argv) {
    if (argc < 4) return 1;
    string mode = argv[1];
    bool block_c16 = (mode == "--find-c4c8c16");
    int n = atoi(argv[2]);
    int D = atoi(argv[3]);
    double timeout_s = (argc >= 5 && string(argv[4]) != "--dump-cnf") ? atof(argv[4]) : 60.0;
    string dump_cnf = "";
    for (int i = 1; i + 1 < argc; ++i)
        if (string(argv[i]) == "--dump-cnf") dump_cnf = argv[i + 1];

    auto t0 = Clock::now();
    Encoder enc(n, !dump_cnf.empty());
    enc.encode_base(D);

    long long iters = 0, blk_c8 = 0, blk_c16 = 0, blk_conn = 0;
    while (true) {
        double elapsed = chrono::duration<double>(Clock::now() - t0).count();
        if (elapsed > timeout_s) {
            cout << "TIMEOUT n=" << n << " D=" << D << " mode=" << mode
                 << " iters=" << iters << " c8=" << blk_c8 << " c16=" << blk_c16
                 << " conn=" << blk_conn << " t=" << elapsed << "s\n";
            return 0;
        }
        ++iters;
        int res = enc.solver.solve();
        if (res == 20) {
            if (!dump_cnf.empty()) enc.write_dimacs(dump_cnf);
            cout << "UNSAT n=" << n << " D=" << D << " mode=" << mode
                 << " iters=" << iters << " c8=" << blk_c8 << " c16=" << blk_c16
                 << " conn=" << blk_conn << " vars=" << (enc.next_var - 1)
                 << " clauses=" << enc.all_clauses.size() << " t=" << elapsed << "s\n";
            return 0;
        }
        auto adj = enc.extract_adj();
        auto seen = comp_of_0(adj);
        int comp_sz = 0;
        for (int x : seen) comp_sz += x;
        if (comp_sz < n) {
            vector<int> cut;
            for (int a = 0; a < n; ++a)
                if (seen[a])
                    for (int b = 0; b < n; ++b)
                        if (!seen[b]) cut.push_back(enc.evar[a][b]);
            enc.add_clause(cut);
            ++blk_conn;
            continue;
        }
        auto c8s = find_cycles_len(adj, 8, 400);
        if (!c8s.empty()) {
            for (const auto& cyc : c8s) {
                vector<int> cl;
                for (int i = 0; i < 8; ++i)
                    cl.push_back(-enc.evar[cyc[i]][cyc[(i + 1) % 8]]);
                enc.add_clause(cl);
                ++blk_c8;
            }
            continue;
        }
        if (block_c16) {
            auto c16s = find_cycles_len(adj, 16, 400);
            if (!c16s.empty()) {
                for (const auto& cyc : c16s) {
                    vector<int> cl;
                    for (int i = 0; i < 16; ++i)
                        cl.push_back(-enc.evar[cyc[i]][cyc[(i + 1) % 16]]);
                    enc.add_clause(cl);
                    ++blk_c16;
                }
                continue;
            }
        }
        // SAT witness!
        auto s01 = path_lens_pair(adj, 0, 1);
        auto s02 = path_lens_pair(adj, 0, 2);
        auto s12 = path_lens_pair(adj, 1, 2);
        auto clens = all_cycle_lens(adj);
        cout << "SAT n=" << n << " D=" << D << " mode=" << mode
             << " iters=" << iters << " t=" << elapsed << "s\n";
        auto pset = [](const string& lbl, const set<int>& s) {
            cout << "  " << lbl << "={";
            bool f = true;
            for (int x : s) { if (!f) cout << ","; cout << x; f = false; }
            cout << "}";
        };
        pset("S01", s01); pset("S02", s02); pset("S12", s12); pset("C", clens);
        cout << "\n  edges=";
        for (int i = 0; i < n; ++i)
            for (int j : adj[i])
                if (i < j) cout << i << "-" << j << " ";
        cout << "\n";
        return 0;
    }
}
