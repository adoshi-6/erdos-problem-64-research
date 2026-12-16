// Day 7 (2026-12-11): SAT Investigation of Garcia's 2-Attachment Gadget Conjecture
// (arXiv:2609.04686v1, Proposition 6.2):
//   "Every 2-attachment cubic gadget without internal power-of-2 cycles satisfies
//    max S_H(u, v) >= 2 * min S_H(u, v)."
//
// Build on Debian WSL:
//   g++ -O3 -std=c++17 day7_two_attachment_gadgets.cpp -lcadical -o two_att_sat
//
// Modes:
//   --find-any    n D [timeout_s] : find a connected 2-att gadget on n vertices with
//                                   dist(u,v) >= D and no C4, C8, C16; print exact S(u,v)
//   --test-ratio  n D max_allowed [timeout_s] :
//                                   search for a connected 2-att gadget on n vertices with
//                                   dist(u,v) >= D, max S <= max_allowed, and no C4, C8, C16.
//                                   (Use max_allowed = 2*D - 1 for strict counterexample,
//                                    or 2*D for equality -> 2-copy series counterexample.)

#include <cadical.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstring>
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

    // Exact sum of lits == k using sequential counter
    void add_exact_k(const vector<int>& lits, int k) {
        int m = (int)lits.size();
        // s[i][j] = "at least j of lits[0..i] are true", for 1 <= j <= k+1
        int cols = k + 1;
        vector<vector<int>> s(m, vector<int>(cols + 1, 0));
        for (int i = 0; i < m; ++i)
            for (int j = 1; j <= cols; ++j)
                s[i][j] = new_var();

        // i = 0
        add_clause({-lits[0], s[0][1]});
        add_clause({lits[0], -s[0][1]});
        for (int j = 2; j <= cols; ++j)
            add_clause({-s[0][j]});

        for (int i = 1; i < m; ++i) {
            // j = 1: s[i][1] <-> s[i-1][1] OR lits[i]
            add_clause({-s[i - 1][1], s[i][1]});
            add_clause({-lits[i], s[i][1]});
            add_clause({-s[i][1], s[i - 1][1], lits[i]});
            for (int j = 2; j <= cols; ++j) {
                // s[i][j] <-> s[i-1][j] OR (s[i-1][j-1] AND lits[i])
                add_clause({-s[i - 1][j], s[i][j]});
                add_clause({-s[i - 1][j - 1], -lits[i], s[i][j]});
                add_clause({-s[i][j], s[i - 1][j], s[i - 1][j - 1]});
                add_clause({-s[i][j], s[i - 1][j], lits[i]});
            }
        }
        // Exactly k: s[m-1][k] is true, s[m-1][k+1] is false
        add_clause({s[m - 1][k]});
        add_clause({-s[m - 1][k + 1]});
    }

    void encode_base(int min_dist) {
        // Degree constraints: 0 and 1 have deg 2; 2..n-1 have deg 3
        for (int v = 0; v < n; ++v) {
            vector<int> inc;
            for (int u = 0; u < n; ++u)
                if (u != v) inc.push_back(evar[v][u]);
            add_exact_k(inc, (v < 2) ? 2 : 3);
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

        // Direct short u-v path exclusion for min_dist >= 2, 3
        if (min_dist >= 2) {
            add_clause({-evar[0][1]});
        }
        if (min_dist >= 3) {
            for (int a = 2; a < n; ++a)
                add_clause({-evar[0][a], -evar[a][1]});
        }
        if (min_dist >= 4) {
            for (int a = 2; a < n; ++a)
                for (int b = 2; b < n; ++b)
                    if (a != b)
                        add_clause({-evar[0][a], -evar[a][b], -evar[b][1]});
        }

        // Sound symmetry breaking:
        // Attachment 0 has neighbors {2, 3} when min_dist >= 2;
        // Attachment 1 has neighbors {4, 5} when min_dist >= 3;
        // Lex-leader symmetry breaking (Garcia Section 2.1) on interchangeable internal vertices.
        int lex_start = 2;
        if (min_dist >= 2 && n >= 4) {
            add_clause({evar[0][2]});
            add_clause({evar[0][3]});
            lex_start = 4;
            if (min_dist >= 3 && n >= 6) {
                add_clause({evar[1][4]});
                add_clause({evar[1][5]});
                lex_start = 6;
            }
        }
        // For each consecutive pair (i, i+1) in [lex_start, n-2], enforce row(i) >=_lex row(i+1)
        // on columns k not in {i, i+1}.
        for (int i = lex_start; i + 1 < n; ++i) {
            vector<int> cols;
            for (int k = 0; k < n; ++k)
                if (k != i && k != i + 1) cols.push_back(k);
            vector<int> dvars;
            for (size_t t = 0; t < cols.size(); ++t) {
                int k = cols[t];
                int d = new_var();
                // d -> (e[i][k] AND !e[i+1][k])
                add_clause({-d, evar[i][k]});
                add_clause({-d, -evar[i + 1][k]});
                // (OR_{s < t} d_s) OR e[i][k] OR !e[i+1][k]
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

// Find up to `limit` simple cycles of exact length L
vector<vector<int>> find_cycles_len(const vector<vector<int>>& adj, int L, int limit) {
    int n = (int)adj.size();
    vector<vector<int>> found;
    if (L > n) return found;
    vector<int> vis(n, 0), path;
    path.reserve(L);

    for (int s = 0; s < n && (int)found.size() < limit; ++s) {
        // BFS dist from s for pruning
        vector<int> dist(n, 1e9);
        queue<int> q;
        dist[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int w : adj[u])
                if (dist[w] > dist[u] + 1) {
                    dist[w] = dist[u] + 1;
                    q.push(w);
                }
        }
        vis[s] = 1;
        path.clear();
        path.push_back(s);

        auto dfs = [&](auto&& self, int u, int depth) -> void {
            if ((int)found.size() >= limit) return;
            if (depth == L) {
                for (int w : adj[u]) {
                    if (w == s) {
                        found.push_back(path);
                        return;
                    }
                }
                return;
            }
            int rem = L - depth;
            for (int w : adj[u]) {
                if (w > s && !vis[w] && dist[w] <= rem) {
                    vis[w] = 1;
                    path.push_back(w);
                    self(self, w, depth + 1);
                    path.pop_back();
                    vis[w] = 0;
                    if ((int)found.size() >= limit) return;
                }
            }
        };
        dfs(dfs, s, 1);
        vis[s] = 0;
    }
    return found;
}

// Find up to `limit` simple 0->1 paths with length < min_d or length > max_d (if max_d > 0)
vector<vector<int>> find_bad_uv_paths(const vector<vector<int>>& adj, int min_d, int max_d, int limit) {
    int n = (int)adj.size();
    vector<vector<int>> found;
    vector<int> vis(n, 0), path;
    vis[0] = 1;
    path.push_back(0);

    auto dfs = [&](auto&& self, int u, int depth) -> void {
        if ((int)found.size() >= limit) return;
        if (u == 1) {
            if (depth < min_d || (max_d > 0 && depth > max_d)) {
                found.push_back(path);
            }
            return;
        }
        for (int w : adj[u]) {
            if (!vis[w]) {
                vis[w] = 1;
                path.push_back(w);
                self(self, w, depth + 1);
                path.pop_back();
                vis[w] = 0;
                if ((int)found.size() >= limit) return;
            }
        }
    };
    dfs(dfs, 0, 0);
    return found;
}

// Exact full 0->1 path length set and full cycle length set (for SAT witnesses)
pair<set<int>, set<int>> exact_spectra(const vector<vector<int>>& adj) {
    int n = (int)adj.size();
    set<int> plens, clens;
    vector<int> vis(n, 0);

    // 0 -> 1 paths
    vis[0] = 1;
    auto dfsp = [&](auto&& self, int u, int d) -> void {
        if (u == 1) { plens.insert(d); return; }
        for (int w : adj[u]) {
            if (!vis[w]) {
                vis[w] = 1;
                self(self, w, d + 1);
                vis[w] = 0;
            }
        }
    };
    dfsp(dfsp, 0, 0);
    vis[0] = 0;

    // cycles
    for (int s = 0; s < n; ++s) {
        vis[s] = 1;
        auto dfsc = [&](auto&& self, int u, int d) -> void {
            for (int w : adj[u]) {
                if (w == s && d >= 3) clens.insert(d);
                else if (w > s && !vis[w]) {
                    vis[w] = 1;
                    self(self, w, d + 1);
                    vis[w] = 0;
                }
            }
        };
        dfsc(dfsc, s, 1);
        vis[s] = 0;
    }
    return {plens, clens};
}

// Check connectivity; returns component of vertex 0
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

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage:\n"
             << "  two_att_sat --find-any n D [timeout_s]\n"
             << "  two_att_sat --test-ratio n D max_allowed [timeout_s]\n";
        return 1;
    }
    string mode = argv[1];
    bool block_c16 = (mode != "--find-c4c8");
    int n = atoi(argv[2]);
    int D = atoi(argv[3]);
    int max_allowed = (mode == "--test-ratio") ? atoi(argv[4]) : 0;
    double timeout_s = (mode == "--test-ratio")
        ? ((argc >= 6) ? atof(argv[5]) : 60.0)
        : ((argc >= 5) ? atof(argv[4]) : 60.0);
    string dump_cnf = "";
    for (int i = 1; i + 1 < argc; ++i) {
        if (string(argv[i]) == "--dump-cnf") dump_cnf = argv[i + 1];
    }

    auto t0 = Clock::now();
    Encoder enc(n, !dump_cnf.empty());
    enc.encode_base(D);

    long long iters = 0, blk_c8 = 0, blk_c16 = 0, blk_path = 0, blk_conn = 0;
    while (true) {
        double elapsed = chrono::duration<double>(Clock::now() - t0).count();
        if (elapsed > timeout_s) {
            cout << "TIMEOUT n=" << n << " D=" << D << " max_allowed=" << max_allowed
                 << " iters=" << iters << " c8=" << blk_c8 << " c16=" << blk_c16
                 << " path=" << blk_path << " conn=" << blk_conn << " t=" << elapsed << "s\n";
            return 0;
        }
        ++iters;
        int res = enc.solver.solve();
        if (res == 20) {
            if (!dump_cnf.empty()) {
                enc.write_dimacs(dump_cnf);
            }
            cout << "UNSAT n=" << n << " D=" << D << " max_allowed=" << max_allowed
                 << " iters=" << iters << " c8=" << blk_c8 << " c16=" << blk_c16
                 << " path=" << blk_path << " conn=" << blk_conn
                 << " vars=" << (enc.next_var - 1) << " clauses=" << enc.all_clauses.size()
                 << " t=" << elapsed << "s\n";
            return 0;
        }
        auto adj = enc.extract_adj();
        bool added = false;

        // 1. Connectivity cut clause (every connected graph has >= 1 edge crossing any proper cut)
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
            added = true;
            continue;
        }

        // 2. Block C8 (batch up to 400 per round, as in Garcia Section 2.1)
        auto c8s = find_cycles_len(adj, 8, 400);
        if (!c8s.empty()) {
            for (const auto& cyc : c8s) {
                vector<int> cl;
                for (int i = 0; i < 8; ++i)
                    cl.push_back(-enc.evar[cyc[i]][cyc[(i + 1) % 8]]);
                enc.add_clause(cl);
                ++blk_c8;
            }
            added = true;
            continue;
        }

        // 3. Block C16 (unless --find-c4c8)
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
                added = true;
                continue;
            }
        }

        // 4. Block bad u-v paths (length < D, or > max_allowed in --test-ratio mode)
        auto badp = find_bad_uv_paths(adj, D, max_allowed, 100);
        if (!badp.empty()) {
            for (const auto& p : badp) {
                vector<int> cl;
                for (size_t i = 0; i + 1 < p.size(); ++i)
                    cl.push_back(-enc.evar[p[i]][p[i + 1]]);
                enc.add_clause(cl);
                ++blk_path;
            }
            added = true;
            continue;
        }

        if (!added) {
            // Valid witness found!
            auto [plens, clens] = exact_spectra(adj);
            int pmin = *plens.begin(), pmax = *plens.rbegin();
            cout << "SAT n=" << n << " D=" << D << " max_allowed=" << max_allowed
                 << " minS=" << pmin << " maxS=" << pmax
                 << " ratio=" << (double)pmax / pmin
                 << " iters=" << iters << " t=" << elapsed << "s\n";
            cout << "  S(u,v)={";
            bool first = true;
            for (int x : plens) { if (!first) cout << ","; cout << x; first = false; }
            cout << "}  C(H)={";
            first = true;
            for (int x : clens) { if (!first) cout << ","; cout << x; first = false; }
            cout << "}\n  edges=";
            for (int i = 0; i < n; ++i)
                for (int j : adj[i])
                    if (i < j) cout << i << "-" << j << " ";
            cout << "\n";
            return 0;
        }
    }
}
