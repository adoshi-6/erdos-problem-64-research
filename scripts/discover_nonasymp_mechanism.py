import subprocess
from collections import Counter

def parse_g6(line):
    s = line.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [set() for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].add(j); adj[j].add(i)
            idx += 1
    return n, adj

def is_bipartite(adj):
    n = len(adj)
    col = [-1] * n
    for i in range(n):
        if col[i] != -1: continue
        col[i] = 0
        q = [i]
        for u in q:
            for v in adj[u]:
                if col[v] == -1:
                    col[v] = 1 - col[u]; q.append(v)
                elif col[v] == col[u]:
                    return False
    return True

def is_2conn(adj):
    n = len(adj)
    for cut in range(n):
        start = 0 if cut != 0 else 1
        vis = {cut, start}
        q = [start]
        for u in q:
            for v in adj[u]:
                if v not in vis:
                    vis.add(v); q.append(v)
        if len(vis) < n:
            return False
    return True

def path_spectrum(adj, u, v):
    spec = set()
    stack = [(u, 1 << u, 0)]
    while stack:
        curr, mask, d = stack.pop()
        for y in adj[curr]:
            if y == v:
                spec.add(d + 1)
            elif not (mask & (1 << y)):
                stack.append((y, mask | (1 << y), d + 1))
    return sorted(spec)

def solid_runs(S):
    if not S: return []
    runs = []
    c = d = S[0]
    for x in S[1:]:
        if x == d + 1:
            d = x
        else:
            runs.append((c, d))
            c = d = x
    runs.append((c, d))
    return runs

def run_discovery(n, flags, max_graphs=80, edges_per_g=4):
    cmd = ["nauty-geng", "-c", "-d3", "-D3"] + flags + [str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    gadgets = 0
    worst_dc_ratio = 999.0
    worst_dc_info = None
    fail_d_ge_2c_minus_1 = 0
    gap_types = Counter()
    middle_gap_samples = []

    g_cnt = 0
    for line in p.stdout:
        g_cnt += 1
        if g_cnt > max_graphs: break
        nn, adj = parse_g6(line)
        edges = [(u, v) for u in range(nn) for v in adj[u] if u < v]
        tested_e = 0
        for u, v in edges:
            if tested_e >= edges_per_g: break
            adj[u].remove(v); adj[v].remove(u)
            if not is_2conn(adj) or is_bipartite(adj):
                adj[u].add(v); adj[v].add(u)
                continue
            tested_e += 1
            gadgets += 1
            S = path_spectrum(adj, u, v)
            adj[u].add(v); adj[v].add(u)
            runs = solid_runs(S)
            # Best solid sub-interval [c, d] maximizing d/c
            best_c, best_d = max(runs, key=lambda r: r[1] / r[0])
            ratio = best_d / best_c
            if ratio < worst_dc_ratio:
                worst_dc_ratio = ratio
                worst_dc_info = (best_c, best_d, S, line.strip())
            if best_d < 2 * best_c - 1:
                fail_d_ge_2c_minus_1 += 1
            # Classify internal gaps (lengths L in (S[0], S[-1]) missing from S)
            Sset = set(S)
            gaps = [L for L in range(S[0] + 1, S[-1]) if L not in Sset]
            if not gaps:
                gap_types["NO_GAPS"] += 1
            else:
                has_mid = any(L > S[0] + 2 and L < S[-1] - 1 for L in gaps)
                if has_mid:
                    gap_types["HAS_MIDDLE_GAP"] += 1
                    if len(middle_gap_samples) < 3:
                        middle_gap_samples.append((S, gaps, line.strip()))
                else:
                    gap_types["ONLY_EDGE_GAPS"] += 1
    p.terminate()
    print(f"n={n:2d} ({' '.join(flags):5s}, gadgets={gadgets:3d}): worst solid d/c = {worst_dc_ratio:.3f}, fail(d<2c-1)={fail_d_ge_2c_minus_1}/{gadgets}")
    print(f"   worst gadget: [c,d]=[{worst_dc_info[0]},{worst_dc_info[1]}], S={worst_dc_info[2]}")
    print(f"   gap breakdown: {dict(gap_types)}")
    if middle_gap_samples:
        print(f"   SAMPLE middle gap: S={middle_gap_samples[0][0]}, gaps={middle_gap_samples[0][1]}")

print("=== SIGNAL #1 (WORST SOLID SUB-INTERVAL d/c) & SIGNAL #4 (FORBIDDEN MIDDLE GAPS) ===")
run_discovery(10, ["-f"], max_graphs=10, edges_per_g=15)
run_discovery(12, ["-f"], max_graphs=20, edges_per_g=10)
run_discovery(14, ["-f"], max_graphs=40, edges_per_g=6)
run_discovery(16, ["-f"], max_graphs=60, edges_per_g=4)
run_discovery(18, ["-t", "-f"], max_graphs=60, edges_per_g=3)

# SIGNAL #2: Ear-decomposition monotone potential test on n=14 (-f)
print("\n=== SIGNAL #2 (EAR-DECOMPOSITION MONOTONE POTENTIAL ON n=14 C4-FREE NON-BIPARTITE) ===")
cmd = ["nauty-geng", "-c", "-d3", "-D3", "-f", "14"]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
ear_steps_total = 0
len_inc_steps = 0
run_inc_steps = 0
zero_growth_streaks = Counter()
for g_idx, line in enumerate(p.stdout):
    if g_idx >= 25: break
    nn, adj = parse_g6(line)
    # Pick first edge (u,v) where H = K - uv is 2-conn non-bipartite
    for u in range(nn):
        found = False
        for v in list(adj[u]):
            if v <= u: continue
            adj[u].remove(v); adj[v].remove(u)
            if not is_2conn(adj) or is_bipartite(adj):
                adj[u].add(v); adj[v].add(u)
                continue
            # Build an open ear decomposition starting from a cycle C0 containing u and v!
            # Find a shortest u-v path P1, then a disjoint u-v path P2 via BFS/DFS
            # Quickest: find 2 internally disjoint u-v paths
            # BFS shortest u-v path P1
            par = {u: None}
            q = [u]
            for x in q:
                if x == v: break
                for y in adj[x]:
                    if y not in par:
                        par[y] = x; q.append(y)
            P1 = []
            cur = v
            while cur is not None:
                P1.append(cur); cur = par[cur]
            P1.reverse()
            forb1 = set(P1[1:-1])
            par2 = {u: None}
            q2 = [u]
            for x in q2:
                if x == v: break
                for y in adj[x]:
                    if y not in par2 and y not in forb1:
                        par2[y] = x; q2.append(y)
            if v not in par2:
                adj[u].add(v); adj[v].add(u)
                continue
            P2 = []
            cur = v
            while cur is not None:
                P2.append(cur); cur = par2[cur]
            P2.reverse()

            # H_cur starts as C0 = P1 U P2
            H_adj = [set() for _ in range(nn)]
            in_H = set(P1) | set(P2)
            H_edges = set()
            for path in (P1, P2):
                for i in range(len(path) - 1):
                    a, b = path[i], path[i+1]
                    H_adj[a].add(b); H_adj[b].add(a)
                    H_edges.add((min(a,b), max(a,b)))

            prev_S = path_spectrum(H_adj, u, v)
            prev_run = max(d - c + 1 for c, d in solid_runs(prev_S))
            streak = 0
            # Add ears until all edges of H are added!
            all_H_edges = {(min(a,b), max(a,b)) for a in range(nn) for b in adj[a] if a < b}
            while len(H_edges) < len(all_H_edges):
                # Find an ear: either a chord between two vertices of in_H, or a path leaving in_H and returning to in_H
                ear_edges = []
                # First check chords
                chord = None
                for a in in_H:
                    for b in adj[a]:
                        if b in in_H and (min(a,b), max(a,b)) not in H_edges:
                            chord = (a, b); break
                    if chord: break
                if chord:
                    ear_edges = [chord]
                else:
                    # Find vertex x in in_H with neighbor y not in in_H, BFS from y outside in_H back to in_H \ {x}
                    for x in in_H:
                        for y in adj[x]:
                            if y not in in_H:
                                # BFS in adj avoiding in_H except returning to in_H \ {x}
                                ep = {y: x}
                                eq = [y]
                                hit = None
                                for cur in eq:
                                    for nxt in adj[cur]:
                                        if nxt == x and cur == y: continue
                                        if nxt in in_H and nxt != x:
                                            ep[nxt] = cur; hit = nxt; break
                                        elif nxt not in in_H and nxt not in ep:
                                            ep[nxt] = cur; eq.append(nxt)
                                    if hit is not None: break
                                if hit is not None:
                                    cur = hit
                                    while cur != x:
                                        ear_edges.append((ep[cur], cur))
                                        cur = ep[cur]
                                    break
                        if ear_edges: break
                if not ear_edges:
                    break
                for a, b in ear_edges:
                    H_adj[a].add(b); H_adj[b].add(a)
                    in_H.add(a); in_H.add(b)
                    H_edges.add((min(a,b), max(a,b)))
                cur_S = path_spectrum(H_adj, u, v)
                cur_run = max(d - c + 1 for c, d in solid_runs(cur_S))
                ear_steps_total += 1
                if len(cur_S) > len(prev_S):
                    len_inc_steps += 1
                    zero_growth_streaks[streak] += 1
                    streak = 0
                else:
                    streak += 1
                if cur_run > prev_run:
                    run_inc_steps += 1
                prev_S, prev_run = cur_S, cur_run
            adj[u].add(v); adj[v].add(u)
            found = True
            break
        if found: break
p.terminate()
print(f"Total ear steps={ear_steps_total}: |S| grew on {len_inc_steps}/{ear_steps_total} ({100*len_inc_steps/max(1,ear_steps_total):.1f}%), solid_run grew on {run_inc_steps}/{ear_steps_total} ({100*run_inc_steps/max(1,ear_steps_total):.1f}%)")
print(f"Zero-growth streaks before |S| increases: {dict(sorted(zero_growth_streaks.items()))}")
