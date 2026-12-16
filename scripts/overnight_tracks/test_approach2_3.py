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

def is_3conn(adj):
    n = len(adj)
    for a in range(n):
        for b in range(a + 1, n):
            start = 0 if a != 0 else (1 if b != 1 else 2)
            vis = {a, b, start}
            q = [start]
            for u in q:
                for v in adj[u]:
                    if v not in vis:
                        vis.add(v); q.append(v)
            if len(vis) < n:
                return False
    return True

def pair_spectrum_in_minus_y(adj, y, x1, x2):
    """Exact simple x1-x2 path lengths in G - y."""
    spec = set()
    forb = 1 << y
    stack = [(x1, forb | (1 << x1), 0)]
    while stack:
        u, mask, d = stack.pop()
        for w in adj[u]:
            if w == x2:
                spec.add(d + 1)
            elif not (mask & (1 << w)):
                stack.append((w, mask | (1 << w), d + 1))
    return sorted(spec)

def test_approaches(n):
    cmd = ["nauty-geng", "-c", "-d3", "-D3", "-f", str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    g3_cnt = 0
    # Approach 3 stats: for each vertex y in G, count how many of T12, T13, T23 hit {2, 6, 14} (i.e. 2^r - 2)
    t_hit_dist = Counter()
    min_t_hits_per_graph = Counter()
    # Approach 2 stats: for each removable edge e=uv (in no triangle), in G' = G - {u,v} + {ab, cd},
    # check if G' has a C_{2^r-1} using 1 of {ab,cd}, or C_{2^r-2} using both, or C_{2^r} using 0!
    bg_causes = Counter()
    bg_total_rem = 0

    for line in p.stdout:
        nn, adj = parse_g6(line)
        if not is_3conn(adj):
            continue
        g3_cnt += 1
        # Approach 3: check all vertices y
        min_hits = 99
        for y in range(nn):
            nbs = list(adj[y])
            T = [
                set(pair_spectrum_in_minus_y(adj, y, nbs[0], nbs[1])),
                set(pair_spectrum_in_minus_y(adj, y, nbs[0], nbs[2])),
                set(pair_spectrum_in_minus_y(adj, y, nbs[1], nbs[2])),
            ]
            hits = sum(1 for tset in T if (tset & {2, 6, 14}))
            t_hit_dist[hits] += 1
            if hits < min_hits:
                min_hits = hits
        min_t_hits_per_graph[min_hits] += 1

        # Approach 2: test first 3 non-triangle removable edges in G
        rem_tested = 0
        for u in range(nn):
            if rem_tested >= 3: break
            for v in list(adj[u]):
                if v <= u: continue
                if rem_tested >= 3: break
                # Check no triangle on uv
                if adj[u] & adj[v]: continue
                a, b = [w for w in adj[u] if w != v]
                c, d = [w for w in adj[v] if w != u]
                if len({a, b, c, d}) < 4 or (b in adj[a]) or (d in adj[c]):
                    continue
                # Build G' = (G - {u,v}) + {ab, cd}
                # Check if G has a C8 or C16 using: 0 of {u,v}, 1 of {a-u-b, c-v-d}, both {a-u-b, c-v-d}, or edge uv!
                rem_tested += 1
                bg_total_rem += 1
                # Count which mechanism produces a C8 or C16 in G relative to e=uv:
                # 0-use (avoids u,v): cycle of len 8 or 16 in G - {u,v}
                # 1-use (uses a-u-b avoiding v, or c-v-d avoiding u): a-b path of len 6 or 14 in G-{u,v} (so C7/C15 in G' using ab!)
                # 2-use (uses a-u-b and c-v-d): C6/C14 in G' using both ab and cd!
                # uv-use: u-v path of len 7 or 15 in G - uv!
                # Quick check of 1-use via pair_spectrum_in_minus_y on G-{u,v}:
                forb_uv = (1 << u) | (1 << v)
                def has_path(s, t, targets):
                    st = [(s, forb_uv | (1 << s), 0)]
                    mx = max(targets)
                    while st:
                        x, mk, dd = st.pop()
                        if dd >= mx: continue
                        for w in adj[x]:
                            if w == t:
                                if (dd + 1) in targets: return True
                            elif not (mk & (1 << w)):
                                st.append((w, mk | (1 << w), dd + 1))
                    return False
                has_1use = has_path(a, b, {6, 14}) or has_path(c, d, {6, 14})
                has_uv = False
                # check u-v path of len 7 or 15 in G - uv
                st = [(a, (1 << u) | (1 << a), 1), (b, (1 << u) | (1 << b), 1)]
                while st and not has_uv:
                    x, mk, dd = st.pop()
                    if dd >= 15: continue
                    for w in adj[x]:
                        if w == v:
                            if (dd + 1) in {7, 15}:
                                has_uv = True; break
                        elif not (mk & (1 << w)):
                            st.append((w, mk | (1 << w), dd + 1))
                bg_causes[(has_1use, has_uv)] += 1

    p.terminate()
    print(f"n={n:2d}: 3-conn C4-free cubic={g3_cnt:4d}")
    print(f"  [App 3] # of T_ij hitting {{2,6,14}} per vertex: {dict(sorted(t_hit_dist.items()))}")
    print(f"  [App 3] min hits per graph: {dict(sorted(min_t_hits_per_graph.items()))}")
    print(f"  [App 2] BG (has_1use_C_{{2^r-1}}, has_uv_C_{{2^r}}) over {bg_total_rem} rem edges: {dict(sorted(bg_causes.items()))}")

for n in [10, 12, 14, 16]:
    test_approaches(n)
