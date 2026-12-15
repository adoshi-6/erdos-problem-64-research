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

def has_path_in_targets(adj, s, t, forb_mask, targets):
    mx = max(targets)
    st = [(s, forb_mask | (1 << s), 0)]
    while st:
        x, mk, d = st.pop()
        if d >= mx:
            continue
        for w in adj[x]:
            if w == t:
                if (d + 1) in targets:
                    return True
            elif not (mk & (1 << w)):
                st.append((w, mk | (1 << w), d + 1))
    return False

def test_n(n, flags, targets):
    cmd = ["nauty-geng", "-c", "-d3", "-D3"] + flags + [str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    g3 = 0
    total_rem = 0
    fail_1use_edges = 0
    graphs_all_1use_fail = 0
    graphs_any_1use_fail = 0
    max_fail_frac = 0.0
    max_fail_info = None

    for line in p.stdout:
        nn, adj = parse_g6(line)
        if not is_3conn(adj):
            continue
        g3 += 1
        rem_edges = []
        for u in range(nn):
            for v in adj[u]:
                if v <= u: continue
                if adj[u] & adj[v]: continue
                a, b = [w for w in adj[u] if w != v]
                c, d = [w for w in adj[v] if w != u]
                if len({a, b, c, d}) < 4 or (b in adj[a]) or (d in adj[c]):
                    continue
                # Check if G - {u,v} + {ab,cd} is 3-connected? (Or just simple cubic!)
                rem_edges.append((u, v, a, b, c, d))
        if not rem_edges:
            continue
        fails = 0
        for (u, v, a, b, c, d) in rem_edges:
            total_rem += 1
            forb = (1 << u) | (1 << v)
            ok = has_path_in_targets(adj, a, b, forb, targets) or has_path_in_targets(adj, c, d, forb, targets)
            if not ok:
                fails += 1
                fail_1use_edges += 1
        if fails > 0:
            graphs_any_1use_fail += 1
            frac = fails / len(rem_edges)
            if frac > max_fail_frac:
                max_fail_frac = frac
                max_fail_info = (fails, len(rem_edges), line.strip())
        if fails == len(rem_edges):
            graphs_all_1use_fail += 1

    p.terminate()
    print(f"n={n:2d} ({' '.join(flags):5s}): 3-conn={g3:4d}, total_rem={total_rem:5d}, fail_1use={fail_1use_edges:4d} ({100*fail_1use_edges/max(1,total_rem):.2f}%)")
    print(f"   graphs_any_fail={graphs_any_1use_fail}/{g3}, graphs_ALL_fail={graphs_all_1use_fail}/{g3}, max_fail_frac={max_fail_frac:.3f} {max_fail_info}")

test_n(10, ["-f"], {6})
test_n(12, ["-f"], {6})
test_n(14, ["-f"], {6})
test_n(16, ["-f"], {6, 14})
test_n(18, ["-t", "-f"], {6, 14})
