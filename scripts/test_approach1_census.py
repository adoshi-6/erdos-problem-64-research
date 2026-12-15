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
                adj[i].add(j)
                adj[j].add(i)
            idx += 1
    return n, adj

def has_cycle_len(adj, target, forbid_edge=None):
    n = len(adj)
    for s0 in range(n):
        stack = [(s0, -1, 1 << s0, 0)]
        while stack:
            u, prev, mask, d = stack.pop()
            if d == target - 1:
                for y in adj[u]:
                    if y == s0 and prev != s0:
                        if forbid_edge and ((u == forbid_edge[0] and y == forbid_edge[1]) or (u == forbid_edge[1] and y == forbid_edge[0])):
                            continue
                        return True
                continue
            for y in adj[u]:
                if forbid_edge and ((u == forbid_edge[0] and y == forbid_edge[1]) or (u == forbid_edge[1] and y == forbid_edge[0])):
                    continue
                if y > s0 and not (mask & (1 << y)):
                    stack.append((y, u, mask | (1 << y), d + 1))
    return False

def path_spectrum(adj, u, v):
    """Exact set of lengths of all simple u-v paths in adj (edge uv already removed)."""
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

def longest_solid_run(S):
    if not S: return 0
    best = cur = 1
    for i in range(1, len(S)):
        if S[i] == S[i - 1] + 1:
            cur += 1
            if cur > best: best = cur
        else:
            cur = 1
    return best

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
                    col[v] = 1 - col[u]
                    q.append(v)
                elif col[v] == col[u]:
                    return False
    return True

def run_census(n, geng_flags, max_graphs=None):
    cmd = ["nauty-geng", "-c", "-d3", "-D3"] + geng_flags + [str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    gadgets = 0
    nonbip_gadgets = 0
    no_mersenne = []
    no_mersenne_7_15_31 = []
    no_near_mersenne = []
    min_ratio = 999.0
    max_ratio = 0.0
    garcia_fail = 0
    runs = Counter()
    mersennes_all = {3, 7, 15, 31}
    mersennes_big = {7, 15, 31}
    near_mersennes = {5, 6, 7, 13, 14, 15, 29, 30, 31}

    g_cnt = 0
    for line in p.stdout:
        g_cnt += 1
        if max_graphs and g_cnt > max_graphs:
            break
        nn, adj = parse_g6(line)
        # Quick filter: if K has >1 edge-disjoint C4, deleting 1 edge can't kill all C4!
        # Check every edge e=(u,v) (up to symmetry, or all edges for small n)
        edges = [(u, v) for u in range(nn) for v in adj[u] if u < v]
        for u, v in edges:
            if has_cycle_len(adj, 4, (u, v)):
                continue
            if has_cycle_len(adj, 8, (u, v)):
                continue
            # H = K - uv is {C4, C8}-free!
            adj[u].remove(v); adj[v].remove(u)
            bip = is_bipartite(adj)
            S = path_spectrum(adj, u, v)
            adj[u].add(v); adj[v].add(u)
            if not S:
                continue
            gadgets += 1
            if not bip:
                nonbip_gadgets += 1
            a, b = S[0], S[-1]
            ratio = b / a
            if ratio < min_ratio: min_ratio = ratio
            if ratio > max_ratio: max_ratio = ratio
            if b < 2 * a + 1:
                garcia_fail += 1
            run = longest_solid_run(S)
            runs[run] += 1
            Sset = set(S)
            if not (Sset & mersennes_all):
                no_mersenne.append((n, bip, S))
            if not (Sset & mersennes_big):
                no_mersenne_7_15_31.append((n, bip, S))
            if not (Sset & near_mersennes):
                no_near_mersenne.append((n, bip, S))
    p.terminate()
    print(f"n={n:2d} (flags={' '.join(geng_flags):6s}, K_scanned={g_cnt:4d}): {{C4,C8}}-free gadgets={gadgets:4d} (nonbip={nonbip_gadgets:4d})")
    if gadgets > 0:
        print(f"   ratio max/min in [{min_ratio:.3f}, {max_ratio:.3f}], garcia_fail(b<=2a)={garcia_fail}/{gadgets}")
        print(f"   no {{3,7,15,31}}={len(no_mersenne)}, no {{7,15,31}}={len(no_mersenne_7_15_31)}, no near-Mersenne={len(no_near_mersenne)}")
        print(f"   longest solid run dist: {dict(sorted(runs.items()))}")
        if no_mersenne:
            print(f"   SAMPLE no-{{3,7,15,31}}: {no_mersenne[:3]}")
        if no_mersenne_7_15_31:
            print(f"   SAMPLE no-{{7,15,31}}:   {no_mersenne_7_15_31[:3]}")

run_census(18, ["-f"])
run_census(20, ["-t", "-f"])
