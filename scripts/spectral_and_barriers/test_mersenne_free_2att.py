import subprocess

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

def is_2conn(adj):
    n = len(adj)
    for cut in range(n):
        start = 0 if cut != 0 else 1
        vis = {cut, start}; q = [start]
        for u in q:
            for v in adj[u]:
                if v not in vis: vis.add(v); q.append(v)
        if len(vis) < n: return False
    return True

def path_spectrum(adj, u, v):
    spec = set()
    stack = [(u, 1 << u, 0)]
    while stack:
        curr, mask, d = stack.pop()
        for y in adj[curr]:
            if y == v: spec.add(d + 1)
            elif not (mask & (1 << y)): stack.append((y, mask | (1 << y), d + 1))
    return sorted(spec)

def scan(n, flags, max_g=2000):
    cmd = ["nauty-geng", "-c", "-d3", "-D3"] + flags + [str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    mers = {3, 7, 15, 31}
    total_2att = 0
    mers_free = 0
    samples = []
    g_cnt = 0
    for line in p.stdout:
        g_cnt += 1
        if g_cnt > max_g: break
        nn, adj = parse_g6(line)
        edges = [(u, v) for u in range(nn) for v in adj[u] if u < v]
        for u, v in edges:
            adj[u].remove(v); adj[v].remove(u)
            if not is_2conn(adj):
                adj[u].add(v); adj[v].add(u)
                continue
            total_2att += 1
            S = path_spectrum(adj, u, v)
            adj[u].add(v); adj[v].add(u)
            if not (set(S) & mers):
                mers_free += 1
                if len(samples) < 3:
                    samples.append((line.strip(), (u, v), S))
    p.terminate()
    print(f"n={n:2d} ({' '.join(flags):5s}, K={g_cnt:4d}): 2-conn 2-att={total_2att:5d}, MERSENNE-FREE={mers_free}")
    for s in samples:
        print(f"   SAMPLE: g6={s[0]}, uv={s[1]}, S={s[2]}")

scan(10, ["-f"])
scan(12, ["-f"])
scan(14, ["-f"])
scan(16, ["-f"])
scan(18, ["-t", "-f"], max_g=200)
