import subprocess

def parse_g6(s):
    bs = s.encode('ascii')
    n = bs[0] - 63
    adj = [[] for _ in range(n)]
    edges = []
    bits = []
    for b in bs[1:]:
        val = b - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
                edges.append((i, j))
            idx += 1
    return n, adj, edges

def is_2_degenerate(n, adj):
    deg = [len(a) for a in adj]
    q = [v for v in range(n) if deg[v] <= 2]
    removed = [False] * n
    for v in q:
        removed[v] = True
    cnt = len(q)
    while q:
        u = q.pop()
        for nb in adj[u]:
            if not removed[nb]:
                deg[nb] -= 1
                if deg[nb] <= 2:
                    removed[nb] = True
                    cnt += 1
                    q.append(nb)
    return cnt == n

def has_cycle_len(n, adj, L):
    if L > n:
        return False
    for s in range(n):
        st = [(s, 1, 1 << s)]
        while st:
            cur, d, mask = st.pop()
            if d == L:
                if s in adj[cur]:
                    return True
                continue
            for nb in adj[cur]:
                if nb > s and not (mask & (1 << nb)):
                    st.append((nb, d + 1, mask | (1 << nb)))
    return False

def all_simple_cycles(n, adj):
    cycs = []
    for s in range(n):
        st = [(s, [s], 1 << s)]
        while st:
            cur, p, mask = st.pop()
            for nb in adj[cur]:
                if nb == s and len(p) >= 3 and p[1] < p[-1]:
                    cycs.append(p)
                elif nb > s and not (mask & (1 << nb)):
                    st.append((nb, p + [nb], mask | (1 << nb)))
    return cycs

def interval_hits_pow2(r, s):
    lo, hi = 2 * r - s, 3 * r - 2 * s
    p = 4
    while p <= hi:
        if p >= lo:
            return True
        p *= 2
    return False

def has_valid_k2_orientation(n, adj, edges):
    cycs = all_simple_cycles(n, adj)
    m = len(edges)
    # Map directed edge (u, v) -> (edge_idx, dir_val: +1 if u<v else -1)
    eidx = {}
    for k, (u, v) in enumerate(edges):
        eidx[(u, v)] = (k, 1)
        eidx[(v, u)] = (k, -1)

    # Pre-encode cycles as lists of (edge_idx_prev, dir_prev_out, edge_idx_next, dir_next_out)
    # Vertex u = c[i] is a source on c iff u -> prev AND u -> next
    cyc_info = []
    # Also map each edge_idx to cycles whose max edge_idx is edge_idx (for early pruning!)
    cyc_at_edge = [[] for _ in range(m)]
    for c in cycs:
        r = len(c)
        verts_data = []
        max_e = -1
        for i in range(r):
            u = c[i]
            pv = c[(i - 1) % r]
            nv = c[(i + 1) % r]
            ep, dp = eidx[(u, pv)]
            en, dn = eidx[(u, nv)]
            verts_data.append((ep, dp, en, dn))
            if ep > max_e: max_e = ep
            if en > max_e: max_e = en
        cyc_at_edge[max_e].append((r, verts_data))

    orient = [0] * m
    out_d = [0] * n
    in_d = [0] * n

    def bt(k):
        if k == m:
            return True
        u, v = edges[k]
        # Try +1 (u -> v) and -1 (v -> u)
        for d in (1, -1):
            src, dst = (u, v) if d == 1 else (v, u)
            if out_d[src] >= 2 or in_d[dst] >= 2:
                continue
            orient[k] = d
            out_d[src] += 1
            in_d[dst] += 1
            ok = True
            for r, vdata in cyc_at_edge[k]:
                s = 0
                for ep, dp, en, dn in vdata:
                    if orient[ep] == dp and orient[en] == dn:
                        s += 1
                if interval_hits_pow2(r, s):
                    ok = False
                    break
            if ok and bt(k + 1):
                return True
            out_d[src] -= 1
            in_d[dst] -= 1
            orient[k] = 0
        return False

    return bt(0)

print("=== EXACT MAX EDGES OF 2-CONNECTED, 2-DEG, DELTA<=4, VALID K2-ORIENTED BLOCKS (n=5..14) ===")
for n in range(5, 15):
    m_hi = (3 * n) // 2 + 1
    m_lo = n
    best = None
    for m in range(m_hi, m_lo - 1, -1):
        # -C = biconnected, -f = C4-free, -D4 = Delta <= 4
        proc = subprocess.Popen(
            ["nauty-geng", "-q", "-C", "-f", "-D4", str(n), f"{m}:{m}"],
            stdout=subprocess.PIPE, text=True
        )
        hit = None
        tested_2deg = 0
        for line in proc.stdout:
            s = line.strip()
            nn, adj, edges = parse_g6(s)
            if not is_2_degenerate(nn, adj):
                continue
            if has_cycle_len(nn, adj, 8) or has_cycle_len(nn, adj, 16):
                continue
            tested_2deg += 1
            if has_valid_k2_orientation(nn, adj, edges):
                hit = (s, sorted(len(a) for a in adj), tested_2deg)
                proc.terminate()
                break
        proc.wait()
        if hit is not None:
            best = (m, hit)
            break
    if best:
        m, (g6, degs, tcnt) = best
        # Note: chaining this block at deg-2 vertices gives slope m / (n - 1)
        print(f"n={n:2d}: MAX VALID m = {m:2d} (block ratio m/(n-1) = {m/(n-1):.4f}, m/n = {m/n:.4f}) | degs={degs} | {g6}")
    else:
        print(f"n={n:2d}: NONE >= {m_lo}")
