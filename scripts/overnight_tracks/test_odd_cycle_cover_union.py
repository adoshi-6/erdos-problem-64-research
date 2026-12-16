import subprocess
from pysat.solvers import Cadical153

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

def find_all_cycles_of_lens(adj, target_lens):
    n = len(adj)
    mx = max(target_lens)
    cycles = []
    seen = set()
    for s0 in range(n):
        stack = [(s0, -1, 1 << s0, [s0])]
        while stack:
            u, prev, mask, path = stack.pop()
            d = len(path)
            if d > mx:
                continue
            for w in adj[u]:
                if w == s0 and d in target_lens and path[1] < u:
                    edges = frozenset((min(path[i], path[(i+1)%d]), max(path[i], path[(i+1)%d])) for i in range(d))
                    if edges not in seen:
                        seen.add(edges)
                        cycles.append((d, edges))
                elif w > s0 and not (mask & (1 << w)) and d < mx:
                    stack.append((w, u, mask | (1 << w), path + [w]))
    return cycles

def union_has_pow2(edges1, edges2, n, pows=(4, 8, 16)):
    u_edges = edges1 | edges2
    adj = [[] for _ in range(n)]
    for a, b in u_edges:
        adj[a].append(b); adj[b].append(a)
    mx = max(pows)
    pows_set = set(pows)
    for s0 in range(n):
        if not adj[s0]: continue
        stack = [(s0, -1, 1 << s0, 1)]
        while stack:
            u, prev, mask, d = stack.pop()
            if d == mx:
                continue
            for w in adj[u]:
                if w == s0 and d in pows_set and prev != s0:
                    return True
                elif w > s0 and not (mask & (1 << w)):
                    stack.append((w, u, mask | (1 << w), d + 1))
    return False

def test_n(n, flags, odd_targets, max_graphs=60):
    cmd = ["wsl", "-d", "Debian", "nauty-geng", "-c", "-d3", "-D3"] + flags + [str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    tested = 0
    sat_cnt = 0
    sample_sat = None

    for line in p.stdout:
        nn, adj = parse_g6(line)
        if not is_3conn(adj):
            continue
        tested += 1
        if tested > max_graphs:
            break
        all_edges = [(u, v) for u in range(nn) for v in adj[u] if u < v]
        cycs = find_all_cycles_of_lens(adj, odd_targets)
        # Check if every edge is in at least one cycle of odd_targets
        edge_to_cycs = {e: [] for e in all_edges}
        for ci, (clen, cedges) in enumerate(cycs):
            for e in cedges:
                edge_to_cycs[e].append(ci)
        if any(len(v) == 0 for v in edge_to_cycs.values()):
            continue

        # SAT: pick a subset of cycs covering every edge, such that NO pair (ci, cj) has union_has_pow2!
        s = Cadical153()
        for e, clist in edge_to_cycs.items():
            s.add_clause([ci + 1 for ci in clist])
        # Lazy CEGAR for pairwise union_has_pow2 (faster than O(|cycs|^2) upfront!)
        ok_sat = False
        while s.solve():
            model = set(l for l in s.get_model() if l > 0)
            chosen = [ci for ci in range(len(cycs)) if (ci + 1) in model]
            bad_pair = None
            for i in range(len(chosen)):
                for j in range(i + 1, len(chosen)):
                    c1, c2 = chosen[i], chosen[j]
                    if union_has_pow2(cycs[c1][1], cycs[c2][1], nn):
                        bad_pair = (c1, c2)
                        break
                if bad_pair:
                    break
            if bad_pair is None:
                ok_sat = True
                sat_cnt += 1
                if sample_sat is None:
                    sample_sat = (line.strip(), [cycs[ci][0] for ci in chosen], len(chosen))
                break
            else:
                s.add_clause([-(bad_pair[0] + 1), -(bad_pair[1] + 1)])
        s.delete()
    p.terminate()
    print(f"n={n:2d} ({' '.join(flags):5s}, tested={tested:3d}): pairwise-union-P2-free C_{{2^r+1}} edge-cover SAT = {sat_cnt}/{tested}")
    if sample_sat:
        print(f"   SAMPLE SAT: g6={sample_sat[0]}, #cycles={sample_sat[2]}, lens={sample_sat[1]}")

test_n(10, ["-f"], {3, 5, 9}, max_graphs=10)
test_n(12, ["-f"], {3, 5, 9}, max_graphs=20)
test_n(14, ["-f"], {3, 5, 9}, max_graphs=40)
test_n(16, ["-f"], {3, 5, 9}, max_graphs=40)
