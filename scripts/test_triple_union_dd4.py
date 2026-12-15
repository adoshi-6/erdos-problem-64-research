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

def has_2_subdivision(adj):
    """
    Check if cubic graph G contains a 2-subdivision of a multigraph with delta >= 3 (DD4, j=1):
    Equivalent to a nonempty independent set A (branch vertices, deg 3 in H) and B disjoint from A
    such that every a in A has all 3 neighbors in B, and every b in B has >= 2 neighbors in A
    (Wait: if b has 3 neighbors in A, in a 2-subdivision b can only subdivide ONE edge, so b can only
    serve 2 of its 3 neighbors in A! Exact encoding via SAT:
    For each vertex v: a_v (v in A), and for each edge e=(u,v): used_e (e in H).
    If a_v=1 then all 3 incident edges have used_e=1 (and neighbor has a_u=0).
    If a_v=0 then either 0 incident edges have used_e=1, OR exactly 2 incident edges have used_e=1 and both endpoints have a_u=1!)
    """
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    eid = {e: i + 1 + n for i, e in enumerate(edges)}
    s = Cadical153()
    # Nonempty A
    s.add_clause([v + 1 for v in range(n)])
    # A is independent
    for u, v in edges:
        s.add_clause([-(u + 1), -(v + 1)])
    for v in range(n):
        inc = [eid[(min(v, u), max(v, u))] for u in adj[v]]
        av = v + 1
        # If av = 1 => all 3 incident edges used
        for e in inc:
            s.add_clause([-av, e])
        # If av = 0 => sum(inc) in {0, 2}: forbid sum=1 and sum=3!
        # Forbid sum=3: [-av -> not(e0 & e1 & e2)] => [av, -e0, -e1, -e2]
        e0, e1, e2 = inc
        s.add_clause([av, -e0, -e1, -e2])
        # Forbid sum=1: [-av -> not(e0 & -e1 & -e2)] => [av, -e0, e1, e2] etc.
        s.add_clause([av, -e0, e1, e2])
        s.add_clause([av, e0, -e1, e2])
        s.add_clause([av, e0, e1, -e2])
    # If an edge e=(u,v) is used, at least one endpoint is in A (and since A is indep, exactly one!)
    for (u, v), ev in eid.items():
        s.add_clause([-ev, u + 1, v + 1])
    res = s.solve()
    s.delete()
    return res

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
            if d > mx: continue
            for w in adj[u]:
                if w == s0 and d in target_lens and path[1] < u:
                    edges = frozenset((min(path[i], path[(i+1)%d]), max(path[i], path[(i+1)%d])) for i in range(d))
                    if edges not in seen:
                        seen.add(edges)
                        cycles.append((d, edges))
                elif w > s0 and not (mask & (1 << w)) and d < mx:
                    stack.append((w, u, mask | (1 << w), path + [w]))
    return cycles

def edgeset_has_pow2(u_edges, n, pows=(4, 8, 16)):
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
            if d == mx: continue
            for w in adj[u]:
                if w == s0 and d in pows_set and prev != s0:
                    return True
                elif w > s0 and not (mask & (1 << w)):
                    stack.append((w, u, mask | (1 << w), d + 1))
    return False

def test_n(n, flags, odd_targets, max_graphs=30):
    cmd = ["wsl", "-d", "Debian", "nauty-geng", "-c", "-d3", "-D3"] + flags + [str(n)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    tested = 0
    dd4_free_cnt = 0
    triple_sat = 0
    triple_sat_and_dd4_free = 0
    sample = None

    for line in p.stdout:
        nn, adj = parse_g6(line)
        if not is_3conn(adj): continue
        tested += 1
        if tested > max_graphs: break
        dd4_free = not has_2_subdivision(adj)
        if dd4_free:
            dd4_free_cnt += 1

        all_edges = [(u, v) for u in range(nn) for v in adj[u] if u < v]
        cycs = find_all_cycles_of_lens(adj, odd_targets)
        edge_to_cycs = {e: [] for e in all_edges}
        for ci, (clen, cedges) in enumerate(cycs):
            for e in cedges:
                edge_to_cycs[e].append(ci)
        if any(len(v) == 0 for v in edge_to_cycs.values()):
            continue

        s = Cadical153()
        for e, clist in edge_to_cycs.items():
            s.add_clause([ci + 1 for ci in clist])
        cegar = 0
        while s.solve() and cegar < 600:
            cegar += 1
            model = set(l for l in s.get_model() if l > 0)
            chosen = [ci for ci in range(len(cycs)) if (ci + 1) in model]
            # Check pairs first (faster pruning!), then triples!
            bad = None
            m = len(chosen)
            for i in range(m):
                for j in range(i + 1, m):
                    if edgeset_has_pow2(cycs[chosen[i]][1] | cycs[chosen[j]][1], nn):
                        bad = (chosen[i], chosen[j])
                        break
                if bad: break
            if bad is None:
                for i in range(m):
                    for j in range(i + 1, m):
                        u2 = cycs[chosen[i]][1] | cycs[chosen[j]][1]
                        for k in range(j + 1, m):
                            if edgeset_has_pow2(u2 | cycs[chosen[k]][1], nn):
                                bad = (chosen[i], chosen[j], chosen[k])
                                break
                        if bad: break
                    if bad: break
            if bad is None:
                triple_sat += 1
                if dd4_free:
                    triple_sat_and_dd4_free += 1
                if sample is None:
                    sample = (line.strip(), dd4_free, len(chosen), [cycs[ci][0] for ci in chosen])
                break
            else:
                s.add_clause([-(x + 1) for x in bad])
        s.delete()
    p.terminate()
    print(f"n={n:2d} ({' '.join(flags):5s}, tested={tested:2d}): DD4(j=1)-free={dd4_free_cnt:2d}/{tested}, TRIPLE-union-P2-free SAT={triple_sat:2d}/{tested}, BOTH={triple_sat_and_dd4_free:2d}/{tested}")
    if sample:
        print(f"   SAMPLE TRIPLE-SAT: g6={sample[0]}, DD4_free={sample[1]}, #cycs={sample[2]}, lens={sample[3]}")

test_n(12, ["-f"], {3, 5, 9}, max_graphs=8)
test_n(14, ["-f"], {3, 5, 9}, max_graphs=36)
test_n(16, ["-f"], {3, 5, 9}, max_graphs=25)
test_n(18, ["-t", "-f"], {3, 5, 9}, max_graphs=25)
