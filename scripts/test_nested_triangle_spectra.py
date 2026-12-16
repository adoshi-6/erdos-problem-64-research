#!/usr/bin/env python3
"""
Check the exact port-to-port path spectra S_K(p_i, p_j) of ALL C4-free
nested triangle-trees K on k = 1..7 expansions!
"""


def compute_3att_spectra(adj, ports):
    n = len(adj)
    res = {}
    for idx1 in range(3):
        for idx2 in range(idx1 + 1, 3):
            u, v = ports[idx1], ports[idx2]
            lens = set()
            vis = [False] * n
            vis[u] = True
            def dfs(cur, d):
                if cur == v:
                    lens.add(d)
                    return
                for nb in adj[cur]:
                    if not vis[nb]:
                        vis[nb] = True
                        dfs(nb, d + 1)
                        vis[nb] = False
            dfs(u, 0)
            res[(idx1, idx2)] = sorted(lens)
    return res


def has_c4(adj):
    n = len(adj)
    for a in range(n):
        for b in adj[a]:
            if b <= a: continue
            for c in adj[b]:
                if c == a: continue
                for d in adj[c]:
                    if d != b and d != a and d in adj[a]:
                        return True
    return False


def expand_3att(adj, ports, u):
    """Expand vertex u of 3-attachment gadget (ports have deg 2, internal have deg 3)
    into a triangle {u, v1, v2}. If u is a port, keep port on u."""
    n = len(adj)
    v1, v2 = n, n + 1
    adj2 = [set(s) for s in adj] + [set(), set()]
    ports2 = list(ports)
    if u in ports:
        # u has 2 internal neighbors + 1 external port
        nbs = list(adj[u])
        assert len(nbs) == 2
        # External port stays on u; move nbs[0] to v1, nbs[1] to v2
        adj2[u].remove(nbs[0]); adj2[nbs[0]].remove(u)
        adj2[u].remove(nbs[1]); adj2[nbs[1]].remove(u)
        for a, b in [(u, v1), (u, v2), (v1, v2), (v1, nbs[0]), (v2, nbs[1])]:
            adj2[a].add(b); adj2[b].add(a)
    else:
        nbs = list(adj[u])
        assert len(nbs) == 3
        adj2[u].remove(nbs[1]); adj2[nbs[1]].remove(u)
        adj2[u].remove(nbs[2]); adj2[nbs[2]].remove(u)
        for a, b in [(u, v1), (u, v2), (v1, v2), (v1, nbs[1]), (v2, nbs[2])]:
            adj2[a].add(b); adj2[b].add(a)
    return [sorted(s) for s in adj2], ports2


if __name__ == "__main__":
    # Start with k=1: single triangle {0, 1, 2}, ports = [0, 1, 2]
    frontier = [([[1, 2], [0, 2], [0, 1]], [0, 1, 2])]
    for k in range(1, 7):
        print(f"\n=== k = {k} expansions (n = {2*k+1} vertices), count = {len(frontier)} ===")
        seen_specs = set()
        c4free_specs = set()
        for adj, ports in frontier:
            sp = compute_3att_spectra(adj, ports)
            key = tuple(sorted(tuple(v) for v in sp.values()))
            seen_specs.add(key)
            if not has_c4(adj):
                c4free_specs.add(key)
        print(f"  Distinct spectra (all): {len(seen_specs)}, (C4-free): {len(c4free_specs)}")
        for key in sorted(c4free_specs)[:5]:
            print(f"    C4-free spec: {key}")
        # Expand to k+1 (keep unique canonical specs to avoid blowup)
        if k < 6:
            nxt_frontier = []
            seen_next = set()
            for adj, ports in frontier:
                for u in range(len(adj)):
                    adj2, ports2 = expand_3att(adj, ports, u)
                    sp2 = compute_3att_spectra(adj2, ports2)
                    key2 = (has_c4(adj2), tuple(sorted(tuple(v) for v in sp2.values())))
                    if key2 not in seen_next:
                        seen_next.add(key2)
                        nxt_frontier.append((adj2, ports2))
            frontier = nxt_frontier
