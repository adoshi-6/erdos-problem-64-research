#!/usr/bin/env python3
"""
Dissect WHY Coxeter - e (n=28, {C4,C8}-free, non-Hamiltonian) achieves
solid step-2 odd interval [7, 25] (ratio 3.57) and even interval [12, 26] (ratio 2.17),
while M14 (n=14, C4-free with C8) has a hole at 7.

Tests:
1. Single-bridge and 2-bridge detours off a longest u-v path P*.
2. Single-detour reconfiguration graph (changing one subpath/arc at a time)
   on Petersen - e (n=10), Heawood - e (n=14), M14 (n=14), and Coxeter - e (n=28).
3. Shortest-path P_min expansion: how far can we grow P_min by +1/+2 moves?
"""
from collections import deque


def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [[] for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
            idx += 1
    return adj


def build_coxeter_minus_e():
    adj = [set() for _ in range(28)]
    for i in range(7):
        a, b, c, d = i, 7 + i, 14 + i, 21 + i
        adj[d].update([a, b, c])
        adj[a].add(d); adj[b].add(d); adj[c].add(d)
        a2 = (i + 1) % 7
        adj[a].add(a2); adj[a2].add(a)
        b2 = 7 + (i + 2) % 7
        adj[b].add(b2); adj[b2].add(b)
        c2 = 14 + (i + 3) % 7
        adj[c].add(c2); adj[c2].add(c)
    adj[0].remove(21)
    adj[21].remove(0)
    return [sorted(s) for s in adj], 0, 21


def build_petersen_minus_e():
    adj = [set() for _ in range(10)]
    for i in range(5):
        adj[i].add((i + 1) % 5); adj[(i + 1) % 5].add(i)
        adj[5 + i].add(5 + (i + 2) % 5); adj[5 + (i + 2) % 5].add(5 + i)
        adj[i].add(5 + i); adj[5 + i].add(i)
    adj[0].remove(5); adj[5].remove(0)
    return [sorted(s) for s in adj], 0, 5


def build_heawood_minus_e():
    adj = [set() for _ in range(14)]
    for i in range(14):
        adj[i].add((i + 1) % 14); adj[(i + 1) % 14].add(i)
    for i in range(0, 14, 2):
        j = (i + 5) % 14
        adj[i].add(j); adj[j].add(i)
    adj[0].remove(1); adj[1].remove(0)
    return [sorted(s) for s in adj], 0, 1


def build_m14():
    adj = parse_g6("M?AAD?WoR_AoJ?Ag?")
    # Find an edge whose removal gives hole at 7
    for u in range(len(adj)):
        for v in adj[u]:
            if u < v:
                adj2 = [list(nb) for nb in adj]
                adj2[u].remove(v)
                adj2[v].remove(u)
                return adj2, u, v
    return adj, 0, 1


def find_longest_path(adj, u, v):
    n = len(adj)
    best = []
    vis = [False] * n
    vis[u] = True
    path = [u]

    def dfs(curr):
        nonlocal best
        if curr == v:
            if len(path) > len(best):
                best = list(path)
            return
        # Prune if even visiting all remaining vertices can't beat best
        if len(path) + (n - sum(vis)) <= len(best):
            return
        for nb in adj[curr]:
            if not vis[nb]:
                vis[nb] = True
                path.append(nb)
                dfs(nb)
                path.pop()
                vis[nb] = False

    dfs(u)
    return best


def analyze_pstar_bridges(name, adj, u, v):
    n = len(adj)
    P = find_longest_path(adj, u, v)
    L = len(P) - 1
    pos = {x: i for i, x in enumerate(P)}
    P_set = set(P)

    # Identify chords and non-trivial bridges
    chords = []
    for i, x in enumerate(P):
        for y in adj[x]:
            if y in P_set:
                j = pos[y]
                if j > i + 1:
                    chords.append((i, j))

    # Non-trivial bridges: connected components of H - V(P)
    rem = [x for x in range(n) if x not in P_set]
    vis = set()
    bridges = []
    for r in rem:
        if r in vis:
            continue
        comp = []
        q = deque([r])
        vis.add(r)
        atts = set()
        while q:
            x = q.popleft()
            comp.append(x)
            for y in adj[x]:
                if y in P_set:
                    atts.add(pos[y])
                elif y not in vis:
                    vis.add(y)
                    q.append(y)
        bridges.append((comp, sorted(atts)))

    # 1-bridge / 1-chord detour lengths
    one_detour = {L}
    for (i, j) in chords:
        one_detour.add(L - (j - i) + 1)

    for (comp, atts) in bridges:
        comp_set = set(comp)
        for idx1 in range(len(atts)):
            for idx2 in range(idx1 + 1, len(atts)):
                i, j = atts[idx1], atts[idx2]
                vi, vj = P[i], P[j]
                # Find all simple paths from vi to vj with internal vertices in comp_set
                stack = [(vi, {vi}, 0)]
                while stack:
                    cur, seen, d = stack.pop()
                    for nb in adj[cur]:
                        if nb == vj and d >= 1:
                            one_detour.add(L - (j - i) + (d + 1))
                        elif nb in comp_set and nb not in seen:
                            stack.append((nb, seen | {nb}, d + 1))

    # Crossing-chord 2-detour lengths
    two_detour = set(one_detour)
    # Two disjoint chords (a,b) and (c,d) with b <= c
    for idx1 in range(len(chords)):
        a, b = chords[idx1]
        for idx2 in range(idx1 + 1, len(chords)):
            c, d = chords[idx2]
            if b <= c:
                two_detour.add(L - (b - a) + 1 - (d - c) + 1)
            elif d <= a:
                two_detour.add(L - (b - a) + 1 - (d - c) + 1)
            elif a < c < b < d:
                # Crossing: u -> a -> b (back to) c -> d -> v
                # length = a + 1 + (b - c) + 1 + (L - d)
                two_detour.add(a + 2 + (b - c) + (L - d))
            elif c < a < d < b:
                two_detour.add(c + 2 + (d - a) + (L - b))

    # Full spectrum
    full = set()
    vis_f = [False] * n
    vis_f[u] = True
    def dfs_f(cur, d):
        if cur == v:
            full.add(d)
            return
        for nb in adj[cur]:
            if not vis_f[nb]:
                vis_f[nb] = True
                dfs_f(nb, d + 1)
                vis_f[nb] = False
    dfs_f(u, 0)

    print(f"\n=== {name} (n={n}, L={L}, |H-P*|={len(rem)}) ===", flush=True)
    print(f"  chords ({len(chords)}): {chords}", flush=True)
    print(f"  bridges ({len(bridges)}): {[(len(c), a) for c, a in bridges]}", flush=True)
    print(f"  1-detour off P* ({len(one_detour)}): {sorted(one_detour)}", flush=True)
    print(f"  2-chord  off P* ({len(two_detour)}): {sorted(two_detour)}", flush=True)
    print(f"  FULL S_H        ({len(full)}): {sorted(full)}", flush=True)
    missing_from_2 = sorted(full - two_detour)
    print(f"  In FULL but not 2-chord: {missing_from_2}", flush=True)


if __name__ == "__main__":
    for name, builder in [
        ("Petersen - e", build_petersen_minus_e),
        ("Heawood - e", build_heawood_minus_e),
        ("M14 (hole at 7)", build_m14),
        ("Coxeter - e", build_coxeter_minus_e),
    ]:
        adj, u, v = builder()
        analyze_pstar_bridges(name, adj, u, v)
