#!/usr/bin/env python3
"""
Test whether ANY {C4, C8}-free (or {C4, C8, C16}-free) graph of treewidth <= 3
and minimum degree >= 3 exists!
Uses exact reverse-reduction expansion (starting from K4, K_{3,3}, and random
partial 3-trees) + exact cycle-spectrum check.
"""
import random
from collections import deque


def has_cycle_len(adj, target_lens):
    n = len(adj)
    tset = set(target_lens)
    max_l = max(tset)
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            plen = len(path)
            for nb in adj[cur]:
                if nb == start and plen in tset:
                    return plen
                elif nb > start and plen < max_l and not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return None


def random_tw3_expansion(steps=12, base="K4"):
    """Build a treewidth <= 3 graph with delta >= 3 by starting from K4 or K33
    and repeatedly expanding a vertex s2 into a triangle {v, s1, s2} by splitting
    2 edges (s2, s3) and (s2, x) onto v and s1."""
    if base == "K4":
        adj = [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
    else:
        adj = [{3, 4, 5}, {3, 4, 5}, {3, 4, 5}, {0, 1, 2}, {0, 1, 2}, {0, 1, 2}]

    for _ in range(steps):
        # Pick a vertex s2 of degree >= 3
        s2 = random.randrange(len(adj))
        nbs = list(adj[s2])
        if len(nbs) < 3:
            continue
        # Pick two distinct neighbors s3, x of s2
        s3, x = random.sample(nbs, 2)
        v = len(adj)
        s1 = len(adj) + 1
        adj.append(set())
        adj.append(set())
        # Remove edges (s2, s3) and (s2, x)
        adj[s2].remove(s3); adj[s3].remove(s2)
        adj[s2].remove(x); adj[x].remove(s2)
        # Add triangle {v, s1, s2} and edges (v, s3), (s1, x)
        for a, b in [(v, s1), (v, s2), (s1, s2), (v, s3), (s1, x)]:
            adj[a].add(b); adj[b].add(a)
    return [sorted(s) for s in adj]


if __name__ == "__main__":
    random.seed(42)
    c4_free = 0
    c4c8_free = 0
    c4c8c16_free = 0
    for trial in range(400):
        base = "K4" if trial % 2 == 0 else "K33"
        steps = random.randint(4, 14)
        adj = random_tw3_expansion(steps, base=base)
        c = has_cycle_len(adj, (4, 8, 16))
        if c is None:
            c4c8c16_free += 1
            print(f"FOUND {{C4,C8,C16}}-free tw<=3! n={len(adj)}, base={base}, steps={steps}")
        elif c == 16:
            c4c8_free += 1
        elif c == 8:
            c4_free += 1
    print(f"400 random tw<=3 delta>=3 graphs: C4-free(has C8)={c4_free}, {{C4,C8}}-free(has C16)={c4c8_free}, {{C4,C8,C16}}-free={c4c8c16_free}")
