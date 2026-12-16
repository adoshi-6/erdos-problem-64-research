#!/usr/bin/env python3
"""
Test 1: General delta>=3, tw<=3 graphs (mixed-degree + 2-edge-cuts + cut-vertices).
Builds mixed-degree tw<=3 graphs by:
  (a) Starting from K4, K_{3,3}, Q3, K_{2,m}-like 3-trees (all tw<=3, delta>=3)
      and applying vertex-to-triangle expansions on BOTH degree-3 AND degree>=4 vertices
      (splitting ANY 2 edges off a hub s2 onto v, s1 forming triangle {v, s1, s2}).
  (b) Gluing 2-attachment gadgets (built by deleting an edge from any tw<=3 gadget)
      across 2-edge-cuts or cut-vertices.
Tests whether ANY survives {C4, C8, C16, C32}!
"""
import random


def has_pow2_cycle(adj, targets=(4, 8, 16, 32)):
    n = len(adj)
    tset = set(targets)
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


def find_one_pow2_cycle(adj, p):
    n = len(adj)
    verts = list(range(n))
    random.shuffle(verts)
    for start in verts:
        stack = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            if len(path) == p:
                if start in adj[cur]:
                    return path
                continue
            for nb in adj[cur]:
                if not (mask & (1 << nb)):
                    stack.append((nb, path + [nb], mask | (1 << nb)))
    return None


def expand_any_vertex(adj, s2, edge_pair=None):
    """Expand ANY vertex s2 (degree >= 3) by splitting 2 edges (s2, s3) and (s2, x)
    onto new vertices v, s1 forming triangle {v, s1, s2}.
    Preserves tw <= 3, delta >= 3, and simplicity."""
    nbs = list(adj[s2])
    if len(nbs) < 3:
        return None
    if edge_pair is None:
        s3, x = random.sample(nbs, 2)
    else:
        s3, x = edge_pair
    v = len(adj)
    s1 = len(adj) + 1
    adj2 = [set(s) for s in adj] + [set(), set()]
    adj2[s2].remove(s3); adj2[s3].remove(s2)
    adj2[s2].remove(x); adj2[x].remove(s2)
    for a, b in [(v, s1), (v, s2), (s1, s2), (v, s3), (s1, x)]:
        adj2[a].add(b); adj2[b].add(a)
    return adj2


def build_mixed_tw3_bases():
    """Return several non-cubic, delta>=3, tw<=3 base graphs:
    1. W_4 (wheel on 5 verts, hub deg 4)
    2. W_5 (wheel on 6 verts, hub deg 5)
    3. K_{3,4} (tw=3, hubs deg 4)
    4. Two K4's joined at a cut-vertex? Wait: K4 + K4 sharing 1 vertex (deg 6 hub, tw=3)
    5. K4 + K4 joined by a 2-edge-cut (subdivide nothing, delete 1 edge from each, join: tw=3)
    """
    bases = []
    # W_4 (hub 0 adjacent to 1,2,3,4; rim 1-2-3-4-1)
    w4 = [{1,2,3,4}, {0,2,4}, {0,1,3}, {0,2,4}, {0,1,3}]
    bases.append(("W_4 (hub deg 4)", w4))

    # W_5 (hub 0 adjacent to 1..5; rim 1-2-3-4-5-1)
    w5 = [{1,2,3,4,5}, {0,2,5}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,1}]
    bases.append(("W_5 (hub deg 5)", w5))

    # K_{3,4} (3 hubs of deg 4, 4 vertices of deg 3, tw=3)
    k34 = [{3,4,5,6}, {3,4,5,6}, {3,4,5,6}, {0,1,2}, {0,1,2}, {0,1,2}, {0,1,2}]
    bases.append(("K_{3,4} (tw=3)", k34))

    # 2-edge-cut of two K4-e's (n=8, 2-connected cubic, tw=3)
    k4_2ec = [{1,2,4}, {0,2,3}, {0,1,3}, {1,2,7}, {0,5,6}, {4,6,7}, {4,5,7}, {3,5,6}]
    bases.append(("K4-e + K4-e (2-edge-cut)", k4_2ec))

    # Cut-vertex joining two K4-e's (n=9, hub deg 4 cut-vertex, tw=3)
    k4_cut = [{1,2,5,6}, {0,3,4}, {0,3,4}, {1,2,4}, {1,2,3}, {0,7,8}, {0,7,8}, {5,6,8}, {5,6,7}]
    bases.append(("K4-e +_c K4-e (cut-vertex)", k4_cut))

    return bases


if __name__ == "__main__":
    random.seed(99)
    for name, base in build_mixed_tw3_bases():
        max_min_p = 0
        found_free = 0
        for trial in range(120):
            adj = [set(s) for s in base]
            for step in range(18):
                p = has_pow2_cycle([sorted(s) for s in adj], (4, 8, 16, 32))
                if p is None:
                    found_free += 1
                    print(f"  [!] FOUND {{C4,C8,C16,C32}}-FREE from {name} at n={len(adj)}!", flush=True)
                    break
                if p > max_min_p:
                    max_min_p = p
                cyc = find_one_pow2_cycle([sorted(s) for s in adj], p)
                # Pick a vertex u on cyc and split ONE of its cycle edges + another edge
                idx = random.randrange(len(cyc))
                u = cyc[idx]
                c_prev = cyc[(idx - 1) % len(cyc)]
                c_next = cyc[(idx + 1) % len(cyc)]
                # Choose 2 edges of u to split (at least one on cyc)
                other_nbs = [w for w in adj[u] if w != c_prev]
                x = random.choice(other_nbs)
                adj = expand_any_vertex(adj, u, (c_prev, x))
        print(f"{name:28s}: 120 adversarial trials, found_free={found_free}, max_shortest_pow2={max_min_p}", flush=True)
