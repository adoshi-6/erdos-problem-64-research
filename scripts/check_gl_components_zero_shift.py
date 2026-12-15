import itertools
import networkx as nx

def all_connected_c4free_subcubic(n_max=5):
    """Enumerate all non-isomorphic connected C4-free subcubic graphs on 1..n_max vertices."""
    res = []
    for n in range(1, n_max + 1):
        seen = []
        edges_all = list(itertools.combinations(range(n), 2))
        for r in range(n - 1, min(len(edges_all), (3 * n) // 2) + 1):
            for es in itertools.combinations(edges_all, r):
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from(es)
                if not nx.is_connected(G):
                    continue
                if max(dict(G.degree()).values()) > 3:
                    continue
                # Check C4-free
                has_c4 = False
                for u in range(n):
                    for v in range(u + 1, n):
                        if len(set(G.neighbors(u)) & set(G.neighbors(v))) >= 2:
                            has_c4 = True
                            break
                    if has_c4:
                        break
                if has_c4:
                    continue
                if not any(nx.is_isomorphic(G, H) for H in seen):
                    seen.append(G)
                    res.append((n, G))
    return res

def valid_overload_sets(C):
    """
    Find all subsets S of V(C) with |S| >= 2 such that:
    - every v in S has deg_C(v) <= 2 (so v has at least one edge to H)
    - adding a hub h adjacent to S creates NO C4 in C + h
      (i.e. no two vertices in S have a common neighbor in C, and no 3 vertices in S form a path P3 -> already covered by common neighbor!)
    """
    n = C.number_of_nodes()
    cand = [v for v in C.nodes() if C.degree(v) <= 2]
    valid = []
    for k in range(2, len(cand) + 1):
        for S in itertools.combinations(cand, k):
            ok = True
            for u, v in itertools.combinations(S, 2):
                if len(set(C.neighbors(u)) & set(C.neighbors(v))) >= 1:
                    ok = False
                    break
            if ok:
                valid.append(S)
    return valid

print("=== ALL CONNECTED C4-FREE SUBCUBIC COMPONENTS C OF G[L] (|V(C)| <= 5) ===")
comps = all_connected_c4free_subcubic(5)
survivors = []
for n, C in comps:
    if n == 1:
        print(f"n=1 (K1): ELIMINATED (L3 = empty)")
        continue
    m = C.number_of_edges()
    rank = m - n + 1
    degs = sorted(dict(C.degree()).values())
    ov = valid_overload_sets(C)
    max_ov = max((len(S) for S in ov), default=0)
    status = f"SURVIVES (max |N(h) cap C| = {max_ov}, max hub deg = {max_ov + 2}, #ov_sets={len(ov)})" if ov else "ELIMINATED (Hub-Overload + C4-free!)"
    print(f"n={n}, m={m}, rank={rank}, degs={degs}: {status}")
    if ov:
        survivors.append((n, C, ov))

print(f"\nTotal graphs on n<=5: {len(comps)}, Surviving Hub-Overload + C4-free: {len(survivors)}")

# Now check: for each surviving component C on n <= 5, can we find a ZERO-SHIFT smaller replacement
# by deleting a subset of C (keeping all L-ports outside C untouched, dropping H-ports since deg(H) >= 4)?
# Wait: if we ONLY delete vertices of C (and/or h) and add edges/vertices, let's check if ANY
# subset of C alone has NO external L-ports (every component C of G[L] has ZERO edges to L \ V(C)!).
# Wait: C has ONLY edges to H! And every vertex of H has degree >= 4!
# So deleting ALL of C drops some hubs to deg <= 2 (that's why Hub-Overload exists!).
# What if we keep ONLY h (or keep a proper subset of C) so that EVERY hub drops by AT MOST 1?!
print("\n=== CHECKING SUB-COMPONENT DELETION (EVERY HUB DROPS BY <= 1) ===")
for n, C, ov in survivors:
    # A nonempty proper subset U of V(C) can be deleted cleanly iff:
    # 1. Every remaining vertex in C \ U still has deg_G >= 3 (impossible if it loses an edge to U, UNLESS we add an edge!)
    # Wait: what if we delete ALL of C EXCEPT we suppress/replace C?
    # More specifically, check if C has any induced subgraph H0 with delta(H0) >= 3? No, C is subcubic and connected, so only if C is 3-regular (none on <= 5).
    # What about: in C + h (where h has 2 external L-neighbors x, y),
    # for each valid overload set S of size 2 (so h in H_4):
    # What is the port-distance spectrum of C + h on ports {x, y} + H-ports?
    pass
