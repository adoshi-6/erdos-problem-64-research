import networkx as nx

# M?AAD?WoR_AoJ?Ag? (n=14), u=3, v=8 (missing edge (3,8))
# Wait: M?AAD?WoR_AoJ?Ag? is the 14-vertex 2-attachment graph H directly (or K)? Let's check degrees!
g6 = "M?AAD?WoR_AoJ?Ag?"
G = nx.from_graph6_bytes(g6.encode())
degs = dict(G.degree())
deg2 = [v for v, d in degs.items() if d == 2]
print(f"Loaded {g6}: n={G.number_of_nodes()}, m={G.number_of_edges()}, deg2={deg2}")
if len(deg2) == 2:
    H = G
    u, v = deg2
else:
    H = G.copy()
    u, v = 3, 8
    if H.has_edge(u, v):
        H.remove_edge(u, v)

def path_spec(H, u, v):
    spec = set()
    adj = {x: list(H.neighbors(x)) for x in H.nodes()}
    st = [(u, 0, 1 << u)]
    while st:
        cur, d, mask = st.pop()
        if cur == v:
            spec.add(d)
            continue
        for nb in adj[cur]:
            if not (mask & (1 << nb)):
                st.append((nb, d + 1, mask | (1 << nb)))
    return sorted(spec)

def count_cycles(H, L):
    n = H.number_of_nodes()
    adj = {x: list(H.neighbors(x)) for x in H.nodes()}
    nodes = list(H.nodes())
    cnt = 0
    for s in nodes:
        st = [(s, [s], 1 << s)]
        while st:
            cur, p, mask = st.pop()
            if len(p) == L:
                if s in adj[cur] and p[1] < p[-1]:
                    cnt += 1
                continue
            for nb in adj[cur]:
                if nb > s and not (mask & (1 << nb)):
                    st.append((nb, p + [nb], mask | (1 << nb)))
    return cnt

print(f"H (u={u}, v={v}): S_H = {path_spec(H, u, v)}, #C4={count_cycles(H,4)}, #C8={count_cycles(H,8)}")

# Test EVERY removable edge xy of H (x, y not in {u, v}, suppressing x and y keeps simple 2-connected H_red)
print("\n=== ALL BG EDGE REMOVALS H -> H_red (n=12) ===")
for x, y in list(H.edges()):
    if x in (u, v) or y in (u, v):
        continue
    # Suppress x and y after deleting xy
    nx_nbs = [w for w in H.neighbors(x) if w != y]
    ny_nbs = [w for w in H.neighbors(y) if w != x]
    a, b = nx_nbs
    c, d = ny_nbs
    # Check simplicity after suppressing x (add a-b) and y (add c-d)
    if H.has_edge(a, b) or H.has_edge(c, d):
        continue
    if {a, b} == {c, d}:
        continue
    H_red = H.copy()
    H_red.remove_nodes_from([x, y])
    H_red.add_edge(a, b)
    H_red.add_edge(c, d)
    if not nx.is_biconnected(H_red):
        continue
    # Relabel for bitmask
    H_red = nx.convert_node_labels_to_integers(H_red, label_attribute="orig")
    inv = {H_red.nodes[i]["orig"]: i for i in H_red.nodes()}
    ur, vr = inv[u], inv[v]
    s_red = path_spec(H_red, ur, vr)
    c4_red = count_cycles(H_red, 4)
    c8_red = count_cycles(H_red, 8)
    print(f"  remove ({x:2d},{y:2d}) [subdiv ({a},{b}) & ({c},{d})]: S_red={s_red} | #C4={c4_red}, #C8={c8_red}")
