import networkx as nx

# 1. Verify Theorem C2: EVERY finite quotient of the honeycomb lattice (i.e. EVERY Type II Abelian-by-C2
#    cubic Cayley graph Cay(A \rtimes Z_2, {a, b, c})) contains C_4, C_8, or C_16!
#    A quotient of the honeycomb lattice is completely determined by a lattice L <= Z^2 of index m >= 2
#    (where a=(0,0), b=(1,0), c=(0,1) in Z^2/L).
#    Wait: we can test ALL lattices L of index m = 2..40 (and all Hermite normal forms [[p, r], [0, q]] with p*q <= 40)!
def check_honeycomb_quotient(p, q, r):
    """
    Z^2 / <(p, 0), (r, q)> has m = p*q elements in each color class (2*m vertices total).
    Color-0 vertex (x, y) is adjacent to color-1 vertices (x, y), (x+1, y), (x, y+1) mod L.
    """
    def reduce_pt(x, y):
        # Reduce y mod q first
        k = y // q
        y -= k * q
        x -= k * r
        x %= p
        return (x, y)

    G = nx.Graph()
    for x in range(p):
        for y in range(q):
            u = (0, x, y)
            for dx, dy in [(0, 0), (1, 0), (0, 1)]:
                rx, ry = reduce_pt(x + dx, y + dy)
                v = (1, rx, ry)
                G.add_edge(u, v)
    # Must be 3-regular simple (i.e. (0,0), (1,0), (0,1) distinct mod L)
    if min(dict(G.degree()).values()) < 3:
        return "DEGEN"
    G = nx.convert_node_labels_to_integers(G)
    adj = [list(G.neighbors(u)) for u in range(G.number_of_nodes())]
    # Vertex-transitive, so only check cycles through vertex 0!
    for L in (4, 8, 16):
        if L > G.number_of_nodes(): continue
        st = [(0, 1, 1)]
        while st:
            cur, d, mask = st.pop()
            if d == L:
                if 0 in adj[cur]:
                    return L
                continue
            for nb in adj[cur]:
                if not (mask & (1 << nb)):
                    st.append((nb, d + 1, mask | (1 << nb)))
    return "NONE"

tested = 0
dist = {}
misses = []
for m in range(2, 35):
    for q in range(1, m + 1):
        if m % q != 0: continue
        p = m // q
        for r in range(p):
            res = check_honeycomb_quotient(p, q, r)
            if res == "DEGEN": continue
            tested += 1
            dist[res] = dist.get(res, 0) + 1
            if res == "NONE":
                misses.append((p, q, r, m))

print(f"=== HONEYCOMB QUOTIENT (ALL TYPE II ABELIAN-BY-C2, |A| <= 34, n <= 68) ===")
print(f"Tested {tested} valid 3-regular quotients: shortest power-of-2 dist = {dist}, misses = {misses}")
