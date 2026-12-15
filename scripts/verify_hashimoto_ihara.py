import numpy as np
import networkx as nx

def build_hashimoto(G):
    """Build directed edge list and Hashimoto non-backtracking matrix B."""
    dir_edges = []
    for u, v in G.edges():
        dir_edges.append((u, v))
        dir_edges.append((v, u))
    m2 = len(dir_edges)
    idx = {e: i for i, e in enumerate(dir_edges)}
    B = np.zeros((m2, m2), dtype=np.int64)
    for i, (u, v) in enumerate(dir_edges):
        for w in G.neighbors(v):
            if w != u:
                B[i, idx[(v, w)]] = 1
    return B

def count_simple_cycles(G, length):
    """Exact count of undirected simple cycles of given length."""
    adj = [list(G.neighbors(u)) for u in range(G.number_of_nodes())]
    n = G.number_of_nodes()
    cnt = 0
    for start in range(n):
        stack = [(start, start, 1, 1 << start, -1)]
        while stack:
            cur, prev, d, mask, second = stack.pop()
            if d == length:
                if start in adj[cur] and second < cur:
                    cnt += 1
                continue
            for nb in adj[cur]:
                if nb > start and not (mask & (1 << nb)):
                    sec = nb if d == 1 else second
                    stack.append((nb, cur, d + 1, mask | (1 << nb), sec))
    return cnt

def ihara_lower_bound(n, L, bipartite=False):
    # Exact unconditional lower bound on tr(B^{2L}) for 3-regular graph on n vertices:
    # tr(B^{2L}) = n + sum_{i=1}^n (mu_i^+^{2L} + mu_i^-^{2L})
    # i=1 (lambda=3): 2^{2L} + 1
    # If bipartite, lambda_n=-3 gives another 2^{2L} + 1
    # Every other eigenvalue: either real (contributes > 0) or |mu|=sqrt(2) (contributes >= -2 * 2^L)
    if bipartite:
        return n + 2 * (2**(2*L) + 1) - 2 * (n - 2) * (2**L)
    return n + (2**(2*L) + 1) - 2 * (n - 1) * (2**L)

graphs = [
    ("Petersen (n=10, g=5)", nx.petersen_graph(), 5, [4]),
    ("Heawood (n=14, g=6, bip)", nx.heawood_graph(), 6, [4]),
    ("McGee (n=24, g=7)", nx.LCF_graph(24, [12, 7, -7], 8), 7, [4, 6]),
    ("Coxeter (n=28, g=7)", nx.LCF_graph(28, [12, 7, -7, 12, -13, 13, 7, -7, 12, -13, 13, 7, -7, 12], 2), 7, [4]),
    ("Tutte-Coxeter (n=30, g=8, bip)", nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5), 8, [4, 7]),
]

# Build real Coxeter graph via standard construction (28 vertices, girth 7, 3-regular)
# Use networkx.generators or explicit LCF: wait, Coxeter is NOT Hamiltonian, so LCF is not Coxeter!
# Build Coxeter graph explicitly:
def build_coxeter():
    # 7 vertices of outer 7-cycle + 3 rings of 7: standard Frucht/Biggs construction
    G = nx.Graph()
    for i in range(7):
        G.add_edge((0, i), (0, (i + 1) % 7))      # step 1
        G.add_edge((1, i), (1, (i + 2) % 7))      # step 2
        G.add_edge((2, i), (2, (i + 3) % 7))      # step 3
        G.add_edge((3, i), (0, i))
        G.add_edge((3, i), (1, i))
        G.add_edge((3, i), (2, i))
    return nx.convert_node_labels_to_integers(G)

graphs[3] = ("Coxeter (n=28, g=7)", build_coxeter(), 7, [4, 6])

# Also build Balaban 10-cage (n=70, g=10, 3-regular) or Pappus (n=18, g=6)
graphs.append(("Pappus (n=18, g=6, bip)", nx.pappus_graph(), 6, [4, 5]))
# Add a girth-9 cubic graph on n=58 or n=70: Balaban 10-cage LCF? No, Balaban 10-cage is Hamiltonian!
# LCF for Balaban 10-cage (n=70, girth 10):
balaban_lcf = [-9, -25, -19, 29, 13, 35, -13, -29, 19, 25, 9, -29, 29, 17, 33, 21, 9, -13, -31, -9,
               25, 17, 9, -31, 27, -9, 17, -19, -29, 27, -17, -9, -29, 33, -25, 25, -21, 17, -17, 29,
               35, -29, 17, -17, 21, -25, 25, -33, 29, 9, 17, -27, 29, 19, -17, 9, -27, 31, -9, -17,
               -25, 9, 31, 13, -9, -21, -33, -17, -29, 29]
G_bal = nx.LCF_graph(70, balaban_lcf, 1)
print(f"Balaban check: n={G_bal.number_of_nodes()}, degs={set(dict(G_bal.degree()).values())}, girth={nx.girth(G_bal)}, bip={nx.is_bipartite(G_bal)}")
graphs.append((f"Balaban 10-cage (n=70, g={nx.girth(G_bal)})", G_bal, nx.girth(G_bal), [8]))

print("\n=== VERIFYING EXACT HASHIMOTO-IHARA IDENTITY tr(B^{2L}) = 4L * #{C_{2L}} (for g > L) ===")
for name, G, g_expected, Ls in graphs:
    n = G.number_of_nodes()
    g_actual = nx.girth(G)
    bip = nx.is_bipartite(G)
    B = build_hashimoto(G)
    # Compute eigenvalues of A to double-check Ihara-Bass formula!
    A = nx.to_numpy_array(G)
    eigs_A = np.linalg.eigvalsh(A)
    for L in Ls:
        # Matrix power B^{2L}
        Bpow = np.linalg.matrix_power(B.astype(np.float64), 2 * L)
        tr_B = int(round(np.trace(Bpow)))
        # Exact Ihara-Bass trace from A eigenvalues
        tr_ib = n
        for lam in eigs_A:
            disc = lam * lam - 8.0
            if disc >= 0:
                s = np.sqrt(disc)
                m1 = (lam + s) / 2.0
                m2 = (lam - s) / 2.0
                tr_ib += m1**(2*L) + m2**(2*L)
            else:
                s = np.sqrt(-disc)
                m1 = complex(lam / 2.0, s / 2.0)
                tr_ib += 2.0 * (m1**(2*L)).real
        tr_ib = int(round(tr_ib))
        lb = ihara_lower_bound(n, L, bipartite=bip)
        if n <= 30 or L <= 4:
            c2L = count_simple_cycles(G, 2 * L)
            exact_4Lc = 4 * L * c2L
            match = (tr_B == exact_4Lc)
            print(f"{name:32s} g={g_actual:2d} L={L:2d} (2L={2*L:2d}): tr(B^2L)={tr_B:10d}, tr_IB={tr_ib:10d}, 4L*#C_2L={exact_4Lc:10d} [MATCH={match}], LB={lb:10d}")
        else:
            print(f"{name:32s} g={g_actual:2d} L={L:2d} (2L={2*L:2d}): tr(B^2L)={tr_B:10d}, tr_IB={tr_ib:10d}, #C_2L=tr/4L={tr_B//(4*L):8d}, LB={lb:10d} (>0 => GUARANTEED C_{2*L}!)")
