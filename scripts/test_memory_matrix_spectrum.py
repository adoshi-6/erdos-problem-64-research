import numpy as np
import networkx as nx

def build_memory_matrix(G, s):
    """
    Build the s-memory self-avoiding walk matrix B^(s):
    States are simple paths of length s (tuples of s+1 distinct vertices).
    Transition (v0, ..., vs) -> (v1, ..., vs, v_{s+1}) iff v_{s+1} in N(vs) and v_{s+1} not in {v0..vs}.
    """
    adj = {u: list(G.neighbors(u)) for u in G.nodes()}
    states = []
    for u in G.nodes():
        st = [(u,)]
        while st:
            p = st.pop()
            if len(p) == s + 1:
                states.append(p)
                continue
            for nb in adj[p[-1]]:
                if nb not in p:
                    st.append(p + (nb,))
    idx = {p: i for i, p in enumerate(states)}
    N = len(states)
    B = np.zeros((N, N), dtype=np.float64)
    for i, p in enumerate(states):
        last = p[-1]
        for nb in adj[last]:
            if nb not in p:
                nxt = p[1:] + (nb,)
                B[i, idx[nxt]] = 1.0
    return B, N

def analyze_Bs(name, G, s, twoL):
    B, N = build_memory_matrix(G, s)
    eigs = np.linalg.eigvals(B)
    # Sort by magnitude descending
    order = np.argsort(-np.abs(eigs))
    eigs = eigs[order]
    rho = np.abs(eigs[0])
    # Check trace(B^{twoL})
    tr_val = np.sum(eigs ** twoL).real
    # Count how many eigenvalues have Re(lam^{twoL}) < 0, and max |lam| among non-Perron eigs
    non_perron = eigs[1:]
    max_sub = np.max(np.abs(non_perron)) if len(non_perron) > 0 else 0.0
    # Sum of negative Re(lam^{twoL})
    pows = eigs ** twoL
    neg_sum = np.sum(pows.real[pows.real < 0])
    # Check if there are NON-REAL eigenvalues with |lam| > sqrt(rho)
    non_real_big = [e for e in non_perron if abs(e.imag) > 1e-6 and abs(e) > np.sqrt(rho) + 1e-4]
    max_non_real = max((abs(e) for e in non_perron if abs(e.imag) > 1e-6), default=0.0)
    print(f"{name:22s} (n={G.number_of_nodes():2d}, g={nx.girth(G)}, s={s}, 2L={twoL:2d}, dim={N:4d}):")
    print(f"  rho={rho:.4f} (sqrt(rho)={np.sqrt(rho):.4f}), max|lam_2|={max_sub:.4f}, max_nonreal|lam|={max_non_real:.4f} (#>{np.sqrt(rho):.2f}: {len(non_real_big)})")
    print(f"  tr(B^{twoL})={tr_val:.1f} (#C_{twoL}={tr_val/(2*twoL):.1f}), rho^{twoL}={rho**twoL:.1f}, sum_neg={neg_sum:.1f}")

# Test s=4 (exact for C_10 on girth 5) and s=5 (exact for C_12 on girth 5) on Petersen (n=10), Heawood (n=14), Pappus (n=18), Flower J5 (n=20)
analyze_Bs("Petersen", nx.petersen_graph(), s=4, twoL=10)
analyze_Bs("Heawood (bip)", nx.heawood_graph(), s=5, twoL=12)
analyze_Bs("Pappus (bip)", nx.pappus_graph(), s=5, twoL=12)
# Build a girth-5 non-bipartite cubic graph on n=16 (e.g. generalized Petersen GP(8, 3))
G_gp83 = nx.Graph()
for i in range(8):
    G_gp83.add_edge(i, (i + 1) % 8)
    G_gp83.add_edge(8 + i, 8 + (i + 3) % 8)
    G_gp83.add_edge(i, 8 + i)
analyze_Bs("GP(8,3) (n=16, g=5)", G_gp83, s=5, twoL=12)
