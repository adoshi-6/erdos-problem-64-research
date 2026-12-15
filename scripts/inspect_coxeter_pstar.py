import networkx as nx

# Build Coxeter (n=28, girth 7) minus edge (0, 7)
G = nx.Graph()
for i in range(7):
    G.add_edge(i, 7 + i)
    G.add_edge(i, 14 + i)
    G.add_edge(i, 21 + i)
    G.add_edge(7 + i, 7 + (i + 1) % 7)
    G.add_edge(14 + i, 14 + (i + 2) % 7)
    G.add_edge(21 + i, 21 + (i + 3) % 7)
G.remove_edge(0, 7)

adj = [list(G.neighbors(u)) for u in range(28)]

# Find one u-v path of each length L in [11..26] from u=0 to v=7
u, v = 0, 7
found = {}
stack = [(u, 1 << u, [u])]
while stack and len(found) < 16:
    curr, mask, path = stack.pop()
    d = len(path) - 1
    for w in adj[curr]:
        if w == v:
            L = d + 1
            if 11 <= L <= 26 and L not in found:
                found[L] = path + [v]
        elif not (mask & (1 << w)):
            stack.append((w, mask | (1 << w), path + [w]))

Pstar = found[26]
Pstar_edges = {(min(Pstar[i], Pstar[i+1]), max(Pstar[i], Pstar[i+1])) for i in range(len(Pstar)-1)}
Pstar_verts = set(Pstar)
outside = set(range(28)) - Pstar_verts
print(f"P* (len=26): outside vertices = {outside}")
print("External chords of P* (span j - i):")
pos = {x: i for i, x in enumerate(Pstar)}
chords = []
for a in Pstar:
    for b in adj[a]:
        if b in pos and pos[b] > pos[a] + 1:
            chords.append((pos[a], pos[b], pos[b] - pos[a]))
chords.sort()
print("  num chords =", len(chords), "spans =", sorted(set(c[2] for c in chords)))
for c in chords:
    print(f"    ({c[0]:2d}, {c[1]:2d}) span={c[2]:2d}")

print("\nComparing each length L in [18..26] against P*:")
for L in range(26, 17, -1):
    P = found[L]
    Pe = {(min(P[i], P[i+1]), max(P[i], P[i+1])) for i in range(len(P)-1)}
    new_edges = Pe - Pstar_edges
    uses_out = bool(set(P) & outside)
    print(f"  L={L:2d}: uses_outside_vert={uses_out}, #non-P*-edges={len(new_edges)}, #shared_P*-edges={len(Pe & Pstar_edges)}")
