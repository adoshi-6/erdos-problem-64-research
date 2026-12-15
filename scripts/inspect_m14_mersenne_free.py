def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [set() for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].add(j); adj[j].add(i)
            idx += 1
    return n, adj

g6 = "M?AAD?WoR_AoJ?Ag?"
n, adj = parse_g6(g6)
u, v = 3, 8
adj[u].remove(v); adj[v].remove(u)

print(f"H = {g6} - ({u},{v}), n={n}")
for i in range(n):
    print(f"  {i:2d}: {sorted(adj[i])}")

# Find all triangles and all C8 cycles in H
def find_cycles(adj, target):
    n = len(adj)
    cycs = []
    seen = set()
    for s0 in range(n):
        st = [(s0, -1, 1 << s0, [s0])]
        while st:
            x, prev, mask, path = st.pop()
            if len(path) == target:
                if s0 in adj[x] and path[1] < x:
                    e = frozenset((min(path[i], path[(i+1)%target]), max(path[i], path[(i+1)%target])) for i in range(target))
                    if e not in seen:
                        seen.add(e); cycs.append(path)
                continue
            for w in adj[x]:
                if w > s0 and not (mask & (1 << w)):
                    st.append((w, x, mask | (1 << w), path + [w]))
    return cycs

c3 = find_cycles(adj, 3)
c8 = find_cycles(adj, 8)
print(f"\nTriangles in H: {len(c3)} -> {c3}")
print(f"Internal C8 in H: {len(c8)}")
for c in c8[:5]:
    print("  C8:", c)

# Check if H has a 2-vertex-cut (is H 3-connected or 2-connected with a 2-cut?)
cuts2 = []
for a in range(n):
    for b in range(a + 1, n):
        start = next(x for x in range(n) if x not in (a, b))
        vis = {a, b, start}; q = [start]
        for x in q:
            for y in adj[x]:
                if y not in vis: vis.add(y); q.append(y)
        if len(vis) < n:
            cuts2.append((a, b))
print(f"2-vertex cuts of H: {len(cuts2)} -> {cuts2}")

# Find a longest u-v path P* (len 13)
Pstar = None
st = [(u, 1 << u, [u])]
while st:
    x, mask, path = st.pop()
    for w in adj[x]:
        if w == v and len(path) == 13:
            Pstar = path + [v]; break
        elif w != v and not (mask & (1 << w)):
            st.append((w, mask | (1 << w), path + [w]))
    if Pstar: break

pos = {x: i for i, x in enumerate(Pstar)}
chords = []
for a in Pstar:
    for b in adj[a]:
        if pos[b] > pos[a] + 1:
            chords.append((pos[a], pos[b], pos[b] - pos[a]))
chords.sort()
print(f"\nP* (len=13): {Pstar}")
print("Chords of P* (in P* index coordinates):")
for a, b, sp in chords:
    print(f"  ({a:2d}, {b:2d}) span={sp} -> 1-chord path len = {13 - sp + 1}")
# Check which C8 cycles use ONLY 2 chords of P*!
Pstar_edges = {(min(Pstar[i], Pstar[i+1]), max(Pstar[i], Pstar[i+1])) for i in range(13)}
c8_chord_counts = []
for c in c8:
    ce = {(min(c[i], c[(i+1)%8]), max(c[i], c[(i+1)%8])) for i in range(8)}
    c8_chord_counts.append(len(ce - Pstar_edges))
from collections import Counter
print("Internal C8 non-P*-edge counts:", dict(Counter(c8_chord_counts)))
