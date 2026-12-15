def hex_norm(x, y):
    return max(abs(x), abs(y), abs(x + y))

def nbs(u):
    c, x, y = u
    if c == 0:
        return [(1, x, y), (1, x + 1, y), (1, x, y + 1)]
    else:
        return [(0, x, y), (0, x - 1, y), (0, x, y - 1)]

# Check ALL 9 canonical hex_norm == 3 vectors w:
# Does there exist a length-8 simple path from (0,0,0) to (0, w[0], w[1]) in the honeycomb lattice
# whose pairwise differences among the 4 color-0 vertices (excluding endpoint) and 4 color-1 vertices
# ALL have hex_norm <= 2 (so ZERO collisions in ANY C4-free quotient, giving a simple C8!)?
all_hn3 = [(x, y) for x in range(-4, 5) for y in range(-4, 5)
           if hex_norm(x, y) == 3 and (x > 0 or (x == 0 and y > 0))]

print("=== VERIFYING EVERY HEX-NORM-3 VECTOR FORCES C8 (IN ANY C4-FREE QUOTIENT) ===")
for w in all_hn3:
    target = (0, w[0], w[1])
    found = None
    st = [((0, 0, 0), [(0, 0, 0)], {(0, 0, 0)})]
    while st and not found:
        cur, p, vis = st.pop()
        if len(p) == 9:
            if cur == target:
                # Check diffs of p[0..7] mod w: i.e. no pair in p0 (len 4) or p1 (len 4) differs by a vector of hex_norm >= 3!
                # Wait: in Z^2/Lambda, a collision happens iff p_i - p_j in Lambda.
                # If p_i - p_j has hex_norm <= 2 (nonzero), it CANNOT be in Lambda (since C4-free & simple)!
                # So if EVERY nonzero diff (and every diff +- w!) has hex_norm <= 2, ZERO collisions possible!
                p0 = [(x, y) for c, x, y in p[:-1] if c == 0]
                p1 = [(x, y) for c, x, y in p[:-1] if c == 1]
                ok = True
                for pts in (p0, p1):
                    for i in range(4):
                        for j in range(i + 1, 4):
                            dx, dy = pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]
                            # Check dx, dy AND dx+-w[0], dy+-w[1]: wait, any collision mod Lambda means (dx, dy) in Lambda!
                            # We just need (dx, dy) != (0,0) and hex_norm(dx, dy) <= 2 (so (dx, dy) NOT in Lambda)!
                            # Note: if (dx, dy) == +-w, that would be a collision too, impossible since hex_norm(w) == 3 > 2!
                            if (dx, dy) == (0, 0) or hex_norm(dx, dy) > 2:
                                ok = False
                                break
                        if not ok: break
                    if not ok: break
                if ok:
                    found = p
            continue
        for nb in nbs(cur):
            if nb not in vis or (len(p) == 8 and nb == target):
                if hex_norm(nb[1], nb[2]) <= 3:
                    st.append((nb, p + [nb], vis | {nb}))
    print(f"  w={str(w):8s}: simple C8 with all diffs in hex_norm<=2? {found is not None} | {found if found else ''}")

# Also print ONE explicit C_16 with ALL pairwise diffs in hex_norm <= 3!
start = (0, 0, 0)
st = [(start, [start], {start})]
c16_witness = None
while st and not c16_witness:
    cur, p, vis = st.pop()
    if len(p) == 16:
        if start in nbs(cur):
            p0 = [(x, y) for c, x, y in p if c == 0]
            p1 = [(x, y) for c, x, y in p if c == 1]
            max_d = 0
            for pts in (p0, p1):
                for i in range(8):
                    for j in range(i + 1, 8):
                        max_d = max(max_d, hex_norm(pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]))
            if max_d <= 3:
                c16_witness = p
        continue
    for nb in nbs(cur):
        if nb not in vis and hex_norm(nb[1], nb[2]) <= 3:
            st.append((nb, p + [nb], vis | {nb}))

# Convert c16_witness to word in {a, b, c}
word = []
for i in range(16):
    c1, x1, y1 = c16_witness[i]
    c2, x2, y2 = c16_witness[(i + 1) % 16]
    if c1 == 0:
        dx, dy = x2 - x1, y2 - y1
    else:
        dx, dy = x1 - x2, y1 - y2
    if (dx, dy) == (0, 0): word.append('a')
    elif (dx, dy) == (1, 0): word.append('b')
    elif (dx, dy) == (0, 1): word.append('c')
    else: raise ValueError((dx, dy))

print(f"\nEXPLICIT UNIVERSAL C_16 WORD (all diffs in hex_norm <= 3): {''.join(word)}")
print(f"  Vertices: {c16_witness}")
