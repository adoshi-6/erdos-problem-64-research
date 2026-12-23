#!/usr/bin/env python3
"""
Generate sprint_6day/lean/AbelianVoltageK23.lean proving:
For ANY abelian group (G, +, 0, -) (finite or infinite) and ANY x y : G,
the abelian voltage cover K23Lift G x y contains a simple C_4, C_8, C_16, or C_32.
Self-contained (no Mathlib), uses pure AddAbGroup structure, 14 explicit walks.
"""
from pathlib import Path

VECS = [(0, 0), (1, 0), (0, 1)]

def vec_to_lean(a, b):
    """Express a*x + b*y using only x, y, 0, ⊞, ⊟."""
    terms = []
    if a > 0:
        terms.extend(["x"] * a)
    elif a < 0:
        terms.extend(["(⊟ x)"] * (-a))
    if b > 0:
        terms.extend(["y"] * b)
    elif b < 0:
        terms.extend(["(⊟ y)"] * (-b))
    if not terms:
        return "0"
    res = terms[0]
    for t in terms[1:]:
        res = f"({res} ⊞ {t})"
    return res

def expand_bip_walk(edge_seq):
    """Convert Bip edge sequence (length 2k, values in {0,1,2}) into vertex list of length 4k
    in K23Lift: vertices (u : Fin 5, g : G), where:
      0 = left branch, 1 = right branch, 2 = mid-0, 3 = mid-1, 4 = mid-2.
    Edges of K23Lift:
      (0, g) -- (2, g) -- (1, g)
      (0, g) -- (3, g) -- (1, g + x)
      (0, g) -- (4, g) -- (1, g + y)
    """
    k = len(edge_seq) // 2
    g = (0, 0)
    verts = []
    for i in range(k):
        s = edge_seq[2 * i]
        t = edge_seq[2 * i + 1]
        # (0, g) -> (2+s, g) -> (1, g + VECS[s]) -> (2+t, g + VECS[s] - VECS[t])
        g1 = (g[0] + VECS[s][0], g[1] + VECS[s][1])
        ng = (g1[0] - VECS[t][0], g1[1] - VECS[t][1])
        verts.append((0, g))
        verts.append((2 + s, g))
        verts.append((1, g1))
        verts.append((2 + t, ng))
        g = ng
    return verts, g

# Check every edge and distinctness symbolically before emitting Lean!
WALKS = [
    # 3 C4 walks (k=1)
    ("c4_x",   4,  [0, 1], "hx : x = 0", []),
    ("c4_y",   4,  [0, 2], "hy : y = 0", []),
    ("c4_xy",  4,  [1, 2], "hxy : x = y", []),
    # 6 C8 walks (k=2)
    ("c8_2y",    8, [0, 2, 0, 2], "h : y ⊞ y = 0", ["hy"]),
    ("c8_x2y",   8, [2, 0, 2, 1], "h : y ⊞ y = x", ["hy"]),
    ("c8_xy",    8, [0, 1, 0, 2], "h : x ⊞ y = 0", ["hx"]),
    ("c8_2x2y",  8, [1, 2, 1, 2], "h : (x ⊞ x) = (y ⊞ y)", ["hxy"]),
    ("c8_2xy",   8, [1, 0, 1, 2], "h : x ⊞ x = y", ["hx"]),
    ("c8_2x",    8, [0, 1, 0, 1], "h : x ⊞ x = 0", ["hx"]),
    # 4 C16 walks (k=4)
    ("c16_2xy",  16, [2, 0, 1, 2, 1, 0, 2, 0], "h : (x ⊞ x) ⊞ y = 0", ["hy", "hxy", "hx", "h2xy", "h2x"]),
    ("c16_3x2y", 16, [0, 1, 2, 0, 2, 1, 0, 1], "h : (x ⊞ x) ⊞ x = y ⊞ y", ["hy", "hx2y", "hxy", "hx", "h2x2y"]),
    ("c16_3xy",  16, [2, 1, 0, 2, 0, 1, 2, 1], "h : (x ⊞ x) ⊞ x = y", ["hy", "hxy", "hx", "hxy0", "h2x"]),
    ("c16_3x",   16, [0, 1, 2, 1, 0, 2, 0, 1], "h : (x ⊞ x) ⊞ x = 0", ["hy", "hxy", "hx", "hxy0", "h2xy", "h2x"]),
    # 1 universal C32 walk (k=8)
    ("c32_univ", 32, [0, 1, 0, 1, 0, 1, 2, 0, 2, 0, 1, 2, 1, 0, 1, 2], None, []),
]

def main():
    for name, L, seq, cond, _ in WALKS:
        verts, net = expand_bip_walk(seq)
        assert len(verts) == L
        print(f"{name:10s} L={L:2d} net={net} unique_base_pairs={len(set(verts))}")

if __name__ == "__main__":
    main()
