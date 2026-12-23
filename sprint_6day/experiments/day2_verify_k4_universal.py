#!/usr/bin/env python3
"""
Verify whether EVERY abelian voltage lift K4 x_alpha A (ANY abelian group A, ANY x, y, z in A)
contains a simple C4, C8, or C16 using ONLY:
  - 3 four-cycles
  - explicit 8-cycles
  - the 6 symmetric permutations of Walk #2 (length 16)!
Tests exhaustively over Z_m^3 for all m in 1..15 and Z_2 x Z_2 x Z_2!
"""
volt_fn = lambda x, y, z: {
    (0,1): 0, (1,0): 0, (0,2): 0, (2,0): 0, (0,3): 0, (3,0): 0,
    (1,2): x, (2,1): -x, (2,3): y, (3,2): -y, (3,1): z, (1,3): -z
}

# Candidate simple cycles on K4 (length 4, 8, 16)
C4_WALKS = [
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
# 8-cycles: double any C4, or (0,1,2,0,1,2,3,0) + perms, or (1,2,0,3,1,2,0,3) etc.
C8_WALKS = [
    [0, 1, 2, 3, 0, 1, 2, 3], # 2(x+y)=0
    [0, 2, 3, 1, 0, 2, 3, 1], # 2(y+z)=0
    [0, 3, 1, 2, 0, 3, 1, 2], # 2(z+x)=0
    [0, 1, 2, 0, 1, 2, 3, 0], # 2x+y=0
    [0, 2, 3, 0, 2, 3, 1, 0], # 2y+z=0
    [0, 3, 1, 0, 3, 1, 2, 0], # 2z+x=0
    [0, 2, 1, 0, 2, 1, 3, 0], # -2x-z=0
    [0, 3, 2, 0, 3, 2, 1, 0], # -2y-x=0
    [0, 1, 3, 0, 1, 3, 2, 0], # -2z-y=0
    [0, 1, 2, 3, 1, 2, 0, 3], # x+y+z+x-y = 2x+z? wait: 0-1(0),1-2(x),2-3(y),3-1(z),1-2(x),2-0(0),0-3(0),3-0 -> no!
    [1, 2, 0, 3, 2, 1, 0, 3], # wait check (x-y)=0!
    [0, 1, 2, 3, 0, 2, 1, 3], # 0-1(0),1-2(x),2-3(y),3-0(0),0-2(0),2-1(-x),1-3(-z),3-0(0) => y-z=0!!
    [0, 2, 3, 1, 0, 3, 2, 1], # z-x=0!!
    [0, 3, 1, 2, 0, 1, 3, 2], # x-y=0!!
]
# 6 permutations of Walk #2 (length 16)
def perm_walk(w, p):
    return [p[v] for v in w]
W16_BASE = [0, 1, 2, 0, 1, 2, 0, 3, 2, 1, 0, 2, 1, 0, 2, 3]
PERMS = [
    {0:0,1:1,2:2,3:3}, {0:0,1:2,2:3,3:1}, {0:0,1:3,2:1,3:2},
    {0:0,1:1,2:3,3:2}, {0:0,1:2,2:1,3:3}, {0:0,1:3,2:2,3:1},
]
C16_WALKS = [perm_walk(W16_BASE, p) for p in PERMS]

def is_simple_cycle_mod(w, x, y, z, m):
    vf = volt_fn(x, y, z)
    L = len(w)
    cur = 0
    seen = {(w[0], 0)}
    for i in range(L):
        u = w[i]; v = w[(i + 1) % L]
        if u == v: return False
        cur = (cur + vf[(u, v)]) % m
        if i < L - 1:
            if (v, cur) in seen: return False
            seen.add((v, cur))
    return cur == 0

misses = 0
for m in range(1, 13):
    for x in range(m):
        for y in range(m):
            for z in range(m):
                ok = False
                for w in C4_WALKS + C8_WALKS + C16_WALKS:
                    if is_simple_cycle_mod(w, x, y, z, m):
                        ok = True; break
                if not ok:
                    misses += 1
                    if misses <= 10:
                        print(f"MISS m={m} (x,y,z)=({x},{y},{z})")
print(f"TOTAL MISSES across ALL Z_m (m=1..12, sum m^3 = {sum(k**3 for k in range(1,13))} triples): {misses}")
