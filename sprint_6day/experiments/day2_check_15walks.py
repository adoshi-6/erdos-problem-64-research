#!/usr/bin/env python3
"""
Check which exact walks in day2_verify_k4_universal.py covered 2x + y = 0!
"""
volt_fn = lambda x, y, z: {
    (0,1): 0, (1,0): 0, (0,2): 0, (2,0): 0, (0,3): 0, (3,0): 0,
    (1,2): x, (2,1): -x, (2,3): y, (3,2): -y, (3,1): z, (1,3): -z
}
C4 = [[0,1,2,3],[0,2,3,1],[0,3,1,2]]
C8 = [
    [0,1,2,3,0,1,2,3],[0,2,3,1,0,2,3,1],[0,3,1,2,0,3,1,2],
    [0,1,2,3,0,2,1,3],[0,2,3,1,0,3,2,1],[0,3,1,2,0,1,3,2],
]
W16 = [0,1,2,0,1,2,0,3,2,1,0,2,1,0,2,3]
PERMS = [
    {0:0,1:1,2:2,3:3},{0:0,1:2,2:3,3:1},{0:0,1:3,2:1,3:2},
    {0:0,1:1,2:3,3:2},{0:0,1:2,2:1,3:3},{0:0,1:3,2:2,3:1},
]
C16 = [[p[v] for v in W16] for p in PERMS]

def ok_w(w, x, y, z, m):
    vf = volt_fn(x, y, z); L = len(w); cur = 0; seen = {(w[0], 0)}
    for i in range(L):
        u, v = w[i], w[(i + 1) % L]
        if u == v: return False
        cur = (cur + vf[(u, v)]) % m
        if i < L - 1:
            if (v, cur) in seen: return False
            seen.add((v, cur))
    return cur == 0

misses = 0
for m in range(1, 16):
    for x in range(m):
        for y in range(m):
            for z in range(m):
                if not any(ok_w(w, x, y, z, m) for w in C4 + C8 + C16):
                    misses += 1
                    if misses <= 10: print(f"MISS m={m} ({x},{y},{z})")
print(f"STRICT C4(3) + C8(6) + C16(6) = 15 walks total misses across m=1..15: {misses}")
