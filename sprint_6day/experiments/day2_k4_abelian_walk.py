#!/usr/bin/env python3
"""
Find an exact universal length-16 non-backtracking closed walk on K4 x_alpha A
(for ANY abelian group A and ANY voltages x=a(1,2), y=a(2,3), z=a(3,1) with a(0,*)=0)
whose voltage sum is IDENTICALLY 0 in Z[x, y, z], and check all pairwise prefix differences!
"""
# K4 vertices 0, 1, 2, 3; directed edge voltages in Z^3 (coeffs of x, y, z)
volt = {
    (0,1): (0,0,0), (1,0): (0,0,0),
    (0,2): (0,0,0), (2,0): (0,0,0),
    (0,3): (0,0,0), (3,0): (0,0,0),
    (1,2): (1,0,0), (2,1): (-1,0,0),
    (2,3): (0,1,0), (3,2): (0,-1,0),
    (3,1): (0,0,1), (1,3): (0,0,-1),
}
adj = {0:[1,2,3], 1:[0,2,3], 2:[0,1,3], 3:[0,1,2]}

# Search non-backtracking walks of length 16 from 0 to 0 with total voltage (0,0,0)
# and NO identical (vertex, voltage_tuple) prefix pair!
found = []
def dfs(u, prev, vx, vy, vz, depth, path, seen):
    if len(found) >= 5:
        return
    if depth == 16:
        if u == 0 and vx == 0 and vy == 0 and vz == 0:
            # Check no two prefixes share the same (vertex, voltage)
            # (already ensured by seen!)
            # Also check what voltage differences appear at the SAME base vertex!
            by_v = {}
            for idx, (bv, dv) in enumerate(path):
                by_v.setdefault(bv, []).append(dv)
            diffs = set()
            for bv, dvs in by_v.items():
                for i in range(len(dvs)):
                    for j in range(i + 1, len(dvs)):
                        d = (dvs[i][0]-dvs[j][0], dvs[i][1]-dvs[j][1], dvs[i][2]-dvs[j][2])
                        # canonical sign
                        if d < (0,0,0): d = (-d[0], -d[1], -d[2])
                        diffs.add(d)
            found.append(([p[0] for p in path], sorted(diffs)))
        return
    rem = 16 - depth
    if abs(vx) + abs(vy) + abs(vz) > rem:
        return
    for nb in adj[u]:
        if nb == prev:
            continue
        if depth == 15 and nb != 0:
            continue
        if depth == 15 and path[1][0] == u:
            continue # no backtrack across wrap-around 0
        dx, dy, dz = volt[(u, nb)]
        nv = (vx + dx, vy + dy, vz + dz)
        if depth < 15:
            state = (nb, nv)
            if state in seen:
                continue
            seen.add(state)
            path.append(state)
            dfs(nb, u, nv[0], nv[1], nv[2], depth + 1, path, seen)
            path.pop()
            seen.remove(state)
        else:
            dfs(nb, u, nv[0], nv[1], nv[2], depth + 1, path, seen)

dfs(0, -1, 0, 0, 0, 0, [(0, (0,0,0))], {(0, (0,0,0))})
print(f"Found {len(found)} universal length-16 walks on K4 x_alpha A:")
for seq, diffs in found:
    print("  WALK:", seq)
    print("  DIFFS:", diffs)
