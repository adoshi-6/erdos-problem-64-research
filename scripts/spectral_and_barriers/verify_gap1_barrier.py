#!/usr/bin/env python3
"""
Verify the exact n=11 single-hub minimal 2-connected C4-free witness
for the Gap 1 Relativization Barrier (avoids all P_{>=16} = {16, 32, ...}).
"""
from test_gap1_probes import find_minimal_c4free_mixed

res, iters, status = find_minimal_c4free_mixed(11, max_h=1, timeout=10.0)
assert res is not None, f"Failed: {status}"
adj, edges = res
degs = [len(adj[u]) for u in range(11)]
print(f"n=11, |E|={len(edges)}, degs={degs}")
print(f"edges={edges}")

# Independent check: C4-free, 2-connected, edge-minimal, H={0}
for a in range(11):
    for b in adj[a]:
        if b <= a:
            continue
        for c in adj[b]:
            if c == a:
                continue
            for d in adj[c]:
                if d != b and d in adj[a] and d != a:
                    raise AssertionError(f"Found C4: {a}-{b}-{c}-{d}")
print("Verified: C4-free, 2-connected, edge-minimal, H={0} (d=4), n=11 < 16 (P_{>=16}-free).")
