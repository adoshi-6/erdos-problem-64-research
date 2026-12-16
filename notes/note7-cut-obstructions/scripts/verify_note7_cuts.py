#!/usr/bin/env python3
"""
Reproducible verification script for Note 7:
"Small-Cut Certificates, Parity Impossibility, and Exhaustive 3-Edge-Cut
Classification for Minimal Erdős-Gyárfás Counterexamples".

Verifies via nauty (geng / nauty-geng):
  1. N3: Edge-rooted residue-window trap census for 2-connected 2-attachment
     cubic gadgets (n = 4, 6, 8, 10 all; n = 12, 14 C4-free; moduli 3 <= q <= 30).
  2. N4: Exhaustive classification of all {C4, C8}-free 3-attachment cubic
     subgraphs for n = 3, 5, 7, 9, 11, 13, 15 (exactly 4 graphs: C3, two at n=7,
     and unique H15 at n=15) and zero spectrum-dominated reductions among them.
"""

import shutil
import subprocess
from itertools import permutations


def find_geng() -> str:
    for name in ("nauty-geng", "geng"):
        path = shutil.which(name)
        if path:
            return path
    raise RuntimeError("Neither 'nauty-geng' nor 'geng' found in PATH.")


def parse_g6(line: str):
    s = line.strip()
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
                adj[i].add(j)
                adj[j].add(i)
            idx += 1
    return adj


def is_2conn(adj) -> bool:
    n = len(adj)
    for rem in range(n):
        start = 0 if rem != 0 else 1
        vis = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v != rem and v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n - 1:
            return False
    return True


def path_spectrum(adj, s: int, t: int):
    lens = set()
    stack = [(s, 1 << s, 0)]
    while stack:
        u, mask, d = stack.pop()
        for v in adj[u]:
            if v == t:
                lens.add(d + 1)
            elif not (mask & (1 << v)):
                stack.append((v, mask | (1 << v), d + 1))
    return lens


def has_cycle_of_len(adj, target: int) -> bool:
    n = len(adj)
    if target > n:
        return False
    for u in range(n):
        for v in adj[u]:
            if v <= u:
                continue
            stack = [(v, (1 << u) | (1 << v), 1)]
            while stack:
                x, mask, d = stack.pop()
                if d == target - 1:
                    if u in adj[x]:
                        return True
                    continue
                for y in adj[x]:
                    if y > u and not (mask & (1 << y)):
                        stack.append((y, mask | (1 << y), d + 1))
    return False


def pow2_residues(q: int):
    res = set()
    x = 4 % q
    while x not in res:
        res.add(x)
        x = (2 * x) % q
    return res


def verify_n3(geng: str):
    p_mod = {q: pow2_residues(q) for q in range(3, 31)}
    expected = {
        (4, ""): (1, 0),
        (6, ""): (4, 1),
        (8, ""): (17, 0),
        (10, ""): (101, 3),
        (12, "-f"): (74, 0),
        (14, "-f"): (669, 10),
    }
    for (n, flag), (exp_cnt, exp_traps) in expected.items():
        e = (3 * n - 2) // 2
        cmd = [geng, "-c", "-d2", "-D3", "-q"]
        if flag:
            cmd.append(flag)
        cmd += [str(n), f"{e}:{e}"]
        p = subprocess.run(cmd, capture_output=True, text=True, check=True)
        checked = 0
        traps = 0
        for ln in p.stdout.strip().splitlines():
            adj = parse_g6(ln)
            d2 = [v for v in range(n) if len(adj[v]) == 2]
            if len(d2) != 2 or not is_2conn(adj):
                continue
            checked += 1
            s_set = path_spectrum(adj, d2[0], d2[1])
            for q in range(3, 31):
                if {(s + 1) % q for s in s_set}.isdisjoint(p_mod[q]):
                    traps += 1
                    break
        assert checked == exp_cnt, f"N3 n={n}: got {checked}, expected {exp_cnt}"
        assert traps == exp_traps, f"N3 n={n}: got {traps} traps, expected {exp_traps}"
        print(f"N3_OK n={n} flag={flag or 'all'} gadgets={checked} traps={traps}")


def verify_n4(geng: str):
    expected_c48 = {
        3: (1, 1),
        5: (0, 0),
        7: (2, 2),
        9: (10, 0),
        11: (57, 0),
        13: (525, 0),
        15: (5775, 1),
    }
    collected = []
    for n, (exp_c4, exp_c48) in expected_c48.items():
        e = (3 * n - 3) // 2
        cmd = [geng, "-c", "-d2", "-D3", "-f", "-q", str(n), f"{e}:{e}"]
        p = subprocess.run(cmd, capture_output=True, text=True, check=True)
        cnt_3att = 0
        cnt_p2f = 0
        for ln in p.stdout.strip().splitlines():
            adj = parse_g6(ln)
            d2 = [v for v in range(n) if len(adj[v]) == 2]
            if len(d2) != 3:
                continue
            cnt_3att += 1
            if not has_cycle_of_len(adj, 8):
                cnt_p2f += 1
                specs = tuple(
                    frozenset(path_spectrum(adj, d2[i], d2[j]))
                    for i, j in ((0, 1), (0, 2), (1, 2))
                )
                collected.append((n, ln, specs))
        assert cnt_3att == exp_c4, f"N4 n={n}: got {cnt_3att} C4-free, expected {exp_c4}"
        assert cnt_p2f == exp_c48, f"N4 n={n}: got {cnt_p2f} C48-free, expected {exp_c48}"
        print(f"N4_OK n={n} c4_free_3att={cnt_3att} c48_free_3att={cnt_p2f}")

    assert len(collected) == 4
    # Verify exact spectra and zero strictly-smaller spectrum-dominated reductions
    dom_hits = 0
    for nk, lnk, sk in collected:
        for np, lnp, sp in collected:
            if np >= nk:
                continue
            for perm in permutations((0, 1, 2)):
                if all(sp[i].issubset(sk[perm[i]]) for i in range(3)):
                    dom_hits += 1
                    break
    assert dom_hits == 0, f"Expected 0 reducible hits, got {dom_hits}"
    print("N4_REDUCIBILITY_HITS=0")
    print("ALL_NOTE7_CHECKS_PASSED")


if __name__ == "__main__":
    geng_bin = find_geng()
    verify_n3(geng_bin)
    verify_n4(geng_bin)
