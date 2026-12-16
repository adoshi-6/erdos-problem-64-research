#!/usr/bin/env python3
"""
Find a genuine non-bipartite {C4, C8, C16}-free cubic Cayley graph in PSL(2, 7) (n=168)
or S_5 (n=120) or a random 8-cover of Petersen (n=80), and test Candidate 3!
"""
import random
from test_candidate3_balaban_and_c16free import run_periph_xor_test


def build_psl2_7_c4c8c16_free():
    # PSL(2, 7) = SL(2, 7) / {+-I}, order 168
    p = 7
    def canon(M):
        a, b, c, d = M
        for x in (a, b, c, d):
            if x != 0:
                if x > p // 2:
                    return ((p - a) % p, (p - b) % p, (p - c) % p, (p - d) % p)
                return M
        return M

    def mul(A, B):
        return canon((
            (A[0]*B[0] + A[1]*B[2]) % p,
            (A[0]*B[1] + A[1]*B[3]) % p,
            (A[2]*B[0] + A[3]*B[2]) % p,
            (A[2]*B[1] + A[3]*B[3]) % p,
        ))

    def inv(A):
        return canon((A[3], (-A[1]) % p, (-A[2]) % p, A[0]))

    id_m = (1, 0, 0, 1)
    elems = set()
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a*d - b*c) % p == 1:
                        elems.add(canon((a, b, c, d)))
    elems = sorted(elems)
    idx = {e: i for i, e in enumerate(elems)}
    invs = [e for e in elems if e != id_m and mul(e, e) == id_m]
    non_invs = [e for e in elems if e != id_m and mul(e, e) != id_m]
    a0 = invs[0]  # All involutions are conjugate in PSL(2, 7)!
    for b in non_invs:
        bi = inv(b)
        if b > bi: continue
        S = [a0, b, bi]
        adj = [[idx[mul(e, s)] for s in S] for e in elems]
        # Check connected
        vis = {0}; st = [0]
        while st:
            u = st.pop()
            for nb in adj[u]:
                if nb not in vis:
                    vis.add(nb); st.append(nb)
        if len(vis) != len(elems):
            continue
        # Check {C4, C8, C16}-free from vertex 0
        bad = False
        for target in (4, 8, 16):
            st = [(0, [0], {0})]
            while st:
                cur, path, seen = st.pop()
                if len(path) == target:
                    if 0 in adj[cur]:
                        bad = True
                        break
                    continue
                for nb in adj[cur]:
                    if nb not in seen:
                        st.append((nb, path + [nb], seen | {nb}))
            if bad:
                break
        if not bad:
            print(f"Found {{C4, C8, C16}}-free PSL(2, 7) cubic Cayley graph (n=168)! b={b}", flush=True)
            return adj, "PSL(2,7) n=168"
    return None, None


def build_petersen_cover_c4c8c16_free(k=12, tries=500):
    rng = random.Random(123)
    pet = [set() for _ in range(10)]
    for i in range(5):
        pet[i].add((i + 1) % 5); pet[(i + 1) % 5].add(i)
        pet[5 + i].add(5 + (i + 2) % 5); pet[5 + (i + 2) % 5].add(5 + i)
        pet[i].add(5 + i); pet[5 + i].add(i)
    base_edges = [(u, v) for u in range(10) for v in pet[u] if u < v]
    n = 10 * k
    for t in range(tries):
        adj = [[] for _ in range(n)]
        for (u, v) in base_edges:
            perm = list(range(k))
            rng.shuffle(perm)
            for i in range(k):
                a, b = u * k + i, v * k + perm[i]
                adj[a].append(b); adj[b].append(a)
        # Check connected + {C4, C8, C16}-free
        vis = {0}; st = [0]
        while st:
            u = st.pop()
            for nb in adj[u]:
                if nb not in vis:
                    vis.add(nb); st.append(nb)
        if len(vis) != n:
            continue
        # Fast C4/C8/C16 check
        bad = False
        for target in (4, 8, 16):
            for start in range(n):
                st = [(start, [start], {start})]
                while st:
                    cur, path, seen = st.pop()
                    if len(path) == target:
                        if start in adj[cur]:
                            bad = True
                            break
                        continue
                    for nb in adj[cur]:
                        if nb > start and nb not in seen:
                            st.append((nb, path + [nb], seen | {nb}))
                if bad:
                    break
            if bad:
                break
        if not bad:
            print(f"Found {{C4, C8, C16}}-free {k}-cover of Petersen (n={n}, try {t+1})!", flush=True)
            return adj, f"{k}-cover(Petersen) n={n}"
    return None, None


if __name__ == "__main__":
    adj, label = build_psl2_7_c4c8c16_free()
    if adj is None:
        print("No {C4,C8,C16}-free Type I PSL(2,7); trying random 12-cover of Petersen...", flush=True)
        adj, label = build_petersen_cover_c4c8c16_free(k=12, tries=200)
    if adj is not None:
        run_periph_xor_test(label, adj, max_p_len=13, max_per_start=6, allowed_deltas=(1, 2), max_states=1500)
        run_periph_xor_test(label, adj, max_p_len=13, max_per_start=6, allowed_deltas=(1, 2, 3), max_states=1500)
