# 1. Verify W16_II = acbcbabcabcbcacb = 1 on a concrete finite metabelian group where ord(bc) = 2p (NOT 2!)
#    Take G = (Z_p^3) \rtimes (Z_2^3), wait: earlier Z_p^3 \rtimes Z_2^3 had C4!
#    To avoid C4 and have ord(bc) = 2p, take the wreath-like metabelian group:
#    Free metabelian quotient mod p: G/G' = Z_2^3 = <a_bar, b_bar, c_bar>,
#    and G' = M = Z_p[Z_2^3]^3 / <(1+a_bar)e_a, (1+b_bar)e_b, (1+c_bar)e_c> (the exact Magnus module mod p!).
#    In this group, |G| = 8 * p^12, a^2 = b^2 = c^2 = 1, [G,G] is abelian of exponent p, and ord(bc) = 2p!
#    Even simpler: test on ALL 8 characters of Z_2^3 (for each chi in {+1,-1}^3, chi(g) in {+1,-1},
#    and for chi=(1,1,1) it's just abelian Z_2^3).
#    Wait: why did Z_p^3 \rtimes Z_2^3 have C4 earlier? Because a and b had NO relation? No:
#    let's check the EXACT shortest cycle in the Magnus group M_p = <a,b,c | a^2=b^2=c^2=1, G''=1, (G')^p=1> for p = 5, 7, 11!

def eval_in_magnus_mod_p(word, p):
    # Represent element of M_p as (pa, pb, pc, vec_of_7_coords) where coord k corresponds to nontrivial char chi_k of Z_2^3
    # Wait: in Magnus embedding, each generator g in {a,b,c} maps to (g_bar, e_g) in Z_2^3 \ltimes M.
    # For each nontrivial char chi of Z_2^3:
    # - if chi(g) = -1, e_g(chi) is a FREE basis vector (1, 0, 0) / (0, 1, 0) / (0, 0, 1) in F_p^3!
    # - if chi(g) = +1, (1 + chi(g)) e_g(chi) = 2 e_g(chi) = 0 => e_g(chi) = 0 (since p odd)!
    # Let's represent M_p EXACTLY (ZERO loss of faithfulness!) over F_p!
    # State = (pa, pb, pc, tuple of 7 triples in F_p^3)
    chars = [
        (-1, -1, -1),
        (-1, -1,  1),
        (-1,  1, -1),
        ( 1, -1, -1),
        (-1,  1,  1),
        ( 1, -1,  1),
        ( 1,  1, -1),
    ]
    def step(state, ch):
        pa, pb, pc, vecs = state
        idx = {'a': 0, 'b': 1, 'c': 2}[ch]
        npa = pa ^ (1 if idx == 0 else 0)
        npb = pb ^ (1 if idx == 1 else 0)
        npc = pc ^ (1 if idx == 2 else 0)
        new_vecs = []
        for k, (sa, sb, sc) in enumerate(chars):
            # Current sign chi(current_elem)
            cur_s = (sa if pa else 1) * (sb if pb else 1) * (sc if pc else 1)
            gs = (sa, sb, sc)[idx]
            vx, vy, vz = vecs[k]
            if gs == -1:
                if idx == 0: vx = (vx + cur_s) % p
                elif idx == 1: vy = (vy + cur_s) % p
                else: vz = (vz + cur_s) % p
            new_vecs.append((vx, vy, vz))
        return (npa, npb, npc, tuple(new_vecs))

    ident = (0, 0, 0, tuple((0, 0, 0) for _ in range(7)))
    cur = ident
    prefs = [cur]
    for ch in word:
        cur = step(cur, ch)
        prefs.append(cur)
    return cur == ident, len(set(prefs[:-1])), prefs

W16 = "acbcbabcabcbcacb"
for p in [3, 5, 7, 11]:
    is_id, n_dist, prefs = eval_in_magnus_mod_p(W16, p)
    print(f"EXACT Magnus mod p={p:2d}: W16 == 1? {is_id}, distinct prefixes = {n_dist}/16")

# Also check ALL subwords of W16 of length 3, 5, 6, 7 (cyclic!) to see what relations could cause a collision!
print("\n=== ALL CYCLIC SUBWORDS OF W16 OF LENGTH <= 8 ===")
for L in (3, 4, 5, 6, 7, 8):
    subs = set()
    for i in range(16):
        sub = (W16 + W16)[i:i+L]
        # Canonicalize up to reversal
        rev = sub[::-1]
        subs.add(min(sub, rev))
    print(f"  len {L}: ({len(subs)} distinct) {sorted(subs)}")
