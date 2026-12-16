# Check ALL 15 length-6 and 16 length-7 cyclic subwords of W16 = acbcbabcabcbcacb
# Classify each subword by its Z_2^3 parity vector and whether setting subword = 1
# immediately forces a C4 or C8 in a metabelian group!

W16 = "acbcbabcabcbcacb"

def reduce_free_involutions(w):
    st = []
    for ch in w:
        if st and st[-1] == ch:
            st.pop()
        else:
            st.append(ch)
    # Cyclic reduction (conjugation)
    while len(st) >= 2 and st[0] == st[-1]:
        st.pop()
        st.pop(0)
    return ''.join(st)

print("=== CYCLIC REDUCTION + PARITY OF ALL SUBWORDS OF W16 (LEN 3, 5, 6, 7) ===")
for L in (3, 5, 6, 7):
    seen = set()
    print(f"\nLength {L}:")
    for i in range(16):
        sub = (W16 + W16)[i:i+L]
        red = reduce_free_involutions(sub)
        par = (sub.count('a') % 2, sub.count('b') % 2, sub.count('c') % 2)
        key = (min(red, red[::-1]), par)
        if key not in seen:
            seen.add(key)
            note = ""
            if len(red) <= 4:
                note = "=> C4 or trivial!"
            elif sum(par) == 1:
                note = "=> single gen in G' => C4 or C8!"
            print(f"  sub={sub} -> cyc_red={red:8s} (len {len(red)}), par={par} {note}")
