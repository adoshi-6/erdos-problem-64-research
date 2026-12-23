#!/usr/bin/env python3
import day2_k23_universal_walks as m

r8 = m.find_all_cycles_in_bip(2)
r16 = m.find_all_cycles_in_bip(4)
c4 = {(1, 0), (0, 1), (1, -1)}
ok = c4 | set(r8.keys())

for f in [(2, 1), (3, -2), (3, -1), (3, 0)]:
    clean = [(w, sorted(a)) for w, a in r16[f] if a.issubset(ok)]
    print(f"Form {f}: {len(clean)} clean C16 walks (avoiding only C4 U C8)")
    if clean:
        best = min(clean, key=lambda x: len(x[1]))
        print(f"  Best walk: {best[0]}, avoids: {best[1]}")
    else:
        best = min(r16[f], key=lambda x: len(x[1] - ok))
        print(f"  Min extra avoids: {sorted(best[1] - ok)}, walk: {best[0]}")
