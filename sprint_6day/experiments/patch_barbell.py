#!/usr/bin/env python3
from pathlib import Path
import re

p = Path(r"C:\Users\Aryan\.gemini\antigravity\scratch\erdos-gyarfas-unified-architecture\sprint_6day\lean\AbelianVoltageDyadicBarbell.lean")
s = p.read_text(encoding="utf-8")

helper = """private theorem dpos {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h := by split <;> first | rfl | exact absurd h ‹_›
private theorem dneg {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h := by split <;> first | exact absurd ‹_› h | rfl

"""
s = s.replace("variable {G : Type} [AddAbGroup G]", helper + "variable {G : Type} [AddAbGroup G]", 1)

# Replace dite_eq_left.mpr (fun _ => rfl) -> dpos (by omega)
s = s.replace("dite_eq_left.mpr (fun _ => rfl)", "dpos (by omega)")
# Replace dite_eq_right.mpr (fun h => absurd h X) -> dneg X
s = re.sub(r"dite_eq_right\.mpr \(fun h => absurd h ([^)]+(?:\([^)]*\))?)\)", r"dneg \1", s)

# Fix pathFwd_end / pathBwd_end implicit d
s = s.replace("(pathFwd (b := b) ha g (d - 1) (by omega))", "(pathFwd (b := b) (d := d) ha g (d - 1) (by omega))")
s = s.replace("(pathBwd (a := a) hb g (d - 1) (by omega))", "(pathBwd (a := a) (d := d) hb g (d - 1) (by omega))")

# Fix if h0 : in walkSumNeg and walkComm
s = s.replace("if i.val = a + d then (BaseV.c2 ⟨0, by omega⟩, x)", "if h0 : i.val = a + d then (BaseV.c2 ⟨0, by omega⟩, x)")
s = s.replace("if i.val = M then (BaseV.c1 ⟨0, by omega⟩, x ⊞ y)", "if h0 : i.val = M then (BaseV.c1 ⟨0, by omega⟩, x ⊞ y)")
s = s.replace("if i.val = M + a + d then (BaseV.c2 ⟨0, by omega⟩, y)", "if h0 : i.val = M + a + d then (BaseV.c2 ⟨0, by omega⟩, y)")
# And replace if_pos / if_neg for those 3 dite's with dpos / dneg!
s = s.replace("if_pos h0", "dpos h0")
s = s.replace("if_neg h0", "dneg h0")
s = s.replace("if_pos hnxt", "dpos hnxt")
s = s.replace("if_pos h3a", "dpos h3a")
s = s.replace("if_neg h3a", "dneg h3a")
s = s.replace("if_pos h5a", "dpos h5a")
s = s.replace("if_neg h5a", "dneg h5a")
s = s.replace("if_pos h7a", "dpos h7a")
s = s.replace("if_neg h7a", "dneg h7a")
s = s.replace("if_neg (by omega : nxt.val ≠ a + d)", "dneg (by omega : nxt.val ≠ a + d)")
s = s.replace("if_neg (by omega : nxt.val ≠ M)", "dneg (by omega : nxt.val ≠ M)")
s = s.replace("if_neg (by omega : nxt.val ≠ M + a + d)", "dneg (by omega : nxt.val ≠ M + a + d)")

# Remove standalone `· omega` lines that were only needed for dite_eq_left
lines = s.splitlines()
out = []
for line in lines:
    if line.strip() == "· omega":
        continue
    out.append(line)
s = "\n".join(out) + "\n"

# Remove bullet `· ` right after rw [dpos/dneg ...] where `· omega` was removed
# Actually, if a bullet `· ` has only 1 goal, Lean 4 STILL accepts `· ` cleanly!
# Wait: check `Nat.pow_le_pow_right` in the final corollary
s = s.replace("Nat.pow_le_pow_right (by omega) hr", "Nat.pow_le_pow_right (by omega : 0 < 2) hr")
s = s.replace("Nat.pow_le_pow_right (by omega) hs", "Nat.pow_le_pow_right (by omega : 0 < 2) hs")
s = s.replace("Nat.pow_le_pow_right (by omega) hlt", "Nat.pow_le_pow_right (by omega : 0 < 2) hlt")

p.write_text(s, encoding="utf-8", newline="\n")
print("Patched AbelianVoltageDyadicBarbell.lean")
