# Phase 2 Report: Lean 4 Episode-Loop Pilot Calibration

## One-Page Summary
- **Goal:** Calibrate the formal-statement-first episode loop on 3 already-proved lemmas (easy, medium, hard) stripped to `sorry` without viewing their original proofs.
- **Result:** **`3 / 3` SOLVED** in **1 episode** (`1` to `2` edits each, total wall time `< 2 minutes`), unlocking Phase 3.
- **Statement Validation:** All 3 theorem signatures in `lean/agent/Pilot.lean` are byte-identical to their originals in `lean/ErdosGyarfasReductions.lean` and `lean/CyclicSylow2.lean`, compile with `exit code 0`, `0` errors, `0` `sorry`/`sorryAx`, and depend only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Pilot Calibration Table

| Tier | Theorem | Source File | Status | Episodes | Edits | Wall Time | Axioms |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Easy | `bipartite_4att_split_2_2` | `lean/ErdosGyarfasReductions.lean:501` | **SOLVED** | `1` | `1` | `< 5s` | `[propext, Classical.choice, Quot.sound]` |
| Medium | `gcd_divides_two_pow_half` | `lean/CyclicSylow2.lean:92` | **SOLVED** | `1` | `2` | `~20s` | `[propext, Classical.choice, Quot.sound]` |
| Hard | `shift_closed_cannot_imply_mersenne` | `lean/ErdosGyarfasReductions.lean:718` | **SOLVED** | `1` | `2` | `~25s` | `[propext, Classical.choice, Quot.sound]` |

## Exact Command and Raw Output
Command:
```bash
ssh eq-server-ts "wsl -d Debian /root/.elan/bin/lean Pilot.lean"
```
Raw output (`exit code 0`):
```text
'AgentPilot.bipartite_4att_split_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentPilot.gcd_divides_two_pow_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentPilot.shift_closed_cannot_imply_mersenne' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Notes / Lessons Learned
- Standalone Lean `4.37.0-rc2` (without Mathlib) does not provide `set`, `conv_lhs`, or `classical` tactics; using direct `calc` blocks and `@ite _ P (Classical.propDecidable _)` closes all three cleanly with zero external dependencies.
- Zero `sorry`, zero unverified citations.
