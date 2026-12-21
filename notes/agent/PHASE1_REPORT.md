# Phase 1 Report: `k = 2` Rung with `SMS` (`smsg` + `Pow2CyclePropagator`)

## One-Page Summary
- **Controls (Phase 1b): `100%` PASSED before trusting any UNSAT.**
  - Control 1 (`k = 2` `{C_4, C_8}`-free connected counts): `0, 0, 3, 32, 533` for `n = 16, 18, 20, 22, 24`, matching `geng_c8` identically (`0.25s` to `21.15s`).
  - Control 2 (`Cubic n = 24` `{C_4, C_8}`-free, no girth restriction): found **exactly `4` graphs** (Markstrom's) in `1.72s`; independent brute-force cycle DFS confirmed `C4 = False, C8 = False, C16 = True` on all `4 / 4`.
  - Control 3 (`Cubic n = 24, 26, 28, 30, 32` with vs without `girth >= 5`): `5 / 5` agree (`UNSAT`).
- **Completed `k = 2` Rung Results (`n <= 30`, all-powers-of-2-free):**
  - `n = 28`: `UNSAT` (`1,323.81s`, 1 core, `Pow2CyclePropagator`).
  - `n = 30`: `UNSAT` (`10,386.14s`, 4 cores, `366` cubes with `--cube-file-test` completeness `Result: 20`).
- **Currently Running (`n = 32`, `--pow2-max-len 32`):** Running on `3` cores of `eq-server-ts` (`1` core free, 24h kill-switch) via `scripts/agent/run_phase1_k2_n32.py`. This report will be updated when `n = 32` completes or hits the 24h kill-switch.

---

## Exact Commands and Raw Outputs (Controls)

Command:
```bash
ssh eq-server-ts "wsl -d Debian /root/sms/.venv/bin/python3 -u run_phase1_controls.py"
```
Raw output (`exit code 0`):
```text
=== CONTROL 1: k=2 {C4, C8}-FREE CONNECTED COUNTS (n=16,18,20,22,24) ===
  k=2 n=16: found=   0 (expected   0) match=True in   0.25s (rc=20)
  k=2 n=18: found=   0 (expected   0) match=True in   0.53s (rc=20)
  k=2 n=20: found=   3 (expected   3) match=True in   1.33s (rc=20)
  k=2 n=22: found=  32 (expected  32) match=True in   4.73s (rc=20)
  k=2 n=24: found= 533 (expected 533) match=True in  21.15s (rc=20)

=== CONTROL 2: CUBIC n=24 {C4, C8}-FREE (NO GIRTH RESTRICTION -> MUST BE 4 MARKSTROM) ===
  Cubic n=24 {C4,C8}-free (no girth): found=4 (expected 4) in 1.72s (rc=20)
    M24[0] g6=W???????G@_G?R?`?a?S?B?GO_@A?aK?@o??c?@D?A?X???: C4=False, C8=False, C16=True
    M24[1] g6=W???????G@_G?b?s?__Q?B?GO_@C?IG?`o??c??D???x???: C4=False, C8=False, C16=True
    M24[2] g6=W???????GB_W@P@_@??O`C?GQ?H@?AGA@_?Ae??D???W??@: C4=False, C8=False, C16=True
    M24[3] g6=W???????G@_H?_?o_g_O_D??W?P@?AG?P_?Aa?_DC??Y???: C4=False, C8=False, C16=True

=== CONTROL 3: CUBIC n=24,26,28,30,32 WITH vs WITHOUT GIRTH>=5 ===
  Cubic n=24 (maxL=16): no_g5=0 (  1.01s, rc=20) | g5=0 (  0.67s, rc=20) | agree=True
  Cubic n=26 (maxL=16): no_g5=0 (  1.94s, rc=20) | g5=0 (  1.11s, rc=20) | agree=True
  Cubic n=28 (maxL=16): no_g5=0 (  4.33s, rc=20) | g5=0 (  2.05s, rc=20) | agree=True
  Cubic n=30 (maxL=16): no_g5=0 ( 11.25s, rc=20) | g5=0 (  4.57s, rc=20) | agree=True
  Cubic n=32 (maxL=32): no_g5=0 ( 44.69s, rc=20) | g5=0 ( 11.94s, rc=20) | agree=True
```
