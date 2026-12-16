# Note 8: Small-Cut Certificates, Parity Impossibility, and 3-Edge-Cut Classification for Minimal Erdős-Gyárfás Counterexamples

Companion repository for Note 8.

## Contents

- `paper/note8_cut_certificates_and_traps.tex` / `.pdf`: Manuscript proving:
  1. **Unconditional $2$-edge-cut certificate** ($r_1 \ne r_2$ for terminal paths of length $2^{r_i} - 1$ across any $2$-edge-cut with four distinct endpoints in a minimal counterexample).
  2. **Bipartite parity impossibility** ($3(|X| - |Y|) = 2$, so no bipartite $2$-attachment cubic gadget has both attachments in the same color class).
  3. **Ring implication** ($\max S_H \le 2\min S_H$ for a power-of-$2$-free $2$-attachment cubic gadget immediately disproves Erdős Problem #64 via a cyclic ring $R_t(H)$).
  4. **Exhaustive $3$-edge-cut classification ($n \le 15$) and N3 residue-window trap census** via `nauty-geng`.
- `scripts/verify_note8_cuts.py`: Reproduces both `nauty-geng` enumerations (N3 traps through $n = 14$ and N4 $3$-attachment classification through $n = 15$, confirming zero spectrum-dominated reductions).

## Reproduction

```bash
python3 scripts/verify_note8_cuts.py
```

Requires `nauty-geng` (or `geng`) in `PATH`.
