# Exact Even Cycle Lengths and Power-of-2 Cycles in High-Girth Cubic Graphs (Note 6)

Companion repository for Note 6 (*Exact Even Cycle Lengths and Power-of-2 Cycles in High-Girth Cubic Graphs*).

## Main Theorem

There exist absolute constants $C_0, C, c, n_0 > 0$ such that every finite simple $3$-regular graph $G$ on $n \ge n_0$ vertices (with no expansion, connectivity, or symmetry hypothesis) satisfying
$$\operatorname{girth}(G) > C_0 (\log_2 \log_2 n)^4$$
contains a subgraph $H$ on $n_H \ge 2^{0.48 \operatorname{girth}(G)}$ vertices such that $H$ contains a simple cycle of every even length $\ell \in [C \log^6 n_H, c n_H / \log^8 n_H]$ (and every integer length in that interval if $H$ is non-bipartite). In particular, $G$ contains $\Omega(\operatorname{girth}(G))$ simple cycles of power-of-$2$ length.

The proof is self-contained in the manuscript:
1. Komlos-Szemeredi scale-dependent $(\varepsilon, k)$-sublinear expander extraction at average degree $d(G) = 3$ (Lemma 1), yielding $H \subseteq G$ with $d(H) \ge 2.97$, $\delta(H) \ge 2$, and $\Delta(H) \le 3$.
2. Sublinear-rate $\Delta \le 3$ versions of the connecting, egg, enlarging, lengthening, and scale-dependent pigeonhole expansion lemmas (Lemmas 2 to 6).
3. Degree-3-preserving shortcutting from $H - V_2(H) - B_H^R(W)$ plus a parity adjuster from a shortest odd cycle (Lemma 7).

## Verification

Run the numerical inequality verifier (this script checks only the explicit numerical constants and log-space asymptotic inequalities; it does not formally verify the graph-theoretic proof):

```bash
python3 scripts/verify_note6_constants.py
```

Expected output:

```text
EXTRACTION_PARAMS delta=0.01 c1=0.020149 eps=0.001980 k=41018
ALL_NOTE6_INEQUALITIES_VERIFIED
ALL_NOTE6_CHECKS_PASSED
```

Verify file integrity:

```bash
sha256sum -c SHA256SUMS.txt
```

## Contents

- `scripts/verify_note6_constants.py`: numerical check of all constants and log-space asymptotic inequalities in Lemmas 1 to 7 and Theorem 1.
- `.github/workflows/verify.yml`: CI workflow running the verifier and `sha256sum -c SHA256SUMS.txt`.
- `SHA256SUMS.txt`: SHA-256 hashes of the tracked repository files.
- `paper/`: manuscript source (`.tex`) and compiled PDF (added after the `v0.1` code-only tag).
