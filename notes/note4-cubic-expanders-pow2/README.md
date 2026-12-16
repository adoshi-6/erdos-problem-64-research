# cubic-expander-power-of-2-cycles

Companion code and verification data for *Bounded-Size Cycle Adjusters in Locally Expanding Cubic Graphs* (Note 4, `v0.2` rescoped after audit).

## Summary of Results

1. **Theorem 1 (Single $+1$/$+2$ Adjuster Theorem, proved):** In any sufficiently large $C_4$-free 3-regular graph that is both an $\alpha$-expander ($0 < \alpha \le 1/3$) and a $(C_0(\alpha, \beta) \log_2 n, \beta)$-local expander with $\beta > 1/2$, there exists a theta-graph adjuster $J$ of size $O_{\alpha, \beta}(\log n)$ attached by two vertex-disjoint paths to the remaining $(\alpha/2)$-expander $U'$, whose two simple paths between its attachment vertices differ by 1 (if $G$ is non-bipartite) or 2 (if $G$ is bipartite).
2. **Proposition 1 ($C_4$-Free Pendant $k$-Subdivision Obstruction, proved + verified):** Subdividing every edge of a 3-regular $\alpha_0$-expander $k \ge 2$ times and attaching an 11-vertex Petersen-minus-edge pendant by a single bridge to each subdivision vertex yields a $C_4$-free 3-regular $\Theta(\alpha_0/k)$-expander on $n = m(1 + 18k)$ vertices whose giant 2-connected block has all cycle lengths divisible by $k+1$ (verified on the Petersen base at $k = 2$: $n = 370$, girth 5).
3. **2-Connected 2-Attachment Cubic Gadget Diagnostic (exhaustively verified up to isomorphism for $n \le 10$):** Across all $1 + 3 + 13 + 83 = 100$ unlabeled isomorphism classes for $n \in \{4, 6, 8, 10\}$ (plus configuration-model samples for $n \in \{12, 14, 16\}$), zero gadgets lack both a $+1$ and a $+2$ path-length difference (`max_gcd = 2`).
4. **Open Bottlenecks (explicitly documented in the paper):** Closing Friedman and Krivelevich's $O(1/\alpha)$ additive cycle-length window to hit exact powers of 2 in cubic expanders remains open at two specific points: (i) short vertex-disjoint routing of $O(1/\alpha)$ pairs in bounded-degree ($\Delta = 3$) expanders, and (ii) non-circular attachment of a flexible chain to both the external tree $T_0$ and the internal expander $U_1$.

## Reproduction

Requires Python 3.10+ (standard library only):

```bash
python3 scripts/verify_audit_fixes.py
python3 scripts/test_collar_and_block.py
```

Both scripts run in under 4 seconds and regenerate `data/`. GitHub Actions CI (`.github/workflows/verify.yml`) runs both scripts and checks all quantitative claims on every push.
