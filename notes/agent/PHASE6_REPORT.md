# Phase 6 Report: Engel-Word Simplicity, SFE Degree Obstruction, Burkhart Lemma 1.2 Audit, and Non-Solvable Simple Group Census

Date: 2026-12-21 / 2026-12-22 UTC  
Branch: `agent-loop` (strictly additive; no existing verified files edited)  
Background SMS job `k = 2` at `n = 34` (`task-8729`, 3 cores on `eq-server-ts`): untouched throughout Phase 6.

## Summary of What Was Established

In Phase 6, we established four concrete results across Tasks A through D: (A) on all 91 Type-I ($b \in N$) connected cubic Cayley graphs across nilpotency classes $c \in \{2, 3, 4, 5\}$ of our odd $p$-group semidirect census, the recursive Engel word $W_c$ of exact reduced length $2^{c+2}$ is a simple cycle in 91/91 cases with zero prefix collisions; (B) no 3-regular graph (and hence no cubic Cayley graph $|S| = 3$) can contain a symmetric figure-eight (SFE), because two simple cycles meeting at a single vertex $v$ require $\deg(v) \ge 4$, which kills the SFE lifting architecture for cubic solvable Cayley graphs outright; (C) auditing the exact LaTeX proof of Burkhart (`arXiv:2611.05060`, Lemma 1.2) isolates exactly two places where odd $|G|$ is used (bijective lifting $S_0 \to \overline{S}$ when a non-involution maps to an involution, and ruling out an order-4 automorphism when $|a| = 5$), while a degree-4 even-order computational test on solvable groups of orders $20, 40, 60$ with $4 \mid |G|$ and $5 \mid |A|$ found 309/309 SFE lifts succeeding with zero failures; and (D) an exhaustive cubic Cayley census across 14 non-solvable simple groups of orders 60 to 7,920 ($A_5, L_2(7), A_6, L_2(8), L_2(11), L_2(13), L_2(17), A_7, L_2(19), L_2(16), L_3(3), U_3(3), L_2(23), M_{11}$) covered 4,782 connected cubic Cayley graph orbit representatives, all 4,782/4,782 of which contain $C_{32}$ (383 avoid $\{C_4, C_8, C_{16}\}$, 0 counterexample candidates).

---

## Task A: Engel-Word Simplicity Census

### Exact Definition
For a Type-I generating set $S = \{a, b, b^{-1}\}$ of $G = N \rtimes C_2$ with $a^2 = 1$ and $b \in N$ ($\operatorname{class}(N) = c$), define:
- $W_1 = [a b a, b] = a b a b a b^{-1} a b^{-1}$ (reduced length $8 = 2^3$),
- $W_k = [W_{k-1}, b] = W_{k-1} \cdot b \cdot W_{k-1}^{-1} \cdot b^{-1}$ for $k \ge 2$.

Because $W_{k-1}$ starts with $a$ and ends with $b^{-1}$, the product $W_{k-1} \cdot b$ cancels the trailing $b^{-1}$, giving reduced length $(L - 1) + L + 1 = 2L = 2^{k+2}$ at every step $k \ge 1$. Since $W_k \in \gamma_{k+1}(N)$, $W_c = 1$ identically whenever $\operatorname{class}(N) \le c$.

### Census Results ([phase6_taskA_engel.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskA_engel.g))

| Class $c$ | Odd Orders $\|N\|$ | Reduced Length $\|W_c\|$ | Type-I ($b \in N$) Reps | Simple $W_c$ Cycles | Prefix Collisions |
|---:|---|---:|---:|---:|---:|
| 2 | $27, 81, 125, 243, 343$ | 16 | 30 | **30** | 0 |
| 3 | $81, 243$ | 32 | 33 | **33** | 0 |
| 3 | $625$ | 32 | 10 | **10** | 0 |
| 4 | $243$ | 64 | 12 | **12** | 0 |
| 5 | $729$ | 128 | 6 | **6** | 0 |
| **Total** | | | **91** | **91** | **0** |

### Free Class-$c$ Structural Analysis
Setting $u = aba \in N$ and $v = b \in N$, we have $N = \langle u, v \rangle$ and conjugation by $a$ swaps $u \leftrightarrow v$.
- For $c = 2$: $[u, v] = 1$ forces $N$ abelian, contradicting $\operatorname{class}(N) = 2$.
- For $c = 3$: the Hall basis of $\gamma_3(N)/\gamma_4(N)$ for 2-generated $N$ consists of $[u, v, u]$ and $[u, v, v]$. Since $a$ swaps $u \leftrightarrow v$, conjugation by $a$ sends $[u, v, v] \mapsto [v, u, u] = [u, v, u]^{-1}$. Thus $[u, v, v] = 1 \iff [u, v, u] = 1 \iff \gamma_3(N) = 1$, contradicting $\operatorname{class}(N) = 3$.
- For $c \ge 4$: early vanishing $[u, v, v, v] = 1$ with $[u, v, u, v] \ne 1$ is algebraically possible in general 2-generated class-4 groups, though no such collapse occurred in our census up to class 5. If $W_k = 1$ holds for some minimal $k < c$, then $W_k$ itself provides a shorter candidate power-of-2 cycle of length $2^{k+2}$. Proving prefix distinctness of $W_k$ for minimal $k$ in general remains open.

---

## Task B: Symmetric Figure-Eight (SFE) Obstruction

### Exact Proof (Cubic Impossibility)
Let $\Gamma$ be any simple graph containing two simple cycles $C_1, C_2$ with $|V(C_1) \cap V(C_2)| = 1$, say $V(C_1) \cap V(C_2) = \{v\}$. Each cycle uses two distinct edges incident to $v$. If $C_1$ and $C_2$ shared an edge $vw$, then $w \ne v$ would lie in $V(C_1) \cap V(C_2)$, contradicting $|V(C_1) \cap V(C_2)| = 1$. Therefore the four incident edges at $v$ are distinct, forcing $\deg_\Gamma(v) \ge 4$.

**Consequence:** Zero 3-regular graphs, and zero cubic Cayley graphs ($|S| = 3$), contain a symmetric figure-eight. Before halting the Task B cubic run (`task-8980`), our exact C SFE checker [phase6_sfe_checker.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_sfe_checker.c) confirmed `SFE = 0` on 1,034/1,034 abelian-by-$C_2$ cubic Cayley graphs up to order 64. Burkhart's `arXiv:2611.05060` theorem uses SFEs because an odd-order group has no involutions, so every symmetric generating set with $|S| \ge 3$ automatically has even size $|S| \ge 4$.

---

## Task C: Audit of Burkhart `arXiv:2611.05060` Lemma 1.2

We fetched the LaTeX source of Burkhart (`arXiv:2611.05060`, `main.tex`, Lemma 1.2 at lines 63–66, Proof at lines 90–195).

### Complete Inventory of Odd-Order Uses in Lemma 1.2
1. **Bijective lift $S_0 \subset S \to \overline{S}$ (line 91):** Uses odd $|G|$ so that $\overline{S}$ contains no involutions, allowing an inverse-closed subset $S_0 \subset S$ in bijection with $\overline{S}$ so that $p : \operatorname{Cay}(G_0, S_0) \to \operatorname{Cay}(\overline{G}_0, \overline{S})$ is a topological covering. For even $|G|$, this fails if and only if some involution $\bar{s} \in \overline{S}$ has no involution preimage in $S$ (every lift $s \in S$ of $\bar{s}$ has $s \ne s^{-1}$, doubling the fiber over $\bar{s}$).
2. **Distinctness of $V_0 = \{a^{\pm 1}, b^{\pm 1}\}$ and $(ab)^2 \ne 1, (ab^{-1})^2 \ne 1$ (line 194):** Uses only odd $|A|$, since $a, b \in A$. This holds for arbitrary even $|G|$ whenever $|A|$ is odd.
3. **Eliminating $|a| = 5$ (line 194):** When $ab = a^{-1}$ (so $b = a^{-2}$), $|a| = 5$ gives $g_1^{-1} a g_1 = a^3$, so conjugation by $g_1 \in G_0$ induces an order-4 automorphism of $\langle a \rangle$, contradicting odd $|g_1|$. For even $|G|$, this step still holds whenever $4 \nmid |G|$ (including all $N \rtimes C_2$ with $|N|$ odd), and can only fail when $4 \mid |G|$ and $5 \mid |A|$.

### Verdict and Degree-4 Computational Test
- **Degree 3 ($|S| = 3$):** The SFE lifting route is dead for cubic solvable Cayley graphs because no cubic quotient or cover has an SFE (Task B).
- **Degree 4 ($|S| = 4$):** To test whether the $|a| = 5, 4 \mid |G|$ and coset-collapse obstructions break SFE lifting at degree 4, we ran [phase6_taskC_deg4.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskC_deg4.g) on all solvable groups of orders $20, 40, 60$ with an odd minimal normal subgroup $A$ of order divisible by 5 (`532` `(G, S, A)` triples). Whenever $\operatorname{Cay}(G/A, \overline{S})$ had an SFE (`309` triples), $\operatorname{Cay}(G, S)$ also had an SFE (`309/309`, `fail_col0 = 0`, `fail_col1 = 0`).

---

## Task D: Non-Solvable Simple Groups Cubic Cayley Census (Data Only)

Exhaustive enumeration up to $\operatorname{Aut}(G)$-orbits using [phase6_taskD_nonsolvable.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskD_nonsolvable.g), [phase6_taskD_ext.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskD_ext.g), and the exact C meet-in-the-middle cycle checker [phase6_cycle_checker_big.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_cycle_checker_big.c).

| Group | Order | Cubic Cayley Reps | $C_4$ | $C_8$ | $C_{16}$ | $C_{32}$ | All Pair-Product Orders Non-$2^k$ | Smallest Forced $2^k$ | Avoid $\{C_4, C_8, C_{16}\}$ | Avoid $\{C_4, C_8, C_{16}, C_{32}\}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_5$ | 60 | 22 | 9 | 12 | 22 | 22 | 13 | 16 | 0 | 0 |
| $L_2(7)$ | 168 | 12 | 1 | 8 | 12 | 12 | 3 | 16 | 0 | 0 |
| $A_6$ | 360 | 30 | 1 | 22 | 30 | 30 | 7 | 16 | 0 | 0 |
| $L_2(8)$ | 504 | 156 | 42 | 48 | 145 | 156 | 114 | 32 | 5 | 0 |
| $L_2(11)$ | 660 | 86 | 12 | 14 | 85 | 86 | 74 | 32 | 1 | 0 |
| $L_2(13)$ | 1,092 | 340 | 57 | 65 | 326 | 340 | 283 | 32 | 8 | 0 |
| $L_2(17)$ | 2,448 | 718 | 96 | 284 | 652 | 718 | 172 | 32 | 31 | 0 |
| $A_7$ | 2,520 | 57 | 2 | 24 | 50 | 57 | 32 | 32 | 4 | 0 |
| $L_2(19)$ | 3,420 | 712 | 90 | 103 | 597 | 712 | 622 | 32 | 76 | 0 |
| $L_2(16)$ | 4,080 | 990 | 153 | 162 | 817 | 990 | 837 | 32 | 83 | 0 |
| $L_3(3)$ | 5,616 | 55 | 2 | 25 | 45 | 55 | 26 | 32 | 6 | 0 |
| $U_3(3)$ | 6,048 | 16 | 0 | 6 | 15 | 16 | 8 | 32 | 1 | 0 |
| $L_2(23)$ | 6,072 | 1,360 | 165 | 461 | 1,074 | 1,360 | 891 | 32 | 160 | 0 |
| $M_{11}$ | 7,920 | 228 | 2 | 110 | 204 | 228 | 96 | 32 | 8 | 0 |
| **Total** | | **4,782** | **632** | **1,344** | **4,074** | **4,782** | **3,238** | **32** | **383** | **0** |

Zero counterexample candidates were found across all 4,782 graphs.

---

## Files Added in Phase 6
- [scripts/agent/phase6_taskA_engel.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskA_engel.g)
- [scripts/agent/phase6_run_taskA.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_run_taskA.sh)
- [scripts/agent/phase6_sfe_checker.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_sfe_checker.c)
- [scripts/agent/phase6_taskB_sfe.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskB_sfe.g)
- [scripts/agent/phase6_run_taskB.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_run_taskB.sh)
- [scripts/agent/phase6_taskC_lifting.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskC_lifting.g)
- [scripts/agent/phase6_run_taskC.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_run_taskC.sh)
- [scripts/agent/phase6_taskC_deg4.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskC_deg4.g)
- [scripts/agent/phase6_cycle_checker_big.c](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_cycle_checker_big.c)
- [scripts/agent/phase6_taskD_nonsolvable.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskD_nonsolvable.g)
- [scripts/agent/phase6_taskD_ext.g](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskD_ext.g)
- [scripts/agent/phase6_run_taskD.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_run_taskD.sh)
- [scripts/agent/phase6_taskCD_extra.sh](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/scripts/agent/phase6_taskCD_extra.sh)
- [logs/agent/phase6.log](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/logs/agent/phase6.log)
- [notes/agent/PHASE6_REPORT.md](file:///C:/Users/Aryan/.gemini/antigravity/scratch/erdos-gyarfas-unified-architecture/notes/agent/PHASE6_REPORT.md)
