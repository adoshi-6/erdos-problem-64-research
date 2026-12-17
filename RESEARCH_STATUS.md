# Erdos Problem #64 Research Status: Exact Problem Left & Complete Audit of Tried Approaches

**Conjecture (Erdos-Gyarfas, 1995):** Every finite simple graph $G$ with $\delta(G) \ge 3$ contains a simple cycle of length $2^k$ ($k \ge 2$).

This file summarizes our verified unconditional results (proved in full in `paper/erdos_gyarfas_master_paper.pdf`), the exact mathematical problem that remains open, and every approach we have tested and falsified.

---

## 1. Unconditionally Proved Results in the Master Paper

1. **Theorem 1 (High-girth $r$-regular graphs, $r \ge 3$):** For $n \ge n_0$ ($n_0 > 2^{10^{17}}$), every $r$-regular graph with $\operatorname{girth}(G) > C_0(\log_2\log_2 n)^3$ (or $C_0(\log_2\log_2 n)(\log_2\log_2\log_2 n)^3$ if bipartite) contains $\Omega(\operatorname{girth}(G))$ power-of-$2$ cycles.
2. **Proposition 1 ($C_3, C_5, C_6, C_7$ three-escape theorem):** For every $3$-connected $3$-regular graph $G$, every cycle $C$ of length $g_0 \in \{3, 5, 6, 7\}$, and every $Y \subseteq V(G) \setminus V(C)$ with $|Y| \ge 3$, there exist three vertex-disjoint escapes from $C$ to $Y$ whose start set contains a pair of step $1$ ($C_3, C_5, C_7$) or step $2$ ($C_6$).
3. **Proposition 2 (Zero-constant Hashimoto--Ihara power-of-$2$ cycle theorem):** For every finite simple $r$-regular graph ($r \ge 3$) on $n$ vertices with $\operatorname{girth}(G) > 2^{k-1}$ ($k \ge 3$) and $n \le \frac{1}{2}(r - 1)^{2^{k-1}} + 1$ (or $n \le (r - 1)^{2^{k-1}} + 2$ if bipartite), $\operatorname{tr}(B^{2^k}) = 2^{k+1}\#\{C_{2^k} \subseteq G\} > 0$, forcing $C_{2^k} \subseteq G$ with zero asymptotic constants (for $r = 3$: $g \ge 9, n \le 128 \implies C_{16}$; $g \ge 17, n \le 32{,}768 \implies C_{32}$; $g \ge 33, n \le 2^{31} \implies C_{64}$).
4. **Theorem 2 (Small-cut, parity, peripheral, and treewidth-$3$ exclusions):**
   - $2$-edge-cut certificates ($2^{r_i} \in A_i$, $r_1 \ne r_2$, $2^k + 1 \in L_1^{(1)} + L_2^{(1)}$, $2^m + 2 \in L_1^{(2)} + L_2^{(2)}$; solid intervals with $b_i \ge 2a_i$ impossible; copy-substitution ratio bounds).
   - No bipartite $2$-attachment cubic gadget has both terminals in the same color class; Erdos #64 implies $\max S_K \ge 2\min S_K + 1$ for power-free $2$-attachment pieces.
   - Odd-left-endpoint parity exclusion (rules out all $C_3$, $H_{15}$, and mixed vertex-expansions).
   - Peripheral neighbor-cycle forbidden-distance lemma ($a + d_{i,j} + 2 \notin \{2^k\}$).
   - Treewidth-$3$ leaf-triangle theorem ($\operatorname{tw}(G) \ge 4$ for every $3$-connected cubic graph of girth $\ge 5$) and $n \ge 2a + 2$ for $C_4$-free $2$-attachment cubic graphs.
5. **Theorem 3, Corollaries 1--2, and Proposition 3 (Mixed-degree eliminations):**
   - $L_3 = \emptyset$, hub-neighbor suppression, even-hub matching, tree-component bound $\le |H| - 2$, improved $|L| \ge 2|H| + 4$, $G[L] \ne \bigsqcup C_3$.
   - **Hub-Overload Theorem & No Double-$K_2$ Overload:** Every component $C$ of $G[L]$ has an overloaded hub $h \in H$ with $|N_G(h) \cap V(C)| \ge d_G(h) - 2 \ge 2$ ($c(G[L]) \le 2|H_4| + |H_{\ge 5}| \le 2|H|$); no $h \in H_4$ overloads two $K_2$ components ($t_2 \le |H_4|$; $t_2 = 0 \implies |L| \ge \frac{12}{17}n$).
   - **Proposition 3 (Small-Component Elimination, $K_2$-Triangle Contraction, and Partition-1 Zero-Shift Certificates):** No component of $G[L]$ is $C_3, K_{1,3},$ or a paw graph (only $K_2, P_3, P_4$ survive on $\le 4$ vertices; every non-tree component has $\ge 5$ vertices); the $K_2$-triangle quotient graph $D$ is simple, power-of-$2$-cycle-free, and $2$-degenerate ($|E(D)| \le 2 t_2 - 5$ for $t_2 \ge 6$); and Partition-1 replacements give zero-shift certificates on 5/6 ($K_2$), 8/10 ($P_3$), and 11/15 (middle-hub $P_4$) port pairs.
   - **Small-component bound & Double-triangle hub exclusion:** Every component with $|V(C)| \le 4$ (or $C \cong C_5$) has every overloaded hub of degree $4$; a double-triangle hub $h \in H_4$ forbids disjoint path pairs of total length $2^k - 2$ in $G - h$.
   - **$C_5$-Skeleton & Acyclic Type-2 Theorem:** For $G[L] = \bigsqcup C_5$ ($L_0 = L_2 = \emptyset$), the Type-$2$ subgraph $S[C]$ is a forest of paths ($|H^{(2)}| \le c - 1$), and $S$ is simple with $\delta(S) \ge 3$ obeying exact lifting bounds.
   - Dual-parity non-bipartiteness of $G$, every cut-vertex lobe, and every $2$-edge-cut side.
6. **Proposition 4 (Even-order cubic Cayley graphs and all-hexagonal toroidal cubic graphs, complementing Burkhart `arXiv:2611.05060`):**
   - **All Abelian-by-$C_2$ cubic Cayley graphs (both Type I and Type II, all 6 subcases):** Every finite cubic Cayley graph on any group $\Gamma$ having an abelian subgroup $A$ of index $2$ contains $C_4$, $C_8$, or $C_{16}$ (zero girth condition; honeycomb proof kernel-verified in Lean 4).
   - **All-hexagonal toroidal cubic graphs:** Every $3$-regular graph embedded on the torus with all faces of length $\ge 6$ is a honeycomb quotient $\mathbb{Z}^2 / \Lambda$ (by Euler's formula) and contains $C_4$, $C_8$, or $C_{16}$.
   - **All Type II metabelian cubic Cayley graphs (zero girth condition):** Every finite (or infinite) metabelian $\operatorname{Cay}(\Gamma, \{a, b, c\})$ ($a^2 = b^2 = c^2 = 1$) contains $C_4$, $C_8$, or $C_{16}$ via $W_{16} = [a(cb)^2a, bc] = \texttt{acbcbabcabcbcacb}$ (all 64 length-$\{3, 5, 6, 7\}$ cyclic subwords kernel-verified in Lean 4).
   - **Metabelian Type I cubic Cayley graphs:** If $a \in [\Gamma, \Gamma]$, then $G$ contains $C_4$ or $C_8$ (zero girth condition); if $\operatorname{girth}(G) \ge 17$, then $W_{32} = [abab^{-1}, b^5(abab^{-1})b^{-5}]$ gives a simple $C_{32}$ (no upper bound on $|\Gamma|$).
   - **Relativization Barrier (Remark 1(vi)):** Every doubling-closed reduction holds verbatim for $P_{\ge 8} = \{8, 16, 32, \dots\}$ (avoided by $K_{3, m}$ for all $m \ge 3$ and $K_4, K_{3,3}$) and $P_{\ge 16}$ (avoided by Petersen and Heawood), proving $C_4$- and $C_8$-freeness are essential.
7. **Proposition 5 (All $2$-connected cubic graphs of treewidth $\le 3$):** Every finite simple $2$-connected $3$-regular graph $G$ with $\operatorname{tw}(G) \le 3$ (arbitrary genus, arbitrary $2$-edge-cuts, zero girth assumption) contains $C_4, C_8, C_{16},$ or $C_{32}$ (Lean 4 Theorems 20--23).
8. **Proposition 6 (Normal-Sylow-$2$ Cubic Cayley Graphs):** Every connected cubic Cayley graph $\operatorname{Cay}(\Gamma, S)$ on any finite group $\Gamma$ with $P_2 \trianglelefteq \Gamma$ (all finite nilpotent groups, $2$-groups, $P_2 \rtimes O$) contains a simple $C_{2^k}$ ($k \ge 2$, Lean 4 Theorem 26).
9. **Proposition 7 (Bipartite $4$-Attachment Type-2 Forcing & Bottleneck Bounds):** If $G = F + h$ is a minimal counterexample with $d(h) = 4$ and $F$ bipartite, $N_G(h)$ splits $2 + 2$ across $(X, Y)$ (Lean 4 Theorem 25) and $F + \{u_1 u_2, u_3 u_4\}$ forces a Type-2 bowtie ($|P_1| + |P_2| = 2^k - 2$); in every $\{C_4, C_8\}$-free bipartite cubic graph, $|N_3(x)| \ge 8$ and $|B_3(x)| \ge 18$, and girth $\ge 10$ forces $\operatorname{diam}(B) \le \frac{9}{46} n + 9 < n/4 + 9$ (Lean 4 Theorem 27).
10. **Proposition 8 (Generalized Dihedral & Regular Hexagonal Toroidal Cubic Graphs):** Every connected cubic Cayley graph on $\operatorname{Dih}(A) = A \rtimes \mathbb{Z}_2$ ($A$ finite abelian) contains $C_4, C_8,$ or $C_{16}$ via universal word $W_{16}$ and its 10 collision witnesses (Lean 4 Theorem 29).
11. **Proposition 9 (Type-II Frobenius Cubic Cayley $O \rtimes P_2$ & Pocket-Quotient Doubling):** Every Type-II cubic Cayley graph on a Frobenius group $O \rtimes P_2$ contains $C_4$ ($b \in O$, Lean 4 Theorem 30) or $C_{\operatorname{ord}(b)}$ ($b \notin O$); every pocket-contracted quotient cycle with $\sum (b_i - 2 a_i) \ge s$ lifts to a $C_{2^k}$ (Lean 4 Theorem 28).
12. **Proposition 10 ($3$-Connected $K_5$-Minor-Free Cubic, $\{C_4, C_8\}$-Free Bipartite Bottleneck, & Rung-Generated $4$-Rail Prisms):**
    - Every finite simple $3$-connected $K_5$-minor-free $3$-regular graph contains $C_{2^m}$ ($2 \le m \le 7$) via Wagner's Theorem and Heckman-Krakovski (2013).
    - No $5$ consecutive BFS layers in any $\{C_4, C_8\}$-free bipartite $3$-regular graph (allowing arbitrary $C_6$'s, with no periodicity assumption) can all have size $4$ (`24,133` DFS nodes in `scripts/bottlenecks_and_reconfig/prove_c4c8_bottleneck_cpp.cpp`).
    - Every $3$-regular graph formed by gluing two rung-generated $4$-attachment cubic gadgets across all $4$ ports contains $C_4, C_8, C_{16},$ or $C_{32}$ (`7` canonical states, `0 / 672` survivors in `scripts/treewidth/test_tw4_series_closure.py`).
13. **Proposition 11 (Metabelian Cyclic-Sylow-2 Cubic Cayley Graphs, `lean/CyclicSylow2.lean`):** Every connected cubic Cayley graph on any finite group $\Gamma = O \rtimes C_{2^m}$ ($O$ finite abelian of odd order, $m \ge 1$) contains $C_4, C_8, C_{16}, C_{2^m},$ or $C_{2^{m+1}}$ (zero girth assumption): Type II is impossible for $m \ge 2$; $m = 2$ uses $W_{16} = (ab)^4(ab^{-1})^4$; $m \ge 3$ uses $W_{2^{m+1}} = (ab)^q (a b^{h-1}) (a b^{-1})^{q-1} (a b^{-q})^2$ with our elementary cyclotomic-GCD lemma (`odd_order_cyclotomic_kill`). Non-abelian odd-order $O$ remains open.
14. **Lean 4 Theorem 31 (IC3 Shift-Closure Impossibility):** `shift_closed_cannot_imply_mersenne` in `lean/ErdosGyarfasReductions.lean` proves that no nonempty spectral predicate closed under arbitrary $+0/+1$ shifts can imply a Mersenne hit.
15. **Theorem 4 (Master Reduction) & Lean 4 Verification (`lean/ErdosGyarfasReductions.lean`, `lean/BacktrackBridge.lean`, `lean/CyclicSylow2.lean`):** Reduces the full conjecture to three non-bipartite regimes ($\operatorname{tw} \ge 4$ for cubic), with all three Lean 4 files kernel-verified on Lean `4.37.0-rc2` (`0` warnings, `0` errors, `0` `sorry`).

---

## 2. The Exact Problem Left Open

Any minimal counterexample $G$ ($n \ge 41$, non-bipartite, $2$-edge-connected, $3 \le d(G) < 4$) lies in one of three open regimes:
1. **Regime 1 (Mixed-degree, $H \ne \emptyset$):** General components of $G[L]$ with overloaded hubs ($c(G[L]) \le 2|H_4| + |H_{\ge 5}|$).
2. **Regime 2 ($2$-edge-cut cubic, $\lambda(G) = 2$, $n \ge 49$):** Non-bipartite $2$-attachment cubic sides $H_1, H_2$ of order $\ge 20$ ($\ge 22$ for girth $\ge 5$; $\ge 26$ LRAT-verified and $\ge 28$ by exhaustive `geng_c8` enumeration for $\{C_4, C_8, C_{16}\}$-free sides, `0 / 9,769` survivors at $n = 26$) with sparse gapped spectra.
3. **Regime 3 ($3$-connected cubic, $\kappa(G) = 3$, $n \ge 49$):** Non-bipartite $3$-connected cubic graphs with either $49 \le n < n_0$ or ($n \ge n_0$ and $\operatorname{girth}(G) \le C_0(\log_2\log_2 n)^3$).

**Core mathematical bottleneck:** We have no non-asymptotic mechanism that forces an exact multiplicative length $2^k$ at $\delta = 3$ without $+1 / +2$ shift loss, high girth, or large average degree. Stripped to its smallest atomic form, the central open lemma is:

> **Atomic Core Lemma (Open):** Let $H$ be a finite simple $2$-connected, power-of-$2$-free, $2$-attachment cubic graph with terminals $u, v$ ($uv \notin E(H)$). Then $S_H(u, v)$ contains a solid integer sub-interval $[c, d]$ with $d \ge 2c - 1$.

Our hostile checks proved that **full power-of-$2$-freeness beyond $C_4$ is mandatory** (the statement fails for $C_4$-free graphs at $n = 10$ on `Petersen - e` and on `2 / 171` girth-$\ge 5$ gadgets at $n = 18$), and that any proof must control both chords and single-vertex/multi-vertex bridges of a longest path $P^*$.

---

## 3. Complete Record of Everything Tried and Why Each Stopped

| Approach | Scripts / Tools Used | Exact Outcome & Why It Stopped |
| :--- | :--- | :--- |
| **High-girth expander adjusters** | Note 6 / Theorem 1 | Proved unconditionally for $\operatorname{girth} > C_0(\log_2\log_2 n)^3$ and $n \ge n_0 > 2^{10^{17}}$; cannot reach $49 \le n < n_0$. |
| **Short-cycle $\alpha$-expander upgrade** | Proposition 1 + Lemma 6 | Radius-vs-size / shell-trapping wall: in constant-girth cubic expanders, $F_2$ traps $F_1$ before $\operatorname{rad}(F_1) \le \frac{\alpha}{4}|V(F_2)|$. |
| **Sublinear $2$-connected / Block-Cut-Torso extraction** | `test_exp1_exp2_final.py` | Blocked by large pockets; `54/153` (`35.3%`) of virtual-edge paths intersect inside deleted region $A$ with unbounded lengths. |
| **Direct mixed-degree reduction to cubic (Path 1B)** | Theorem 3(1), Corollary 1(2) | Edge deletion drops $L$-vertices to degree $2$; suppression and $(G-h)+M$ shift $C_{2^k} \to C_{2^k+1}$; vertex splitting shifts cycle lengths. |
| **Abstract necklace resonance & copy-substitution (Path 2B)** | `test_path2b_copysub.py` (Z3) | `SAT` for $t \in \{3, 4\}$ (equal and asymmetric) via sparse gapped spectra even with dual-parity, Garcia, and copy-substitution. |
| **Local cubic bridges (Bridges 1--5, Tracks A & B)** | SAT, `nauty-geng`, v4 lifts | All explicitly falsified (BFS 2-edge killed on $n = 330$; $3$-edge-coloring killed on $n \le 28$; DFS $1/2$-back-edges killed by CaDiCaL at $n = 10..36$; hexagonal wall killed by $w_e = 3$). |
| **BG near-Mersenne window & edge-incidence (Approach 2)** | `test_approach2_pigeonhole.py` | `99.81%` on girth-$\ge 5$ ($n = 18$), yet fails `1/1` on triangle-rich $n = 14$, window $\{2^r-2, 2^r-1, 2^r\}$ jumps over $2^r$, and `has_1use` is circular with $C_{2^r}$ existence. |
| **Adjacent-edge spectrum shifts (Approach 3)** | `test_approach2_3.py` | Exact identity $S_i = (T_{i,j}+1) \cup (T_{i,k}+1)$ forces $\ge 2$ of $T_{i,j}$ to hit $2^r - 1$, yet odd ($2^r-1$) and even ($2^r-2$) avoid each other arithmetically. |
| **$C_{2^r+1}$ edge-cover pairwise/triple unions + `(DD4)`** | `test_odd_cycle_cover_union.py`, `test_triple_union_dd4.py` | Pairwise-union-P2-free covers exist on `78%` (`32/41`) of 3-conn $C_4$-free cubic graphs at $n = 16$ (`58%..89%` already `DD4(j=1)`-free); triple-union `UNSAT` at $n \le 20$ is a small-$n$ edge-density artifact ($3 \times 9 \ge m$). |
| **2-Factors & Hamiltonian chord-depth ($k \le 3$)** | `test_posa_chords.py`, `test_ham_3chords.py` | Quotient graph $Q$ is empty on Hamiltonian graphs; CaDiCaL SAT gives explicit Hamiltonian cubic graphs at $n = 20, 24$ avoiding all $1, 2, 3$-chord $C_{2^r}$. |
| **Algebraic / $\mathbb{F}_2$ / Ihara zeta / 2-lifts** | Exact algebraic proofs | $\mathbb{R}$-traces mix simple cycles with figure-eights; $\mathbb{F}_2$ traces and Bass-Ihara determinants cancel all cycles identically; $\mathbb{F}_2$ cycle space allows disconnected unions; $2$-lifts project to non-simple walks. |
| **Fan (2002) / Bondy-Vince / Ear-decomposition / Forbidden-gap** | `discover_nonasymp_mechanism.py`, `test_nonham_solidity.cpp`, `inspect_coxeter_pstar.py` | Single-vertex bridges $B = \{w\}$ are girth-$\infty$ and cap Fan's bridge bound at $k = 2$; linear $|S_H| = \Omega(n)$ fails under shortness exponent $< 1$; $C_4$-free forbidden-gap fails at $n = 10$ and $n = 18$. |
| **GPU Voltage-Lift Disproof Search (RTX 3060)** | `gpu_voltage_daemon.py` (v4), `v5`, `v6`, `v7_psl2`, `mine_c32_mechanisms.py` | `4.55B` $\mathbb{Z}_k/D_k$ lifts (`0` hits); `590M+` v4--v6 Frobenius lifts (`707,649` $\{C_4,C_8,C_{16}\}$-free); `130M` v7 non-solvable $\mathrm{PSL}(2,p)$ lifts ($n \le 39{,}168$, `5,641,182` $\{C_4,C_8,C_{16}\}$-free); **`0` $C_{32}$-free hits**; mining proved $C_{32}$ is driven by birthday-paradox length-16 path collisions (`40%--100%` induced $C_{32}$'s, zero common local theta $F$). |
