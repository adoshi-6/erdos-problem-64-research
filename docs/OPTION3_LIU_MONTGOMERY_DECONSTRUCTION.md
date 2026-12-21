# Option 3: Deconstructing Liu-Montgomery (2023) at Minimum Degree 3

This document maps out the exact mechanics of the Liu-Montgomery (2023) sublinear-expander and adjuster-absorption proof (`arXiv:2010.15802`) when pushed down from large average degree $d(G) \ge d_0$ to $3$-regular graphs ($d(G) = 3$), building directly on our Note 6 and Master Paper Theorem 1.

---

## 1. What Already Works at Degree 3 With Zero Girth Hypothesis

In `paper/erdos_gyarfas_master_paper.tex` (Section 2, Lemmas 1 to 3), we already proved that three of the four pillars of Liu-Montgomery work verbatim at $d(G) = 3$ with explicit constants ($\delta = 0.01$, $c_1 = 0.020149$, $\varepsilon = 0.001980$, $k = 41{,}018$):

1. **Sublinear Expander Extraction (Lemma 1):** Maximizing $\Phi(H) = e(H) / (n_H h(n_H))$ over $n_H \ge k/2$ extracts an $(\varepsilon, k)$-expander $H \subseteq G$ with $d(H) \ge 2.97$, $\delta(H) \ge 2$, $\Delta(H) \le 3$, and $|V_2(H)| \le 0.03 n_H$. (Girth was used only to force $n_H > k$ via Alon-Hoory-Linial.)
2. **Macro-Scale Engine (Lemma 2):** Zero girth and zero $d_0$ hypothesis. Gives:
   - Short connections of length $\le m/8$ between any two sets $X, Y$ of size $\ge D_c \ge k/2$ avoiding $|W| \le \frac{1}{2} D_c \rho(D_c)$;
   - Linear-size balls $B$ of size $\ge n_H / 25$ and diameter $\le m/8$ avoiding $|W| \le \frac{1}{100} n_H \rho(n_H)$;
   - Enlarging two disjoint $(D, m)$-expansions to $(\lfloor n_H / m^2 \rfloor, 3m)$-expansions;
   - Approximate-length paths in $[\ell, \ell + 15m]$ for all $0 \le \ell \le \frac{1}{10} D' \rho(D')$.
3. **Scale-Dependent Pigeonhole Expansion (Lemma 3):** Zero girth and zero $d_0$ hypothesis. Upgrades $r_p = \lceil \frac{16}{\alpha_{\text{loc}}} D \rceil + 1$ pairwise-disjoint packed adjusters into a robust $(D, m/2, L)$-adjuster.

---

## 2. The Exact Single Bottleneck Where Girth (or $d_0$) Enters

The **only** place in Theorem 1 that uses $\operatorname{girth}(G) > C_0(\log_2\log_2 n)^3$ (or large $d_0$ in Liu-Montgomery) is the **Adjuster-Packing Step**:

> **Target:** Produce $2M$ pairwise-distant simple $(s_0, r_{\text{pack}}, L)$-adjusters inside $H$, where each adjuster is a short cycle $C$ ($|C| \le L = O(\log n_H)$) with two vertices $v_1, v_2 \in V(C)$ attached to vertex-disjoint connected sets $F_1, F_2 \subseteq H - V(C)$ of size $|F_i| \ge s_0 \ge k/2$ and radius $\operatorname{rad}(F_i) \le r_{\text{pack}} \ll \alpha_{\text{loc}} |F_i|$, such that the two arc lengths of $C$ between $v_1$ and $v_2$ differ by $s \in \{1, 2\}$ (or, by Frobenius's coin theorem, two families with steps $\Delta_1, \Delta_2 \le m$ satisfying $\gcd(\Delta_1, \Delta_2) \in \{1, 2\}$).

Why Theorem 1 needed high girth here:
- We grew $T_v(r)$ and $T_w(r)$ **outward** from a cycle $C$, relying on $\operatorname{girth}(H) > 4 r(S) + 6$ so that $T_v$ and $T_w$ stay disjoint trees until reaching size $k/2$ (after which $(\varepsilon, k)$-expansion takes over).
- At short girth ($g = 5, 6, 7$), balls grown outward from $C$ can collide with each other or with $V(C)$ in $O(1)$ steps, and Menger's Theorem (Proposition 1) yields bare paths (radius $= |Q_i|$) rather than fat trees (radius $\ll \alpha_{\text{loc}} |F_i|$).

---

## 3. Flipping the Construction: Zero-Girth Fat-End Adjusters

To bypass high girth, invert the order of construction: build the fat ends $F_1, F_2$ **first** using Lemma 2(2), then build the cycle $C$ **between** them using Lemma 2(1).

1. **Fat ends first (zero girth):** By Lemma 2(2), extract two vertex-disjoint trees $F_1, F_2 \subseteq H - W$ of size $D_0 := m D$ and diameter $\le m/8$.
2. **Two short bridges (zero girth):** By Lemma 2(1) applied twice, find two vertex-disjoint paths $P_1$ ($a_1 \leadsto b_1$) and $P_2$ ($a_2 \leadsto b_2$) between $F_1$ and $F_2$, each of length $\le m/8$.
3. **Tree-splitting into a cycle with fat ends:** Let $Q_1 \subseteq F_1$ be the unique $a_1$--$a_2$ path ($|Q_1| \le m/8$) and $Q_2 \subseteq F_2$ be the unique $b_1$--$b_2$ path ($|Q_2| \le m/8$). Deleting $Q_1$ from $F_1$ splits $F_1$ into at most $|Q_1|$ subtrees; by averaging, some vertex $q \in Q_1$ carries a subtree $T_q \subseteq F_1$ of size $\ge D_0 / |Q_1| \ge 8 D$ and radius $\le m/8$. Similarly, some $q' \in Q_2$ carries $T_{q'} \subseteq F_2$ of size $\ge 8 D$ and radius $\le m/8$.
4. **Resulting fat-end adjuster:** The cycle $C := Q_1 \cup P_1 \cup Q_2 \cup P_2$ has length $\le m/2$, with vertex-disjoint $(8D, m/8)$-expansions $T_q$ and $T_{q'}$ attached at $q$ and $q'$, and adjuster step:
   $$\Delta := \bigl|\bigl(d_{Q_1}(q, a_2) + |P_2| + d_{Q_2}(b_2, q')\bigr) - \bigl(d_{Q_1}(q, a_1) + |P_1| + d_{Q_2}(b_1, q')\bigr)\bigr|.$$

---

## 4. The Exact Atomic Obstruction (And Hostile Counterexample)

The flipped construction produces fat-end adjusters $(C, q, T_q, q', T_{q'})$ with **zero girth hypothesis**, leaving **one exact remaining requirement**:

> **Atomic Open Lemma (Coprime Fat-End Steps):** In every sufficiently large $3$-connected $3$-regular $(\varepsilon, k)$-expander $G$ (or linear $\alpha$-expander), the flipped construction (over choices of $F_1, F_2, P_1, P_2$) produces adjusters whose steps $\Delta_1, \Delta_2 \le m$ satisfy $\Delta_i \ne 0$ and $\gcd(\Delta_1, \Delta_2) \in \{1, 2\}$.

**Mandatory Hostile Check (Note 4 Proposition 1):**
- If $2$-connectivity is dropped (allowing bridges), the pendant $k$-subdivision construction of Note 4 Proposition 1 produces a $C_4$-free $3$-regular $\Theta(\alpha_0/k)$-expander whose giant $2$-connected block has **all** cycle lengths divisible by $k + 1$ (e.g., all $\Delta \equiv 0 \pmod 3$).
- Therefore, **any proof of the Atomic Open Lemma must use $2$-connectivity or $3$-connectivity essentially** to rule out a common odd divisor $p \ge 3$ across all short cycles linking $F_1$ and $F_2$.

**Immediate Payoff if Proved:**
- **For linear cubic expanders ($\alpha > 0$):** Closes Note 4's open bottleneck and proves Erdos-Gyarfas for all sufficiently large $3$-connected cubic $\alpha$-expanders of **arbitrary girth** ($\ge 3$).
- **For general $3$-connected cubic graphs:** Requires additionally showing that the extracted sublinear expander $H \subseteq G$ inherits a $2$-connected core of average degree $> 2$ (avoiding the bridge-pendant obstruction).
