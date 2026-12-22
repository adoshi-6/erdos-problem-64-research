# MathOverflow Question Draft (Step 5: Option 3, Liu-Montgomery at Degree 3)

**Title:** Building coprime-step fat-end cycle adjusters in $3$-connected cubic expanders of arbitrary girth

**Tags:** `co.combinatorics`, `graph-theory`, `expanders`

---

### Background and Setup

In *A solution to Erdos and Hajnal's odd cycle problem* (J. Amer. Math. Soc. 36 (2023), 1191-1234, `arXiv:2010.15802`), Liu and Montgomery prove that every graph of sufficiently large average degree $d(G) \ge d_0$ contains a cycle of length $2^k$ ($k \ge 2$). Their proof combines:
1. Komlos-Szemeredi sublinear $(\varepsilon, k)$-expander extraction,
2. A macro-scale routing engine (short connections, linear-size balls, enlarging expansions, approximate-length paths in $[\ell, \ell + 15m]$),
3. Scale-dependent pigeonhole expansion, and
4. Packing and chaining simple cycle adjusters to cover every even length in an interval of width $> 15m$.

When working at **degree $3$** ($3$-regular graphs), the first three ingredients still go through with explicit constants ($\delta = 0.01$, $c_1 \approx 0.02015$, $\varepsilon \approx 0.00198$, $k = 41{,}018$):

- **Lemma 1 (Sublinear expander extraction at $d = 3$):** Maximizing $e(H) / (n_H h(n_H))$ extracts a connected $(\varepsilon, k)$-expander $H \subseteq G$ with $d(H) \ge 2.97$, $\delta(H) \ge 2$, $\Delta(H) \le 3$, and $|V_2(H)| \le 0.03 n_H$.
- **Lemma 2 (Macro-scale engine):** Holds verbatim in any sufficiently large $(\varepsilon, k)$-expander with $d(H) \ge 2.97$, with **no girth hypothesis** and **no large $d_0$**.
- **Lemma 3 (Scale-dependent pigeonhole expansion):** Holds verbatim at $d(H) \ge 2.97$, with **no girth hypothesis**.

Using a high-girth hypothesis $\operatorname{girth}(G) > C_0 (\log_2 \log_2 n)^3$ to grow disjoint trees outward from a cycle $C$ closes Step 4 and yields $\Omega(\operatorname{girth}(G))$ power-of-2 cycles for $n \ge n_0$.

### Earlier Obstructions at Short Girth

At short girth ($g \in \{3, 5, 6, 7\}$), two concrete obstructions block naive adaptations:
1. **Shell-trapping:** Growing two balls outward from a short cycle $C$ in a degree-3 graph can trap one ball inside the other in $O(1)$ steps (e.g., if $C$ lies inside a constant-size $3$-edge-cut pocket). Menger's theorem gives $3$ vertex-disjoint escape paths from $C$, but bare paths have $\operatorname{rad} = |V| - 1$, failing the $\operatorname{rad}(F_1) \le \frac{\alpha}{4}|F_2|$ requirement of pigeonhole expansion.
2. **Bridge / pendant subdivision obstruction:** Without $2$-connectivity, subdividing every edge of a $3$-regular $\alpha_0$-expander $k \ge 2$ times and attaching a pendant $11$-vertex Petersen-minus-edge gadget by a bridge to each subdivision vertex yields a $C_4$-free $3$-regular $\Theta(\alpha_0/k)$-expander whose giant $2$-connected block has **all** cycle lengths divisible by $k + 1$.

### Flipped Construction (Zero Girth)

To bypass shell-trapping without high girth, invert the order of construction:
1. By Lemma 2(2), take two vertex-disjoint trees $F_1, F_2$ of size $D_0 := m D$ and diameter $\le m/8$ first.
2. By Lemma 2(1) applied twice, link $F_1$ and $F_2$ by two vertex-disjoint paths $P_1$ ($a_1 \leadsto b_1$) and $P_2$ ($a_2 \leadsto b_2$), each of length $\le m/8$.
3. Let $Q_1 \subseteq F_1$ be the unique $a_1$--$a_2$ path and $Q_2 \subseteq F_2$ the unique $b_1$--$b_2$ path. By averaging over $|Q_i| \le m/8$, some $q \in Q_1$ carries a subtree $T_q \subseteq F_1 \setminus Q_1$ of size $\ge 8 D$, and some $q' \in Q_2$ carries $T_{q'} \subseteq F_2 \setminus Q_2$ of size $\ge 8 D$.
4. The cycle $C := Q_1 \cup P_1 \cup Q_2 \cup P_2$ has length $\le m/2$, vertex-disjoint $(8D, m/8)$-expansions $T_q, T_{q'}$ attached at $q, q'$, and step:
   $$\Delta := \bigl|\bigl(d_{Q_1}(q, a_2) + |P_2| + d_{Q_2}(b_2, q')\bigr) - \bigl(d_{Q_1}(q, a_1) + |P_1| + d_{Q_2}(b_1, q')\bigr)\bigr|.$$

By Frobenius's coin theorem, chaining adjusters whose steps satisfy $\gcd(\Delta_1, \Delta_2) \in \{1, 2\}$ suffices to cover a solid even interval of width $> 15m$ (removing the need for step $s \in \{1, 2\}$ in a single adjuster).

### Question

Let $G$ be a sufficiently large **$3$-connected**, $3$-regular $\alpha$-expander ($\alpha > 0$ fixed, arbitrary girth $\ge 3$).

1. Must the flipped construction (over choices of $F_1, F_2, P_1, P_2$ avoiding a small buffer $W$) always produce adjusters whose steps $\Delta_i \le m$ do not all vanish and do not all share an odd prime factor $p \ge 3$?
2. Is there a known obstruction to getting coprime-step fat-end adjusters in $3$-connected cubic $\alpha$-expanders at short girth (analogous to the bridge-pendant construction above, or does $3$-connectivity rule out all such obstructions)?
3. More generally, is the Erdős–Gyárfás conjecture already known (or known to follow from Liu–Montgomery's methods) for sufficiently large $3$-connected $3$-regular $\alpha$-expanders of arbitrary girth?
