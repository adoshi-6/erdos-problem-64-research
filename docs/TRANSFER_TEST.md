# Transfer Test: Why Our Proved Special-Class Mechanisms Do Not Transfer to General Cubic Graphs

This note executes the 4-question Transfer Test on our three cleanest unconditional mechanisms:
1. **Proposition 11** (Metabelian Cyclic-Sylow-2 Cubic Cayley Graphs, $\Gamma = O \rtimes C_{2^m}$),
2. **Proposition 6** (Normal-Sylow-2 Cubic Cayley Graphs, $P_2 \trianglelefteq \Gamma$), and
3. **Proposition 5** (All $2$-Connected Cubic Graphs of Treewidth $\le 3$).

For each mechanism, we answer four questions:
- **Q1 (Forcing Mechanism):** What exact object forces the power-of-2 cycle?
- **Q2 (Essential Hypothesis):** Does the argument rely on global algebraic/structural rigidity, or only local counting?
- **Q3 (Asymmetric Analogue):** What happens when you translate the mechanism to an arbitrary $3$-connected $\{C_4, C_8\}$-free cubic graph?
- **Q4 (Weakened Hypothesis):** Does a bounded-defect, quotient, or local-counting version survive hostile checks?

---

## 1. Transfer Test on Proposition 11 ($\Gamma = O \rtimes C_{2^m}$, $O$ Abelian)

### Q1. What forces the cycle?
A universal non-backtracking word $W$ of power-of-2 length in the generators $\{a, b, b^{-1}\}$:
- For $m = 2$: $W_{16} = (a b)^4 (a b^{-1})^4 = 1$.
- For $m \ge 3$: $W_{2^{m+1}} = (a b)^q (a b^{h-1}) (a b^{-1})^{q-1} (a b^{-q})^2 = 1$ ($h = 2^{m-1}, q = 2^{m-2}$).

Every prefix collision $(i, j)$ in $W$ must first match in the quotient $\Gamma / O \cong C_{2^m}$. That projects the collision down to two algebraic possibilities:
- **Type A:** $(1 + \phi + \dots + \phi^{h-1}) b_+ = 0 \implies b^{2^m} = 1$, giving the simple $2^m$-cycle $(1, b, \dots, b^{2^m - 1})$.
- **Type B:** $(1 + \phi^2 + \dots + \phi^{2k-2}) u = 0$ ($1 \le k \le 2^{m-2}$, $u = a b a b^{-1} \in O_-$), which combined with $\phi^{2^{m-1}} u = -u$ and odd $|O_-|$ forces $u = 0$, i.e., $a b a b^{-1} = 1$, giving a simple $C_4$.

### Q2. Which hypothesis does the argument use?
It uses **global group structure** in three load-bearing places that have no local-counting substitute:
1. **Global $2$-quotient homomorphism** $\pi : \Gamma \to C_{2^m}$ (coming from Burnside's Transfer Theorem) to split the graph into $2^m$ synchronized coset layers where `a` jumps by $+2^{m-1}$ and `b` steps by $+1$.
2. **Global abelian commutator cancellation** inside the kernel $O = O_+ \oplus O_-$ to guarantee that the exact length-$2^{m+1}$ walk $W_{2^{m+1}}$ closes at the starting vertex from *every* starting point.
3. **Global automorphism rigidity** ($\phi^{2^{m-1}} = -1$ on $O_-$ with odd $|O_-|$) so that ANY intermediate prefix collision collapses all the way down to a $C_4$ ($u = 0$) or a $C_{2^m}$ ($b^{2^m} = 1$).

Even relaxing **just** the abelianness of $O$ (keeping $\Gamma = O \rtimes C_{2^m}$ as a Cayley graph, e.g., $O = F(7, 3)$ of order `21`, $\Gamma = F(7, 3) \rtimes C_2$ of order `42`) already destroys the universal word $W$: no single cyclically reduced word of length $\le 16$ closes across non-abelian $O$.

### Q3. What is the asymmetric analogue?
In an arbitrary $3$-connected $\{C_4, C_8\}$-free cubic graph $G$:
- Generators $\{a, b, b^{-1}\}$ correspond to a **$2$-factor $F$** (oriented cycles playing the role of $b$) plus a **complementary perfect matching $M$** (playing the role of $a$).
- A word $W_{2^{m+1}}$ becomes a **closed alternating/mixed walk** of length $2^{m+1}$ using edges of $M$ and $F$.
- **Where it breaks immediately:** In a general cubic graph, nothing forces $W_{2^{m+1}}$ to close! Even if you pick an arbitrary $2$-factor $F$ and complementary matching $M$, there is no global homomorphism $\pi : V(G) \to C_{2^m}$ and no abelian kernel $O$ forcing $(a b)^q (a b^{h-1}) (a b^{-1})^{q-1} (a b^{-q})^2$ to return to its start vertex.
- Worse, in our Track 3 (`2`-factor) and Backdoor 1 ($M_1 \triangle M_2$) tests, `Petersen`, `Blanusa-1`, and `Flower J_5` have $100\%$ power-of-2-free $2$-factors, and `479 / 2,749` cubic graphs at $n = 18$ have perfect matchings $M_1$ whose symmetric difference with *every* other perfect matching $M_2$ avoids all $C_{2^k}$.

### Q4. Can a weaker hypothesis make it hold?
- **Bounded-defect Cayley / Schreier quotients:** A Schreier graph $\operatorname{Sch}(\Gamma / H, S)$ on cosets of a non-normal subgroup $H \le \Gamma$ inherits the closed walk $W_{2^{m+1}} = 1$ (since $H \cdot W = H$), **but** prefix collisions $H g_i = H g_j$ only give $g_i^{-1} g_j \in g_i^{-1} H g_i$, NOT $g_i^{-1} g_j = 1$! So Type-A and Type-B collisions no longer force $b^{2^m} = 1$ or $u = 1$ in $\Gamma / H$ (they can create arbitrary odd cycles $C_5, C_7, C_9, \dots$ instead of $C_4$ or $C_{2^m}$).
- **Verdict for Proposition 11:** **Does NOT transfer** to general asymmetric cubic graphs (nor even to non-normal Schreier graphs or non-abelian $O$). Its value is as a clean algebraic class theorem, not a seed for Gap 3.

---

## 2. Transfer Test on Proposition 6 ($P_2 \trianglelefteq \Gamma$)

### Q1. What forces the cycle?
Because $P_2 \trianglelefteq \Gamma$, the commutator $w = a (b a b^{-1}) = a a'$ lies inside the $2$-group $P_2$, so $\operatorname{ord}(w) = 2^r$ is **automatically a power of $2$**. Then $W = (a, b, a, b^{-1})^{2^r}$ has length $4 \cdot 2^r = 2^{r+2}$ and lives on two disjoint cosets $P_2$ and $P_2 b$, making all $2^{r+2}$ vertices distinct.

### Q2. Which hypothesis does the argument use?
It relies entirely on **Lagrange's Theorem in a finite $2$-group**: every nontrivial element of $P_2$ has order a power of $2$.

### Q3-Q4. Asymmetric analogue and verdict
In a general cubic graph decomposed into a $2$-factor $F$ (`b`) and matching $M$ (`a`), the permutation $w = a b a b^{-1}$ on $V(G)$ is a product of two involutions (`a` and `b a b^{-1}`), so its orbits are cycles of **arbitrary** lengths (not powers of $2$!). On `Petersen` ($n = 10$), for instance, $a b a b^{-1}$ has orbits of length $5$, yielding a $20$-cycle instead of a $C_{2^k}$.
- **Verdict for Proposition 6:** **Does NOT transfer.** The power-of-2 order comes purely from $|P_2| = 2^m$.

---

## 3. Transfer Test on Proposition 5 ($\operatorname{tw}(G) \le 3$)

### Q1. What forces the cycle?
Every $3$-connected cubic graph with $\operatorname{tw}(G) \le 3$ is built by $3$-edge-cut expansions from $\{K_4, K_{3,3}, Q_3\}$ using $\{C_3, K_{2,3}, Q_3 - u\}$. Tracking exact $3$-port path spectra (truncated at length `32`) under $\{C_4, C_8, C_{16}, C_{32}\}$-avoidance closes into a **tiny finite set $\mathcal{F}$ of 5 canonical states**, and every base combination forces $C_4, C_8, C_{16},$ or $C_{32}$.

### Q2. Which hypothesis does the argument use?
It uses **bounded separator width ($\le 3$)**, which restricts the boundary pairing space to just `3` terminal pairs (a `3`-channel state vector), keeping the reachable state space tiny (`5` states).

### Q3-Q4. Weakening to $\operatorname{tw} = 4$ (and general cubic graphs)
At $\operatorname{tw} = 4$, the boundary has `4` ports (`6` single-path channels + `3` disjoint-pair channels = `9` channels).
- **Rung-only $4$-rail prisms (Proposition 10(3)):** Still closes cleanly (`7` canonical states, `0 / 672` survivors).
- **Rung + $2$-port series composition (Track 2, `tw4_dominance_closure.cpp`):** Even under $S_4$-canonical inclusion-dominance pruning, the minimal antichain explodes super-exponentially: `1 -> 3 -> 32 -> 2,313` (`72.28x` at Round 3) and stalls in Round 4.
- **Verdict for Proposition 5:** **Partially transfers to rung-only $4$-rail prisms, fails to scale to general $\operatorname{tw} = 4$ or general cubic graphs** due to state-space blowup in the $9$-channel boundary algebra.

---

## 4. Overall Conclusion of the Transfer Test

None of our three cleanest special-class mechanisms transfers to general $3$-connected short-girth cubic graphs:
1. **Cayley word identities (Propositions 4, 6, 8, 9, 11)** require global group relations (exact closure + $2$-group order or abelian kernel cancellation) that vanish without vertex-transitivity and group structure.
2. **Finite-state bounded-treewidth closure (Proposition 5)** hits a super-exponential antichain wall already at $\operatorname{tw} = 4$ (`72.28x` growth at Round 3 even with dominance pruning).
3. **Asymptotic interval density (Theorem 1)** requires $\operatorname{girth}(G) > C_0(\log_2\log_2 n)^3$ and $n \ge n_0 > 2^{10^{17}}$.

This confirms Claude's diagnosis: solving the general cubic conjecture (Gap 3) requires a **fourth mechanism** that forces an exact power-of-2 length (simultaneous $2^j$-divisibility and size bound $< 2^{j+1}$) without global group symmetry, bounded separator width, high girth, or high average degree.
