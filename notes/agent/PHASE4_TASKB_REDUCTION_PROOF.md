# Phase 4 Task B.4: Hand-Proof Sketch of the Isomorphism Reduction for $\Gamma_p = \operatorname{Heis}(\mathbb{Z}_p) \rtimes_{\tau_1} C_2$

**Claim:** For every odd integer $p \ge 3$ (prime or odd composite), every connected Type-II cubic Cayley graph $\operatorname{Cay}(\Gamma_p, \{s_0, s_1, s_2\})$ on $\Gamma_p = \operatorname{Heis}(\mathbb{Z}_p) \rtimes_{\tau_1} C_2$ is isomorphic to the canonical graph $\operatorname{Cay}(\Gamma_p, \{g_0, g_1, g_2\})$ with $g_0 = (0,0,0,1)$, $g_1 = (1,0,0,1)$, $g_2 = (0,1,0,1)$.

---

### Step 1: Parametrization of Involutions in $\Gamma_p$
- **Statement:** For any odd integer $p \ge 3$, an element $(a, b, c, t) \in \Gamma_p$ has order $2$ iff $t = 1$ and $c \equiv 2^{-1} a b \pmod p$ (where $2^{-1} = (p+1)/2 \bmod p$). Hence $\Gamma_p$ has exactly $p^2$ involutions, parametrized bijectively by $(a, b) \in (\mathbb{Z}/p\mathbb{Z})^2$.
- **Proof:** For $t = 0$, $\operatorname{Heis}(\mathbb{Z}_p)$ has odd order $p^3$, so it contains no involutions. For $t = 1$, $(a, b, c, 1)^2 = (0, 0, 2c - ab \bmod p, 0) = (0,0,0,0)$ iff $2c \equiv ab \pmod p$.
- **Verification status:** Checked by computer exhaustively for $p \in \{3, 5, 7, 9\}$ (`phase4_taskB_type2_reduction.py`); elementary algebra for all odd $p \ge 3$ (not yet formalized in Lean).

### Step 2: Generation Criterion for a Triple of Involutions
- **Statement:** Let $s_i = (a_i, b_i, 2^{-1} a_i b_i, 1)$ ($i = 0, 1, 2$). Then $\langle s_0, s_1, s_2 \rangle = \Gamma_p$ iff the matrix
  $$M = \begin{pmatrix} a_1 - a_0 & a_2 - a_0 \\ b_1 - b_0 & b_2 - b_0 \end{pmatrix} \in M_2(\mathbb{Z}/p\mathbb{Z})$$
  satisfies $\gcd(\det(M), p) = 1$, i.e., $M \in \operatorname{GL}_2(\mathbb{Z}/p\mathbb{Z})$.
- **Proof sketch:** Since $s_0 \notin \operatorname{Heis}(\mathbb{Z}_p)$ has order $2$, $\langle s_0, s_1, s_2 \rangle = \Gamma_p$ iff $x := s_0 s_1$ and $y := s_0 s_2$ generate $\operatorname{Heis}(\mathbb{Z}_p)$. Because $Z(\operatorname{Heis}(\mathbb{Z}_p))$ is the Frattini subgroup (for prime $p$; and for any odd $p$, $[x, y] = (0, 0, \det(M), 0)$ generates $Z$ iff $\gcd(\det(M), p) = 1$), $\langle x, y \rangle = \operatorname{Heis}(\mathbb{Z}_p)$ iff their images $(a_0 - a_1, b_0 - b_1)$ and $(a_0 - a_2, b_0 - b_2)$ generate $(\mathbb{Z}/p\mathbb{Z})^2$, iff $M \in \operatorname{GL}_2(\mathbb{Z}/p\mathbb{Z})$.
- **Verification status:** Checked by computer against full BFS with `0` mismatches for all triples at $p \in \{3, 5\}$ and sampled triples at $p \in \{7, 9, 15\}$ (`phase4_taskB_type2_reduction.py`); unchecked in Lean.

### Step 3: Explicit Group Automorphism $\Phi : \Gamma_p \to \Gamma_p$ Mapping $\{g_0, g_1, g_2\} \to \{s_0, s_1, s_2\}$
- **Statement:** Given $M = \begin{pmatrix} m_{11} & m_{12} \\ m_{21} & m_{22} \end{pmatrix} \in \operatorname{GL}_2(\mathbb{Z}/p\mathbb{Z})$ with $m_{11} = a_1 - a_0, m_{21} = b_1 - b_0, m_{12} = a_2 - a_0, m_{22} = b_2 - b_0$, define
  $$\Phi_M(a, b, c, t) := \bigl(m_{11}a + m_{12}b,\; m_{21}a + m_{22}b,\; \det(M) c + Q(a, b),\; t\bigr)$$
  where $Q(a, b) := 2^{-1} m_{11} m_{21} a^2 + 2^{-1} m_{12} m_{22} b^2 + m_{12} m_{21} a b \pmod p$.
  Then:
  1. $\Phi_M$ is a group automorphism of $\Gamma_p$ (the cocycle identity $a_1' b_2' - \det(M) a_1 b_2 = Q(a_1+a_2, b_1+b_2) - Q(a_1, b_1) - Q(a_2, b_2)$ holds identically over $\mathbb{Z}/p\mathbb{Z}$, and $Q(-a, -b) = Q(a, b)$ so $\Phi_M$ commutes with $\tau_1$).
  2. Conjugating by $h := (2^{-1} a_0, 2^{-1} b_0, 0, 0) \in \operatorname{Heis}(\mathbb{Z}_p)$ gives the group automorphism $\Phi(e) := h \cdot \Phi_M(e) \cdot h^{-1}$ sending $g_0 \mapsto s_0$, $g_1 \mapsto s_1$, $g_2 \mapsto s_2$.
  3. Since $\Phi \in \operatorname{Aut}(\Gamma_p)$ sends $\{g_0, g_1, g_2\}$ bijectively to $\{s_0, s_1, s_2\}$, $\Phi$ induces a graph isomorphism $\operatorname{Cay}(\Gamma_p, \{g_0, g_1, g_2\}) \xrightarrow{\sim} \operatorname{Cay}(\Gamma_p, \{s_0, s_1, s_2\})$.
- **Verification status:** Checked by computer on **100%** of generating triples for $p = 3$ (`72/72`), $p = 5$ (`2,000/2,000`), $p = 7$ (`16,464/16,464`), $p = 9$ (`52,488/52,488`), and first `20,000` triples at $p = 15$ (`9,139/9,139`) (`phase4_taskB_type2_reduction.py`); algebraic proof of $\Phi_M \in \operatorname{Aut}(\Gamma_p)$ unchecked in Lean.

### Where Primality Does (and Does Not) Matter
- Surprisingly, **primality of $p$ is NOT needed** for the single-isomorphism-class reduction: only **oddness of $p$** ($\gcd(2, p) = 1$) is required so that $2^{-1} \in (\mathbb{Z}/p\mathbb{Z})^\times$ exists. For odd composite $p = 9$ and $p = 15$, non-unit determinants simply fail to generate $\Gamma_p$, while every generating triple still has $M \in \operatorname{GL}_2(\mathbb{Z}/p\mathbb{Z})$ and maps to the single canonical graph.
