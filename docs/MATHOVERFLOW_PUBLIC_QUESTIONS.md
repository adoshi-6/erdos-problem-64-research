# Ready-to-Post Public Questions (MathOverflow / Erdos Problems Forum)

---

## Question 1 (Primary — Cleanest Standalone Graph Theory Question)

**Title:** Does every $3$-connected $C_4$-free cubic graph on $n \ge 12$ vertices satisfy $L - 2 \in S_{G - uv}(u, v)$ for every edge $uv$?

**Body:**
Let $G$ be a finite simple $3$-connected $C_4$-free cubic ($3$-regular) graph on $n$ vertices, let $uv \in E(G)$, and let $S_{G - uv}(u, v)$ denote the set of lengths of all simple $u$-$v$ paths in $G - uv$. Let $L = \max S_{G - uv}(u, v)$.

For $n = 10$, the Petersen graph is a counterexample to $L - 2 \in S_{G - uv}(u, v)$: we have $S_{G - uv}(u, v) = \{4, 5, 7, 8\}$, so $L = 8$ and $L - 2 = 6$ is missing.

However, exhaustive computation shows **zero** exceptions for $n \ge 12$ across all tested graphs:
- All $1{,}707$ $3$-connected $C_4$-free cubic graphs on $n \in \{12, 14, 16\}$.
- All $74{,}223$ edges across all $2{,}749$ $3$-connected $C_4$-free cubic graphs on $n = 18$.
- All $1{,}224$ edges across all $38$ $3$-connected bipartite $C_4$-free cubic graphs on $n \in \{20, 22\}$.
- Non-Hamiltonian cages and snarks: Blanusa-1 ($n = 18$), Flower $J_5$ ($n = 20$), McGee ($n = 24$), Coxeter ($n = 28$, $L = 26$), and Flower $J_7$ ($n = 28$, $L = 26$).

**Notes on related statements:**
1. The opposite-parity strengthening $\{L - 2, L - 1, L\} \subseteq S_{G - uv}(u, v)$ for non-bipartite $3$-connected $C_4$-free cubic graphs is **false** for large $n$: take any non-Hamiltonian $3$-connected bipartite cubic graph $B$ (e.g., Georges' $50$-vertex graph), pick a longest $u$-$v$ path $P^*$ of length $L_B$ and a vertex $w \notin V(P^*)$, expand $w$ to a triangle $C_3$, and expand all other vertices to $\mathrm{Heawood} - v_0$. Then $L_G = 13 L_B + 12$ is odd while every even $u$-$v$ path visits $C_3$ and has length $\le L_G - 11$.
2. Even in the Hamiltonian case ($L = n - 1$), SAT checks show that the minimum number of chords required to construct a $u$-$v$ path of length $L - 2$ grows with $n$ ($\ge 4$ at $n = 12$, $\ge 5$ at $n = 14$, $\ge 6$ at $n = 16$), so bounded-depth chord switching cannot prove it.
3. Fan (2002) and Bondy-Vince (1998) guarantee *some* pair of $u$-$v$ paths differing by $1$ or $2$, without anchoring the pair at $L$.

**Question:** Is $L - 2 \in S_{G - uv}(u, v)$ true for every $3$-connected $C_4$-free cubic graph on $n \ge 12$ vertices (or for all sufficiently large $n$), or is there a larger non-Hamiltonian counterexample analogous to the Petersen graph?

---

## Question 2 (Alternating Power-of-2 Cycles / Erdos-Gyarfas Strengthening)

**Title:** Must every $3$-connected cubic graph have two perfect matchings whose symmetric difference contains a cycle of length $2^k$ ($k \ge 2$)?

**Body:**
Let $G$ be a finite simple $3$-connected cubic graph. By Petersen's theorem (and Esperet-Kardos-King-Kral-Norine), $G$ has exponentially many perfect matchings. While individual $2$-factors $G \setminus M$ can avoid all power-of-$2$ cycle lengths completely (for example, `100%` of $2$-factors of the Petersen graph, Blanusa-1, and Flower $J_5$ avoid all $C_{2^k}$), the symmetric difference $M_1 \triangle M_2$ of two perfect matchings is a union of alternating even cycles.

Exhaustive computation shows that **every** $3$-connected $C_4$-free cubic graph on $n \in \{10, 12, 14, 16, 18\}$ (all `2,749` graphs at $n = 18$), as well as McGee ($n = 24$), Coxeter ($n = 28$), and Flower $J_7$ ($n = 28$), admits a pair of perfect matchings $M_1, M_2$ such that $M_1 \triangle M_2$ contains a cycle of length $2^k$ ($k \ge 2$). (The stronger statement "for *every* $M_1$ there exists $M_2$" fails on `479 / 2,749` graphs at $n = 18$, where a single matching $M_1$ can trap all $M_1$-alternating cycles in multiples of $6$.)

**Question:** Is there a known counterexample (a $3$-connected cubic graph in which every cycle of length $2^k$ leaves $G - V(C)$ without a perfect matching), or is this equivalent in difficulty to the cubic Erdos-Gyarfas conjecture?
