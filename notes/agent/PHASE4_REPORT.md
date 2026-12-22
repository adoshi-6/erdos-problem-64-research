# Phase 4 Report: Certification of $\Gamma_p = \operatorname{Heis}(\mathbb{Z}_p) \rtimes_\tau C_2$

## Precise Statement of What Is Established

For every odd integer $p \ge 3$, let $\operatorname{Heis}(\mathbb{Z}_p)$ be the Heisenberg group of order $p^3$ over $\mathbb{Z}/p\mathbb{Z}$ with multiplication $(a_1, b_1, c_1)(a_2, b_2, c_2) = (a_1 + a_2, b_1 + b_2, c_1 + c_2 + a_1 b_2) \pmod p$. Up to conjugacy in $\operatorname{Aut}(\operatorname{Heis}(\mathbb{Z}_p))$ (for odd prime $p \ge 3$), there are exactly two involutive automorphisms: $\tau_1(a, b, c) = (-a, -b, c)$ (fixing the centre) and $\tau_2(a, b, c) = (-a, b, -c)$ (negating the centre), plus the trivial action $\mathrm{id}$ (whose direct product $\operatorname{Heis}(\mathbb{Z}_p) \times C_2$ has a unique central involution and therefore zero connected cubic Cayley graphs). For the canonical Type-II cubic Cayley graph $\operatorname{Cay}(\operatorname{Heis}(\mathbb{Z}_p) \rtimes_{\tau_1} C_2, \{g_0, g_1, g_2\})$, we have **Lean 4 kernel-verified** (`lean/agent/HeisenbergNonMetabelian.lean` and `lean/agent/HeisenbergFidelityAudit.lean`, Lean `4.37.0-rc2`, `0` errors, `0` warnings, `0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`) for **all integers $p \ge 3$** that: $\tau_1$ is an involutive automorphism, the multiplication satisfies all group laws, $g_0, g_1, g_2$ are involutions, the graph is $3$-regular, and the explicit length-16 word $W_{16}^{\tau_1} = [0,1,2,1,2,0,1,2,0,2,1,2,1,0,2,1]$ forms a simple $16$-cycle (`Walk.IsCycle`, `length = 16`). **Computer-checked only (not yet formalized in Lean):** (i) for $\tau_1$, Type-I generation is impossible (`0` generating sets for $p \in \{3, 5, 7\}$, max subgroup order $2p^2$), and all connected Type-II cubic Cayley graphs are isomorphic to the canonical graph via an explicit automorphism $\Phi$ for all odd $p \in \{3, 5, 7, 9\}$ exhaustively (`72/72`, `2,000/2,000`, `16,464/16,464`, `52,488/52,488`) and `9,139/9,139` sampled at $p = 15$, with $W_{16}^{\tau_1}$ valid on all `6` orderings; (ii) for $\tau_2$, Type-II generation is impossible (all $p^2$ involutions have $b = 0$), and all connected Type-I cubic Cayley graphs for $p \in \{3, 5, 7\}$ (`12`, `80`, `252` for fixed $a_0$) contain a simple $16$-cycle via two explicit universal words $W_{16}^{\tau_2,1} = [0,1,0,1,0,1,0,2,0,2,0,1,0,2,0,2]$ (`t(b) = 0`) and $W_{16}^{\tau_2,2} = [0,1,1,1,1,0,2,2,0,2,2,2,2,0,1,1]$ (`t(b) = 1`), verified on `100%` of generating sets for $p \in \{3, 5, 7\}$ and on canonical generators for $p \in \{11, 13\}$.

---

## Literature Check
- **Burkhart (`arXiv:2611.05060`, 2026):** Covers odd-order Cayley graphs and finite nilpotent groups. $\Gamma_p = \operatorname{Heis}(\mathbb{Z}_p) \rtimes_{\tau_i} C_2$ has even order $2 p^3$ and is non-nilpotent (derived length `3`, non-metabelian). No overlap.
- **Ghaffari-Mostaghim (*Aequat. Math.* 92, 2018):** Covers dihedral, generalized quaternion, semidihedral, and order-$p^3$ groups. $\Gamma_p$ has order $2 p^3$ and is not dihedral/quaternion/semidihedral. No overlap.
- **Ghasemi-Varmazyar (*Mat. Vesn.* 73, 2021):** Covers groups of orders $2 p^2$ and $4 p$. $\Gamma_p$ has order $2 p^3$. No overlap.

---

## Mismatches & Verification Gaps (Plain Words)
1. **Lean vs. full-family claim:** `lean/agent/HeisenbergNonMetabelian.lean` proves the simple $16$-cycle for the **single canonical generating triple** $\{g_0, g_1, g_2\}$ for all integers $p \ge 3$. The reduction of all connected Type-II triples to this canonical triple (Task B) and the impossibility of Type-I generation for $\tau_1$ (Task C) are currently computer-checked + hand-sketched (`notes/agent/PHASE4_TASKB_REDUCTION_PROOF.md`), not yet formalized in Lean.
2. **SafeVerify / Comparator:** Not installed in our standalone Lean `4.37.0-rc2` environment (no Mathlib Lake project). Statement validation used direct `lean` compilation (`exit code 0`, `0` warnings) and `#print axioms` (`[propext, Classical.choice, Quot.sound]` only, zero `sorryAx`, zero `Lean.ofReduceBool`).
3. **Task D ($\tau_2$) in Lean:** The two universal Type-I length-16 words for $\operatorname{Heis}(\mathbb{Z}_p) \rtimes_{\tau_2} C_2$ are verified in Python for $p \in \{3, 5, 7, 11, 13\}$, not yet formalized in Lean.

---

## Raw Outputs

### Task A.1 - A.3 (Independent Python Audit: `scripts/agent/phase4_taskA_audit.py`)
```text
=== TASK A.1: GROUP AXIOMS FOR p = 3, 5, 7 ===
  p=3 (|G|= 54): id_ok=True, inv_ok=True, assoc_ok=True [exhaustive (157464 triples)]
  p=5 (|G|=250): id_ok=True, inv_ok=True, assoc_ok=True [random 200000 triples (symbolic all-p proof in Lean)]
  p=7 (|G|=686): id_ok=True, inv_ok=True, assoc_ok=True [random 200000 triples (symbolic all-p proof in Lean)]

=== TASK A.2: AUTOMORPHISM tau_1, INVOLUTIONS, GENERATION, 3-REGULARITY, CONNECTEDNESS (p=3,5,7,11) ===
  p= 3 (|G|=  54): tau1_aut=True [exhaustive (729 pairs)], tau1_invol=True, gens_invol=True, connected=True (54/54), 3-regular=True
  p= 5 (|G|= 250): tau1_aut=True [exhaustive (15625 pairs)], tau1_invol=True, gens_invol=True, connected=True (250/250), 3-regular=True
  p= 7 (|G|= 686): tau1_aut=True [exhaustive (117649 pairs)], tau1_invol=True, gens_invol=True, connected=True (686/686), 3-regular=True
  p=11 (|G|=2662): tau1_aut=True [50000 pairs], tau1_invol=True, gens_invol=True, connected=True (2662/2662), 3-regular=True

=== TASK A.3: EVALUATE W16 FOR p = 3, 5, 7, 11, 13 ===
  p= 3: len=16, product==id=True, 16_prefixes_distinct=True
  p= 5: len=16, product==id=True, 16_prefixes_distinct=True
  p= 7: len=16, product==id=True, 16_prefixes_distinct=True
  p=11: len=16, product==id=True, 16_prefixes_distinct=True
  p=13: len=16, product==id=True, 16_prefixes_distinct=True
```

### Task A.4 (Lean 4 Fidelity Audit: `lean/agent/HeisenbergFidelityAudit.lean`)
Command: `ssh eq-server-ts "wsl -d Debian /root/.elan/bin/lean HeisenbergFidelityAudit.lean"` (`exit code 0`, `0` warnings):
```text
'AgentHeisenbergAudit.tau1_is_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.tau1_invol' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.heisMul_one_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.heisMul_one_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.heisMul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.g0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.g1_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.g2_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.heisCayley_three_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgentHeisenbergAudit.w16_product_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Task B (Type II Reduction & Composite Controls: `scripts/agent/phase4_taskB_type2_reduction.py`)
```text
=== TASK B.1 - B.3: TYPE II GENERATING TRIPLES, ISOMORPHISM CLASSES, W16 ON ALL 6 ORDERINGS ===
  p= 3 (EXHAUSTIVE ): invols=  9, triples=    84, gen=    72, bfs_mismatch=0, iso_to_canon=72/72, W16_all6=72/72 (0.02s)
  p= 5 (EXHAUSTIVE ): invols= 25, triples=  2300, gen=  2000, bfs_mismatch=0, iso_to_canon=2000/2000, W16_all6=2000/2000 (1.00s)
  p= 7 (EXHAUSTIVE ): invols= 49, triples= 18424, gen= 16464, bfs_mismatch=0, iso_to_canon=16464/16464, W16_all6=16464/16464 (1.38s)
  p= 9 (EXHAUSTIVE ): invols= 81, triples= 85320, gen= 52488, bfs_mismatch=0, iso_to_canon=52488/52488, W16_all6=52488/52488 (4.49s)
  p=15 (first 20000): invols=225, triples= 20000, gen=  9139, bfs_mismatch=0, iso_to_canon=9139/9139, W16_all6=9139/9139 (1.27s)
```

### Task C (Type I on $\tau_1$: `scripts/agent/phase4_taskC_type1.py`)
```text
=== TASK C: EXHAUSTIVE TYPE I CHECK ON Gamma_p = Heis(Z_p) x|_{tau1} C_2 (p = 3, 5, 7) ===
  p=3 (|G|= 54): all 9 invols, non_invol_pairs= 22, TypeI_generating=0, max_subgroup_order=18 (theoretical bound 2p^2=18)
  p=5 (|G|=250): canonical invol (transitive on all 25), non_invol_pairs=112, TypeI_generating=0, max_subgroup_order=50 (theoretical bound 2p^2=50)
  p=7 (|G|=686): canonical invol (transitive on all 49), non_invol_pairs=318, TypeI_generating=0, max_subgroup_order=98 (theoretical bound 2p^2=98)
```

### Task D ($\tau_2$: `scripts/agent/phase4_taskD_other_auts.py`)
```text
=== TASK D: Heis(Z_p) x|_{tau2} C_2 (tau_2(a,b,c) = (-a, b, -c)) FOR p = 3, 5, 7 ===
  p=3 (|G|= 54): invols= 9 (all b=0: True), TypeII_gen=0 | TypeI (fixed a0): tot= 12 (C4=0, C8=0, C16=12, NONE=0)
  p=5 (|G|=250): invols=25 (all b=0: True), TypeII_gen=0 | TypeI (fixed a0): tot= 80 (C4=0, C8=0, C16=80, NONE=0)
  p=7 (|G|=686): invols=49 (all b=0: True), TypeII_gen=0 | TypeI (fixed a0): tot=252 (C4=0, C8=0, C16=252, NONE=0)

=== SEARCHING UNIVERSAL TYPE-I LENGTH-16 WORD IN Heis(Z) x|_{tau2} C_2 ===
  Class 1: b=(1,1,0,0) in Heis: universal W16 = [0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2]
    p= 3: closed=True, simple=True
    p= 5: closed=True, simple=True
    p= 7: closed=True, simple=True
    p=11: closed=True, simple=True
    p=13: closed=True, simple=True
  Class 2: b=(1,1,0,1) in coset: universal W16 = [0, 1, 1, 1, 1, 0, 2, 2, 0, 2, 2, 2, 2, 0, 1, 1]
    p= 3: closed=True, simple=True
    p= 5: closed=True, simple=True
    p= 7: closed=True, simple=True
    p=11: closed=True, simple=True
    p=13: closed=True, simple=True
tau_2 p=3: Class1(t=0) W_c1=6/6 | Class2(t=1) W_c2=6/6
tau_2 p=5: Class1(t=0) W_c1=40/40 | Class2(t=1) W_c2=40/40
tau_2 p=7: Class1(t=0) W_c1=126/126 | Class2(t=1) W_c2=126/126
```
