import C3Theorem1.Stage1Criticality
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph Finset

namespace C3Theorem1

open scoped Classical

variable {V : Type*} [Fintype V]

/-- The induced subgraph `G[L]` on the set of degree-3 vertices. -/
noncomputable def inducedL (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph {v : V // v ∈ (Lset G : Set V)} :=
  G.induce (Lset G : Set V)

/-- For any `v ∈ L`, its degree in `G[L]` equals `numLNbrs G v`. -/
lemma degree_inducedL_eq_numLNbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : {x : V // x ∈ (Lset G : Set V)}) :
    (inducedL G).degree v = numLNbrs G v.1 := by
  unfold numLNbrs
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : {x : V // x ∈ (Lset G : Set V)}) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    have hwL : w.1 ∈ Lset G := w.2
    exact ⟨hw, (Finset.mem_filter.mp hwL).2⟩
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro u hu
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    have huL : u ∈ (Lset G : Set V) := by
      simp only [Finset.mem_coe, Lset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu.2
    refine ⟨⟨u, huL⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hu.1

/-- For any `v ∈ L`, its degree in `G[L]` is `3 - numHNbrs G v`. -/
lemma degree_inducedL_eq_three_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (v : {x : V // x ∈ (Lset G : Set V)}) :
    (inducedL G).degree v = 3 - numHNbrs G v.1 := by
  rw [degree_inducedL_eq_numLNbrs]
  have hv3 : G.degree v.1 = 3 := (Finset.mem_filter.mp v.2).2
  have hsum := degree_eq_numHNbrs_add_numLNbrs G hG v.1
  omega

/-- Inside a connected component `C` of `G[L]`, every vertex retains its full `G[L]`-degree. -/
lemma degree_comp_eq_degree_inducedL (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (inducedL G).ConnectedComponent) (x : ↥C) :
    C.toSimpleGraph.degree x = (inducedL G).degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : ↥C) _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y1 _ y2 _ h
    exact Subtype.ext h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwC : w ∈ C := by
      exact (SimpleGraph.ConnectedComponent.sound hw.reachable).symm.trans x.2
    refine ⟨⟨w, hwC⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw

/-- Component-local sets `L_i(C)` for `i ∈ {0, 1, 2}`. -/
noncomputable def compLi (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (inducedL G).ConnectedComponent) (i : ℕ) : Finset ↥C :=
  Finset.univ.filter fun x => numHNbrs G x.1.1 = i

/-- Number of `H`-`L` edges incident to component `C`: `e_H(C) = |L_1(C)| + 2|L_2(C)|`. -/
noncomputable def compEH (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (inducedL G).ConnectedComponent) : ℕ :=
  (compLi G C 1).card + 2 * (compLi G C 2).card

/-- Vertex count partition of component `C`: `|L_0(C)| + |L_1(C)| + |L_2(C)| = |V(C)|`. -/
lemma comp_card_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (C : (inducedL G).ConnectedComponent) :
    (compLi G C 0).card + (compLi G C 1).card + (compLi G C 2).card = Fintype.card ↥C := by
  have h01 : Disjoint (compLi G C 0) (compLi G C 1) := by
    rw [Finset.disjoint_left]; intro x h0 h1
    simp only [compLi, Finset.mem_filter] at h0 h1; omega
  have h012 : Disjoint (compLi G C 0 ∪ compLi G C 1) (compLi G C 2) := by
    rw [Finset.disjoint_left]; intro x h01 h2
    simp only [compLi, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
  have hunion : compLi G C 0 ∪ compLi G C 1 ∪ compLi G C 2 = Finset.univ := by
    ext x
    simp only [compLi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hx3 : G.degree x.1.1 = 3 := (Finset.mem_filter.mp x.1.2).2
    have hle2 := numHNbrs_le_two G hG hx3
    omega
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012,
    hunion, Finset.card_univ]

/-- Stage 2 Lemma 2a (Component Handshaking):
`|L_2(C)| + 2|L_1(C)| + 3|L_0(C)| = 2|E(C)|`. -/
lemma comp_handshake (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (C : (inducedL G).ConnectedComponent) :
    (compLi G C 2).card + 2 * (compLi G C 1).card + 3 * (compLi G C 0).card =
      2 * C.toSimpleGraph.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h01 : Disjoint (compLi G C 0) (compLi G C 1) := by
    rw [Finset.disjoint_left]; intro x h0 h1
    simp only [compLi, Finset.mem_filter] at h0 h1; omega
  have h012 : Disjoint (compLi G C 0 ∪ compLi G C 1) (compLi G C 2) := by
    rw [Finset.disjoint_left]; intro x h01 h2
    simp only [compLi, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
  have hunion : compLi G C 0 ∪ compLi G C 1 ∪ compLi G C 2 = Finset.univ := by
    ext x
    simp only [compLi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hx3 : G.degree x.1.1 = 3 := (Finset.mem_filter.mp x.1.2).2
    have hle2 := numHNbrs_le_two G hG hx3
    omega
  have hsum : ∑ x : ↥C, C.toSimpleGraph.degree x =
      (∑ x ∈ compLi G C 0, C.toSimpleGraph.degree x) +
      (∑ x ∈ compLi G C 1, C.toSimpleGraph.degree x) +
      (∑ x ∈ compLi G C 2, C.toSimpleGraph.degree x) := by
    rw [← Finset.sum_union h01, ← Finset.sum_union h012, hunion]
  have s0 : ∑ x ∈ compLi G C 0, C.toSimpleGraph.degree x = 3 * (compLi G C 0).card := by
    calc ∑ x ∈ compLi G C 0, C.toSimpleGraph.degree x
        = ∑ _x ∈ compLi G C 0, 3 := Finset.sum_congr rfl fun x hx => by
            rw [degree_comp_eq_degree_inducedL, degree_inducedL_eq_three_sub G hG]
            have h0 : numHNbrs G x.1.1 = 0 := (Finset.mem_filter.mp hx).2
            omega
      _ = 3 * (compLi G C 0).card := by simp [mul_comm]
  have s1 : ∑ x ∈ compLi G C 1, C.toSimpleGraph.degree x = 2 * (compLi G C 1).card := by
    calc ∑ x ∈ compLi G C 1, C.toSimpleGraph.degree x
        = ∑ _x ∈ compLi G C 1, 2 := Finset.sum_congr rfl fun x hx => by
            rw [degree_comp_eq_degree_inducedL, degree_inducedL_eq_three_sub G hG]
            have h1 : numHNbrs G x.1.1 = 1 := (Finset.mem_filter.mp hx).2
            omega
      _ = 2 * (compLi G C 1).card := by simp [mul_comm]
  have s2 : ∑ x ∈ compLi G C 2, C.toSimpleGraph.degree x = (compLi G C 2).card := by
    calc ∑ x ∈ compLi G C 2, C.toSimpleGraph.degree x
        = ∑ _x ∈ compLi G C 2, 1 := Finset.sum_congr rfl fun x hx => by
            rw [degree_comp_eq_degree_inducedL, degree_inducedL_eq_three_sub G hG]
            have h2 : numHNbrs G x.1.1 = 2 := (Finset.mem_filter.mp hx).2
            omega
      _ = (compLi G C 2).card := by simp
  rw [hsum, s0, s1, s2]
  omega

/-- Stage 2 Lemma 2b (Non-tree component inequality):
If `|V(C)| ≤ |E(C)|`, then `|L_2(C)| ≤ |L_0(C)|`, `|V(C)| ≥ e_H(C)`, and
`(g + 1) * |V(C)| ≥ (g - 1) * e_H(C)` for all `g ≥ 3`. -/
lemma comp_ineq_of_nontree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (C : (inducedL G).ConnectedComponent)
    (hcyc : Fintype.card ↥C ≤ C.toSimpleGraph.edgeFinset.card) (g : ℕ) (hg : 3 ≤ g) :
    (g - 1) * compEH G C ≤ (g + 1) * Fintype.card ↥C := by
  have hpart := comp_card_partition G hG C
  have hhs := comp_handshake G hG C
  have hL2_le_L0 : (compLi G C 2).card ≤ (compLi G C 0).card := by omega
  have hEH_le_V : compEH G C ≤ Fintype.card ↥C := by
    unfold compEH; omega
  have hg1 : g - 1 ≤ g + 1 := by omega
  exact Nat.mul_le_mul hg1 hEH_le_V

/-- Stage 2 Lemma 2c (Tree component identity and inequality):
If `C.toSimpleGraph.IsTree`, then `|L_2(C)| = |L_0(C)| + 2`, and whenever
`g - 3 ≤ 2 * |L_0(C)| + |L_1(C)|`, we have `(g + 1) * |V(C)| ≥ (g - 1) * e_H(C)`. -/
lemma comp_L2_eq_L0_add_two_of_isTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (C : (inducedL G).ConnectedComponent)
    (hT : C.toSimpleGraph.IsTree) :
    (compLi G C 2).card = (compLi G C 0).card + 2 := by
  have hpart := comp_card_partition G hG C
  have hhs := comp_handshake G hG C
  have htree := hT.card_edgeFinset
  omega

lemma comp_ineq_of_isTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (C : (inducedL G).ConnectedComponent)
    (hT : C.toSimpleGraph.IsTree) (g : ℕ) (hg : 3 ≤ g)
    (hs : g - 3 ≤ 2 * (compLi G C 0).card + (compLi G C 1).card) :
    (g - 1) * compEH G C ≤ (g + 1) * Fintype.card ↥C := by
  have hpart := comp_card_partition G hG C
  have hL2 := comp_L2_eq_L0_add_two_of_isTree G hG C hT
  have hV : Fintype.card ↥C = (2 * (compLi G C 0).card + (compLi G C 1).card) + 2 := by omega
  have hEH : compEH G C = (2 * (compLi G C 0).card + (compLi G C 1).card) + 4 := by
    unfold compEH; omega
  rw [hV, hEH]
  have hg1 : 1 ≤ g := by omega
  zify [hg, hg1] at hs ⊢
  nlinarith

end C3Theorem1
