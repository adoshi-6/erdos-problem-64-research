import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic

open SimpleGraph Finset

namespace C3Theorem1

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is 3-core-critical if `V` is nonempty, every vertex has
degree at least 3, and no proper nonempty subgraph `S` has minimum degree at least 3. -/
structure IsThreeCoreCritical (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  nonempty : Nonempty V
  minDeg : ∀ v : V, 3 ≤ G.degree v
  critical : ∀ (S : G.Subgraph), S.verts.Nonempty →
    (∀ v : V, v ∈ S.verts → 3 ≤ (S.neighborSet v).ncard) → S = ⊤

/-- High-degree vertices `H = {v | deg v ≥ 4}`. -/
def Hset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => 4 ≤ G.degree v

/-- Cubic (degree-3) vertices `L = {v | deg v = 3}`. -/
def Lset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => G.degree v = 3

/-- Excess degree parameter `δ' = ∑_{v ∈ H} (deg(v) - 4)`. -/
def deltaPrime (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v ∈ Hset G, (G.degree v - 4)

/-- Number of neighbors of `v` lying in `H`. -/
def numHNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u => 4 ≤ G.degree u).card

/-- Number of neighbors of `v` lying in `L`. -/
def numLNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u => G.degree u = 3).card

/-- Partition `L_i = {v ∈ L | |N(v) ∩ H| = i}`. -/
def LiSet (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : Finset V :=
  (Lset G).filter fun v => numHNbrs G v = i

lemma card_H_add_card_L (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) :
    (Hset G).card + (Lset G).card = Fintype.card V := by
  classical
  have hdisj : Disjoint (Hset G) (Lset G) := by
    rw [Finset.disjoint_left]
    intro v hvH hvL
    simp only [Hset, Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hvH hvL
    omega
  have hunion : Hset G ∪ Lset G = Finset.univ := by
    ext v
    simp only [Hset, Lset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hG.minDeg v
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma degree_eq_numHNbrs_add_numLNbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (v : V) :
    G.degree v = numHNbrs G v + numLNbrs G v := by
  classical
  unfold numHNbrs numLNbrs
  rw [← G.card_neighborFinset_eq_degree]
  have hdisj : Disjoint
      ((G.neighborFinset v).filter fun u => 4 ≤ G.degree u)
      ((G.neighborFinset v).filter fun u => G.degree u = 3) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter] at hu1 hu2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext u
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hu
    have hmin := hG.minDeg u
    by_cases h4 : 4 ≤ G.degree u
    · exact Or.inl ⟨hu, h4⟩
    · exact Or.inr ⟨hu, by omega⟩
  · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu

/-- Stage 1 Lemma 1a: `H` is an independent set (no edge joins two vertices of degree ≥ 4). -/
lemma H_independent (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) {u w : V}
    (hu : 4 ≤ G.degree u) (hw : 4 ≤ G.degree w) : ¬ G.Adj u w := by
  classical
  intro hadj
  let S : G.Subgraph := (⊤ : G.Subgraph).deleteEdges {s(u, w)}
  have hne : S.verts.Nonempty := ⟨u, trivial⟩
  have hdeg : ∀ v : V, v ∈ S.verts → 3 ≤ (S.neighborSet v).ncard := by
    intro v _
    have hdiff : (G.neighborSet v \ (if v = u then {w} else if v = w then {u} else ∅)) ⊆ S.neighborSet v := by
      intro x hx
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet] at hx
      simp only [S, Subgraph.mem_neighborSet, Subgraph.deleteEdges_adj, Subgraph.top_adj,
        Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      refine ⟨hx.1, ?_⟩
      rintro (⟨hvu, hxw⟩ | ⟨hvw, hxu⟩)
      · exact hx.2 (by simp [hvu, hxw])
      · by_cases hwu : w = u
        · exact hadj.ne hwu.symm
        · exact hx.2 (by simp [hvw, hxu, hwu])
    have hle := Set.ncard_le_ncard hdiff (Set.toFinite _)
    have hcardG : (G.neighborSet v).ncard = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    split_ifs at hle with hvu hvw
    · subst hvu
      have h1 : (G.neighborSet v).ncard - ({w} : Set V).ncard ≤ (G.neighborSet v \ {w}).ncard :=
        Set.le_ncard_sdiff _ _
      rw [hcardG, Set.ncard_singleton] at h1
      omega
    · subst hvw
      have h1 : (G.neighborSet v).ncard - ({u} : Set V).ncard ≤ (G.neighborSet v \ {u}).ncard :=
        Set.le_ncard_sdiff _ _
      rw [hcardG, Set.ncard_singleton] at h1
      omega
    · rw [Set.sdiff_empty, hcardG] at hle
      have := hG.minDeg v
      omega
  have htop : S = ⊤ := hG.critical S hne hdeg
  have hSadj : S.Adj u w := by
    rw [htop]
    exact hadj
  simp only [S, Subgraph.deleteEdges_adj, Set.mem_singleton_iff, not_true_eq_false,
    and_false] at hSadj

/-- If `H` is nonempty, then every vertex of `H` has all neighbors in `L`, so `L` is nonempty. -/
lemma L_nonempty_of_H_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (hH : (Hset G).Nonempty) :
    (Lset G).Nonempty := by
  obtain ⟨u, hu⟩ := hH
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hpos : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hv
  refine ⟨v, ?_⟩
  simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmin := hG.minDeg v
  have hnot4 : ¬ 4 ≤ G.degree v := fun h4 => H_independent G hG hu h4 hv
  omega

/-- Stage 1 Lemma 1b: No degree-3 vertex has all 3 neighbors in `H` (`L_3 = ∅`). -/
lemma L3_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) {v : V} (hv : G.degree v = 3) :
    ∃ w : V, G.Adj v w ∧ G.degree w = 3 := by
  by_contra hall
  push Not at hall
  have hnbrH : ∀ w : V, G.Adj v w → 4 ≤ G.degree w := by
    intro w hadj
    have hmin := hG.minDeg w
    have hne3 := hall w hadj
    omega
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hv]; omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hu0
  let S : G.Subgraph := (⊤ : G.Subgraph).deleteVerts {v}
  have hne : S.verts.Nonempty := ⟨u0, by
    simp [S, hu0.ne.symm]⟩
  have hdeg : ∀ x : V, x ∈ S.verts → 3 ≤ (S.neighborSet x).ncard := by
    intro x hx
    simp only [S, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
    have hsub : (G.neighborSet x \ {v}) ⊆ S.neighborSet x := by
      intro y hy
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff] at hy
      simp only [S, Subgraph.mem_neighborSet, Subgraph.deleteVerts_adj, Subgraph.top_adj,
        Set.mem_singleton_iff]
      exact ⟨trivial, hx, trivial, hy.2, hy.1⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcardG : (G.neighborSet x).ncard = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    by_cases hadj : G.Adj x v
    · have h4 : 4 ≤ G.degree x := hnbrH x hadj.symm
      have h1 : (G.neighborSet x).ncard - ({v} : Set V).ncard ≤ (G.neighborSet x \ {v}).ncard :=
        Set.le_ncard_sdiff _ _
      rw [hcardG, Set.ncard_singleton] at h1
      omega
    · have hdiff : G.neighborSet x \ {v} = G.neighborSet x := by
        ext y
        simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        rintro hy rfl
        exact hadj hy
      rw [hdiff, hcardG] at hle
      have := hG.minDeg x
      omega
  have htop : S = ⊤ := hG.critical S hne hdeg
  have hvS : v ∈ S.verts := by rw [htop]; trivial
  simp [S] at hvS

/-- Consequently every `v ∈ L` has at most 2 neighbors in `H` and at least 1 neighbor in `L`. -/
lemma numHNbrs_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) {v : V} (hv : G.degree v = 3) :
    numHNbrs G v ≤ 2 := by
  obtain ⟨w, hadj, hw3⟩ := L3_empty G hG hv
  have hLpos : 1 ≤ numLNbrs G v := by
    unfold numLNbrs
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hw3⟩⟩
  have hsum := degree_eq_numHNbrs_add_numLNbrs G hG v
  omega

/-- Every vertex in `H` has all neighbors in `L`, so `numLNbrs G u = G.degree u`. -/
lemma numLNbrs_eq_degree_of_H (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) {u : V} (hu : 4 ≤ G.degree u) :
    numLNbrs G u = G.degree u := by
  have hH0 : numHNbrs G u = 0 := by
    unfold numHNbrs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact fun h4 => H_independent G hG hu h4 hw
  have hsum := degree_eq_numHNbrs_add_numLNbrs G hG u
  omega

/-- Double-counting edges between `H` and `L`:
`∑ u ∈ H, deg(u) = 4 * |H| + δ' = |L_1| + 2 * |L_2|`. -/
lemma sum_deg_H_eq_four_h_add_deltaPrime (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u ∈ Hset G, G.degree u = 4 * (Hset G).card + deltaPrime G := by
  unfold deltaPrime
  have hsplit : ∑ u ∈ Hset G, G.degree u = ∑ u ∈ Hset G, (4 + (G.degree u - 4)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_deg_H_eq_sum_numHNbrs_L (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) :
    ∑ u ∈ Hset G, G.degree u = ∑ v ∈ Lset G, numHNbrs G v := by
  have hLHS : ∑ u ∈ Hset G, G.degree u = ∑ u ∈ Hset G, ∑ v ∈ Lset G, if G.Adj u v then 1 else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [← numLNbrs_eq_degree_of_H G hG hu]
    unfold numLNbrs
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [Lset, SimpleGraph.mem_neighborFinset, and_comm]
  have hRHS : ∑ v ∈ Lset G, numHNbrs G v = ∑ v ∈ Lset G, ∑ u ∈ Hset G, if G.Adj u v then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold numHNbrs
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨h1.symm, h2⟩⟩
  rw [hLHS, hRHS, Finset.sum_comm]

lemma double_count_HL (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) :
    4 * (Hset G).card + deltaPrime G = (LiSet G 1).card + 2 * (LiSet G 2).card := by
  classical
  rw [← sum_deg_H_eq_four_h_add_deltaPrime, sum_deg_H_eq_sum_numHNbrs_L G hG]
  have hpart : Lset G = LiSet G 0 ∪ LiSet G 1 ∪ LiSet G 2 := by
    ext v
    simp only [LiSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hv3 : G.degree v = 3 := (Finset.mem_filter.mp hv).2
      have hle2 := numHNbrs_le_two G hG hv3
      have : numHNbrs G v = 0 ∨ numHNbrs G v = 1 ∨ numHNbrs G v = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hv, h0⟩)
      · exact Or.inl (Or.inr ⟨hv, h1⟩)
      · exact Or.inr ⟨hv, h2⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hd01 : Disjoint (LiSet G 0) (LiSet G 1) := by
    rw [Finset.disjoint_left]; intro v h0 h1
    simp only [LiSet, Finset.mem_filter] at h0 h1; omega
  have hd012 : Disjoint (LiSet G 0 ∪ LiSet G 1) (LiSet G 2) := by
    rw [Finset.disjoint_left]; intro v h01 h2
    simp only [LiSet, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
  rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01]
  have s0 : ∑ v ∈ LiSet G 0, numHNbrs G v = 0 :=
    Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
  have s1 : ∑ v ∈ LiSet G 1, numHNbrs G v = (LiSet G 1).card := by
    calc ∑ v ∈ LiSet G 1, numHNbrs G v
        = ∑ _v ∈ LiSet G 1, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = (LiSet G 1).card := by simp
  have s2 : ∑ v ∈ LiSet G 2, numHNbrs G v = 2 * (LiSet G 2).card := by
    calc ∑ v ∈ LiSet G 2, numHNbrs G v
        = ∑ _v ∈ LiSet G 2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = 2 * (LiSet G 2).card := by simp [mul_comm]
  rw [s0, s1, s2, zero_add]

end C3Theorem1
