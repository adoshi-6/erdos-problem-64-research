import C3Theorem1.Stage3HubLemma
import Mathlib.Combinatorics.SimpleGraph.Girth

open SimpleGraph Finset

namespace C3Theorem1

open scoped Classical

variable {V : Type*} [Fintype V]

/-- If a connected component `C` of `G[L]` is not a tree, then `|V(C)| ≤ |E(C)|`. -/
lemma card_vert_le_card_edges_of_not_isTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (inducedL G).ConnectedComponent) (hnotT : ¬ C.toSimpleGraph.IsTree) :
    Fintype.card ↥C ≤ C.toSimpleGraph.edgeFinset.card := by
  obtain ⟨T, hTle, hT⟩ := C.connected_toSimpleGraph.exists_isTree_le
  have hTne : T ≠ C.toSimpleGraph := fun heq => hnotT (heq ▸ hT)
  have hssub : T.edgeFinset ⊂ C.toSimpleGraph.edgeFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hTle he
    · intro heq
      apply hTne
      ext x y
      have : s(x, y) ∈ T.edgeFinset ↔ s(x, y) ∈ C.toSimpleGraph.edgeFinset := by rw [heq]
      simpa [SimpleGraph.mem_edgeFinset] using this
  have hlt : T.edgeFinset.card < C.toSimpleGraph.edgeFinset.card := Finset.card_lt_card hssub
  have hcardT := hT.card_edgeFinset
  omega

/-- Every internal vertex `p.getVert i` (`0 < i < p.length`) of a simple path `p`
has degree at least 2 in the host graph. -/
lemma degree_ge_two_of_internal_path {W : Type*} [Fintype W] (H : SimpleGraph W)
    {u w : W} (p : H.Walk u w) (hp : p.IsPath) {i : ℕ} (hi0 : 0 < i) (hi1 : i < p.length) :
    2 ≤ H.degree (p.getVert i) := by
  have hprev : H.Adj (p.getVert (i - 1)) (p.getVert i) := by
    have h1 : i - 1 < p.length := by omega
    have hadj := p.adj_getVert_succ h1
    rwa [show i - 1 + 1 = i by omega] at hadj
  have hnext : H.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi1
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro heq
    have hnodup := hp.support_nodup
    have hlen : p.support.length = p.length + 1 := p.length_support
    have h1 : i - 1 < p.support.length := by omega
    have h2 : i + 1 < p.support.length := by omega
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at heq
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  rw [← H.card_neighborFinset_eq_degree]
  have hpair : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset W) ⊆ H.neighborFinset (p.getVert i) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hprev.symm
    · exact hnext
  have hcard2 : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset W).card = 2 :=
    Finset.card_pair hne
  calc 2 = ({p.getVert (i - 1), p.getVert (i + 1)} : Finset W).card := hcard2.symm
    _ ≤ (H.neighborFinset (p.getVert i)).card := Finset.card_le_card hpair

/-- Stage 4 Lemma 4a (Path + Cycle Step):
If `C` is a tree component of `G[L]`, `H` is nonempty, and `g ≤ G.egirth`,
then `g - 3 ≤ 2 * |L_0(C)| + |L_1(C)|`. -/
lemma tree_comp_s_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (hH : (Hset G).Nonempty)
    (g : ℕ) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth)
    (C : (inducedL G).ConnectedComponent) (hT : C.toSimpleGraph.IsTree) :
    g - 3 ≤ 2 * (compLi G C 0).card + (compLi G C 1).card := by
  obtain ⟨v, hvH, u, w, huw, hvu, hvw⟩ := exists_hub_two_nbrs_in_comp G hG hH C
  obtain ⟨p, hp⟩ := (hT.connected u w).exists_isPath
  -- Embed `C.toSimpleGraph` into `G` via `x ↦ x.1.1`.
  let emb : C.toSimpleGraph ↪g G :=
    { toFun := fun x => x.1.1
      inj' := fun a b h => Subtype.ext (Subtype.ext h)
      map_rel_iff' := fun {_ _} => Iff.rfl }
  let pG : G.Walk u.1.1 w.1.1 := p.map emb.toHom
  have hpG_path : pG.IsPath := hp.map emb.injective
  have hv_not_supp : v ∉ pG.support := by
    intro hvmem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hvmem
    obtain ⟨x, _, hxv⟩ := hvmem
    have h4 : 4 ≤ G.degree v := (Finset.mem_filter.mp hvH).2
    have h3 : G.degree x.1.1 = 3 := (Finset.mem_filter.mp x.1.2).2
    change x.1.1 = v at hxv
    rw [hxv] at h3; omega
  -- Append edge `w.1.1 - v` to `pG`, then prepend `v - u.1.1` to form a simple cycle of length `p.length + 2`.
  let qG : G.Walk u.1.1 v := pG.concat hvw.symm
  have hqG_path : qG.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsupp : qG.support = pG.support ++ [v] := SimpleGraph.Walk.support_concat pG hvw.symm
    rw [hsupp, List.nodup_append]
    refine ⟨hpG_path.support_nodup, List.nodup_singleton v, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro hxv
    subst hxv
    exact hv_not_supp hx
  have hedge_not_mem : s(v, u.1.1) ∉ qG.edges := by
    have hq : qG.edges = pG.edges ++ [s(w.1.1, v)] := by
      simpa [qG, List.concat_eq_append] using SimpleGraph.Walk.edges_concat pG hvw.symm
    rw [hq, List.mem_append, List.mem_singleton]
    rintro (hmem | heq)
    · exact hv_not_supp (SimpleGraph.Walk.fst_mem_support_of_mem_edges pG hmem)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hvw.ne h1
      · exact huw (Subtype.ext (Subtype.ext h2))
  let cyc : G.Walk v v := SimpleGraph.Walk.cons hvu qG
  have hcyc : cyc.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff qG hvu).mpr ⟨hqG_path, hedge_not_mem⟩
  have hcyc_len : cyc.length = p.length + 2 := by
    simp [cyc, qG, pG, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_map]
  have hg_le_cyc : (g : ℕ∞) ≤ cyc.length := SimpleGraph.le_egirth.mp hgirth v cyc hcyc
  have hg_le_nat : g ≤ p.length + 2 := by
    rw [hcyc_len] at hg_le_cyc
    exact_mod_cast hg_le_cyc
  -- Count the `p.length - 1` distinct internal vertices `p.getVert i` (`i ∈ Ioo 0 p.length`).
  have hinj : Set.InjOn (fun i => p.getVert i) (Finset.Ioo 0 p.length : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
    have hnodup := hp.support_nodup
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hij
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  have hmaps : Set.MapsTo (fun i => p.getVert i) (Finset.Ioo 0 p.length : Set ℕ)
      ((compLi G C 0 ∪ compLi G C 1 : Finset ↥C) : Set ↥C) := by
    intro i hi
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
    have hdeg2 : 2 ≤ C.toSimpleGraph.degree (p.getVert i) :=
      degree_ge_two_of_internal_path C.toSimpleGraph p hp hi.1 hi.2
    rw [degree_comp_eq_degree_inducedL, degree_inducedL_eq_three_sub G hG] at hdeg2
    have hle1 : numHNbrs G (p.getVert i).1.1 ≤ 1 := by omega
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, compLi, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hcard_Ioo : (Finset.Ioo 0 p.length).card ≤ (compLi G C 0 ∪ compLi G C 1).card :=
    Finset.card_le_card_of_injOn (fun i => p.getVert i) hmaps hinj
  have hdisj01 : Disjoint (compLi G C 0) (compLi G C 1) := by
    rw [Finset.disjoint_left]; intro x h0 h1
    simp only [compLi, Finset.mem_filter] at h0 h1; omega
  rw [Finset.card_union_of_disjoint hdisj01, Nat.card_Ioo] at hcard_Ioo
  omega

/-- Componentwise inequality `(g - 1) * e_H(C) ≤ (g + 1) * |V(C)|` for every component `C` of `G[L]`. -/
lemma comp_ineq_all (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (hH : (Hset G).Nonempty)
    (g : ℕ) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth)
    (C : (inducedL G).ConnectedComponent) :
    (g - 1) * compEH G C ≤ (g + 1) * Fintype.card ↥C := by
  by_cases hT : C.toSimpleGraph.IsTree
  · exact comp_ineq_of_isTree G hG C hT g hg (tree_comp_s_ge G hG hH g hg hgirth C hT)
  · exact comp_ineq_of_nontree G hG C (card_vert_le_card_edges_of_not_isTree G C hT) g hg

/-- Partitioning `L` across connected components of `G[L]`: `∑ C, |V(C)| = |L|`. -/
lemma sum_comp_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ C : (inducedL G).ConnectedComponent, Fintype.card ↥C = (Lset G).card := by
  have h1 : ∑ C : (inducedL G).ConnectedComponent, Fintype.card ↥C =
      Fintype.card (Σ C : (inducedL G).ConnectedComponent, ↥C) := (Fintype.card_sigma).symm
  rw [h1]
  let e : (Σ C : (inducedL G).ConnectedComponent, ↥C) ≃ {v : V // v ∈ (Lset G : Set V)} :=
    { toFun := fun p => p.2.1
      invFun := fun v => ⟨(inducedL G).connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨C, ⟨v, hv⟩⟩ => by
        subst hv
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp only [Finset.mem_coe, Fintype.card_coe]

/-- Partitioning `e(H, L)` across connected components of `G[L]`:
`∑ C, e_H(C) = |L_1| + 2 * |L_2|`. -/
lemma sum_comp_Li (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    ∑ C : (inducedL G).ConnectedComponent, (compLi G C i).card = (LiSet G i).card := by
  have h1 : ∑ C : (inducedL G).ConnectedComponent, (compLi G C i).card =
      ((Finset.univ : Finset ((inducedL G).ConnectedComponent)).sigma (fun C => compLi G C i)).card :=
    (Finset.card_sigma _ _).symm
  rw [h1]
  refine Finset.card_bij (fun p _ => p.2.1.1) ?_ ?_ ?_
  · intro ⟨C, x⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, compLi, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨x.1.2, hx⟩
  · intro ⟨C1, x1⟩ _ ⟨C2, x2⟩ _ heq
    have hv : x1.1 = x2.1 := Subtype.ext heq
    have hC : C1 = C2 := by
      have h1' : (inducedL G).connectedComponentMk x1.1 = C1 := x1.2
      have h2' : (inducedL G).connectedComponentMk x2.1 = C2 := x2.2
      rw [← h1', ← h2', hv]
    subst hC
    have hx : x1 = x2 := Subtype.ext hv
    subst hx
    rfl
  · intro v hv
    rw [LiSet, Finset.mem_filter] at hv
    let vL : {x : V // x ∈ (Lset G : Set V)} := ⟨v, hv.1⟩
    let C : (inducedL G).ConnectedComponent := (inducedL G).connectedComponentMk vL
    refine ⟨⟨C, ⟨vL, rfl⟩⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, compLi, Finset.mem_filter]
    exact hv.2

lemma sum_comp_EH (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsThreeCoreCritical G) :
    ∑ C : (inducedL G).ConnectedComponent, compEH G C = 4 * (Hset G).card + deltaPrime G := by
  unfold compEH
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_comp_Li, sum_comp_Li, double_count_HL G hG]

/-- **Theorem 1 (Main Inequality).**
For every finite simple 3-core-critical graph `G` with girth at least `g ≥ 3`:
`(g - 1) * (4 * |H| + δ') ≤ (g + 1) * |L|`. -/
theorem theorem1_main (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (g : ℕ) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    (g - 1) * (4 * (Hset G).card + deltaPrime G) ≤ (g + 1) * (Lset G).card := by
  by_cases hH : (Hset G).Nonempty
  · rw [← sum_comp_EH G hG, ← sum_comp_card G, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun C _ => comp_ineq_all G hG hH g hg hgirth C
  · rw [Finset.not_nonempty_iff_eq_empty] at hH
    have hdp : deltaPrime G = 0 := by simp [deltaPrime, hH]
    simp [hH, hdp]

/-- **Theorem 1 (Linear Density Bounds).**
`4(g - 1) * n ≤ (5g - 3) * |L|` and `(5g - 3) * |H| ≤ (g + 1) * n`. -/
theorem theorem1_linear_L (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (g : ℕ) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    4 * (g - 1) * Fintype.card V ≤ (5 * g - 3) * (Lset G).card := by
  have hmain := theorem1_main G hG g hg hgirth
  have hpart := card_H_add_card_L G hG
  have hg1 : 1 ≤ g := by omega
  zify [hg, hg1, show 3 ≤ 5 * g by omega] at hmain hpart ⊢
  nlinarith

theorem theorem1_linear_H (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (g : ℕ) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    (5 * g - 3) * (Hset G).card ≤ (g + 1) * Fintype.card V := by
  have hmain := theorem1_main G hG g hg hgirth
  have hpart := card_H_add_card_L G hG
  have hg1 : 1 ≤ g := by omega
  zify [hg, hg1, show 3 ≤ 5 * g by omega] at hmain hpart ⊢
  nlinarith

/-- **Corollary 1 (Girth ≥ 5, including triangle-free minimal counterexamples to Erdős–Gyárfás):**
`|L| ≥ (8/11) n` and `|H| ≤ (3/11) n`. -/
theorem corollary1_girth5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (hgirth : (5 : ℕ∞) ≤ G.egirth) :
    8 * Fintype.card V ≤ 11 * (Lset G).card ∧ 11 * (Hset G).card ≤ 3 * Fintype.card V := by
  have hL := theorem1_linear_L G hG 5 (by decide) hgirth
  have hH := theorem1_linear_H G hG 5 (by decide) hgirth
  omega

/-- **Corollary 2 (Girth ≥ 6, including bipartite minimal counterexamples to Erdős–Gyárfás):**
`|L| ≥ (20/27) n` and `|H| ≤ (7/27) n`. -/
theorem corollary2_girth6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (hgirth : (6 : ℕ∞) ≤ G.egirth) :
    20 * Fintype.card V ≤ 27 * (Lset G).card ∧ 27 * (Hset G).card ≤ 7 * Fintype.card V := by
  have hL := theorem1_linear_L G hG 6 (by decide) hgirth
  have hH := theorem1_linear_H G hG 6 (by decide) hgirth
  omega

end C3Theorem1
