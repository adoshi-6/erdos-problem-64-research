import C3Theorem1.Stage2Components

open SimpleGraph Finset

namespace C3Theorem1

open scoped Classical

variable {V : Type*} [Fintype V]

/-- Stage 3 Lemma 3a (Hub Lemma):
If `H` is nonempty and `C` is any connected component of `G[L]`, then some hub `v ∈ H`
has at least two distinct neighbors in `C`. -/
lemma exists_hub_two_nbrs_in_comp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsThreeCoreCritical G) (hH : (Hset G).Nonempty)
    (C : (inducedL G).ConnectedComponent) :
    ∃ v ∈ Hset G, ∃ u w : ↥C, u ≠ w ∧ G.Adj v u.1.1 ∧ G.Adj v w.1.1 := by
  by_contra hno
  push Not at hno
  let D : Set V := Set.range fun x : ↥C => x.1.1
  let S : G.Subgraph := (⊤ : G.Subgraph).deleteVerts D
  obtain ⟨u0, hu0⟩ := hH
  have hu0_not_D : u0 ∉ D := by
    rintro ⟨x, hx⟩
    have h4 : 4 ≤ G.degree u0 := (Finset.mem_filter.mp hu0).2
    have h3 : G.degree x.1.1 = 3 := (Finset.mem_filter.mp x.1.2).2
    dsimp only at hx
    rw [hx] at h3; omega
  have hne : S.verts.Nonempty := ⟨u0, by simp [S, hu0_not_D]⟩
  have hdeg : ∀ x : V, x ∈ S.verts → 3 ≤ (S.neighborSet x).ncard := by
    intro x hx
    simp only [S, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
      Set.mem_univ, true_and] at hx
    have hsub : (G.neighborSet x \ D) ⊆ S.neighborSet x := by
      intro y hy
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet] at hy
      simp only [S, Subgraph.mem_neighborSet, Subgraph.deleteVerts_adj, Subgraph.top_adj]
      exact ⟨trivial, hx, trivial, hy.2, hy.1⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcardG : (G.neighborSet x).ncard = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    by_cases hxH : 4 ≤ G.degree x
    · have hxHmem : x ∈ Hset G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH⟩
      have hinter_le : (G.neighborSet x ∩ D).ncard ≤ 1 := by
        rw [Set.ncard_le_one_iff]
        intro a b ha hb
        rcases ha with ⟨hadja, ⟨ua, rfl⟩⟩
        rcases hb with ⟨hadjb, ⟨ub, rfl⟩⟩
        have heq : ua = ub := by
          by_contra hne_u
          exact hno x hxHmem ua ub hne_u hadja hadjb
        exact congrArg (fun z : ↥C => z.1.1) heq
      have h1 : (G.neighborSet x).ncard - (G.neighborSet x ∩ D).ncard ≤
          (G.neighborSet x \ (G.neighborSet x ∩ D)).ncard := Set.le_ncard_sdiff _ _
      have h2 : G.neighborSet x \ (G.neighborSet x ∩ D) = G.neighborSet x \ D := by
        ext y; simp
      rw [h2] at h1
      omega
    · -- x ∈ L \ D: no neighbor of x lies in D (since C is a connected component of G[L])
      have hx3 : G.degree x = 3 := by have := hG.minDeg x; omega
      have hdisj : G.neighborSet x \ D = G.neighborSet x := by
        ext y
        simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, and_iff_left_iff_imp]
        rintro hadj ⟨z, rfl⟩
        apply hx
        have hxL : x ∈ (Lset G : Set V) := by
          simp only [Finset.mem_coe, Lset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hx3
        have hxC : (⟨x, hxL⟩ : {v : V // v ∈ (Lset G : Set V)}) ∈ C := by
          have hadjL : (inducedL G).Adj ⟨x, hxL⟩ z.1 := hadj
          exact (SimpleGraph.ConnectedComponent.sound hadjL.reachable).trans z.2
        exact ⟨⟨⟨x, hxL⟩, hxC⟩, rfl⟩
      rw [hdisj, hcardG] at hle
      omega
  have htop : S = ⊤ := hG.critical S hne hdeg
  obtain ⟨x0, hx0⟩ := C.nonempty_supp
  have hx0S : x0.1 ∈ S.verts := by rw [htop]; trivial
  simp only [S, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
    Set.mem_univ, true_and] at hx0S
  exact hx0S ⟨⟨x0, hx0⟩, rfl⟩

end C3Theorem1
