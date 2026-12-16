import C3Theorem1.Stage5MinimalCounterexamples

open SimpleGraph Finset

namespace C3Theorem1

/-!
# Stage 6: Non-Vacuity and Sharpness (Mutation) Audit of Lean 4 Definitions

1. `K4_isThreeCoreCritical`: `⊤ : SimpleGraph (Fin 4)` satisfies `IsThreeCoreCritical`
   (proves `IsThreeCoreCritical` is non-vacuous).
2. `G6_isThreeCoreCritical` + `G6_achieves_equality`: an explicit 6-vertex graph `G6`
   (`H = {0, 1}` of degree 4, `L = {2, 3, 4, 5}` of degree 3, matching `2-3`, `4-5`)
   satisfies `IsThreeCoreCritical G6`, `(3 : ℕ∞) ≤ G6.egirth`, `(Hset G6).card = 2`,
   `(Lset G6).card = 4`, `deltaPrime G6 = 0`, and hits **exact equality** in `theorem1_main`
   (`(3 + 1) * 4 = (3 - 1) * (4 * 2 + 0)`). This simultaneously proves:
   - non-vacuity with `h > 0`, and
   - mutation test: the inequality `(g - 1) * (4h + δ') + 1 ≤ (g + 1) * |L|` is **false**!
-/

lemma K4_isThreeCoreCritical : IsThreeCoreCritical (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨⟨0⟩, ?_, ?_⟩
  · intro v; decide +revert
  · intro S hne hdeg
    obtain ⟨v0, hv0⟩ := hne
    have hcard_le : (S.neighborSet v0).ncard ≤ (Set.univ \ ({v0} : Set (Fin 4))).ncard := by
      apply Set.ncard_le_ncard
      · intro x hx
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact (S.adj_sub hx).ne.symm
      · exact Set.toFinite _
    have hge3 := hdeg v0 hv0
    have hdiff3 : (Set.univ \ ({v0} : Set (Fin 4))).ncard = 3 := by
      rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin, Set.ncard_singleton]
    have hnbr_eq : S.neighborSet v0 = Set.univ \ {v0} :=
      Set.eq_of_subset_of_ncard_le (fun x hx => by
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact (S.adj_sub hx).ne.symm) (by omega)
    have hallV : S.verts = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_cases hx : x = v0
      · exact hx ▸ hv0
      · have hmem : x ∈ S.neighborSet v0 := by rw [hnbr_eq]; simp [hx]
        exact S.edge_vert hmem.symm
    ext u w
    · simp [hallV]
    · constructor
      · intro h; exact S.adj_sub h
      · intro hne_uw
        have huS : u ∈ S.verts := by rw [hallV]; trivial
        have hge3u := hdeg u huS
        have hdiff3u : (Set.univ \ ({u} : Set (Fin 4))).ncard = 3 := by
          rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_fin, Set.ncard_singleton]
        have hnbr_u : S.neighborSet u = Set.univ \ {u} :=
          Set.eq_of_subset_of_ncard_le (fun x hx => by
            simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
            exact (S.adj_sub hx).ne.symm) (by omega)
        have hw_mem : w ∈ S.neighborSet u := by rw [hnbr_u]; simp [hne_uw.ne.symm]
        exact hw_mem

/-- The 6-vertex ratio-2 minimizer `EQ~o`: `H = {0, 1}` (deg 4), `L = {2, 3, 4, 5}` (deg 3),
with all `H`-`L` edges plus matching `(2, 3)` and `(4, 5)`. -/
def G6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · decide
    · decide
    · decide
    · decide⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel G6.Adj := fun u v => by unfold G6; infer_instance

lemma G6_deg_vals :
    G6.degree 0 = 4 ∧ G6.degree 1 = 4 ∧
    G6.degree 2 = 3 ∧ G6.degree 3 = 3 ∧ G6.degree 4 = 3 ∧ G6.degree 5 = 3 := by
  decide

lemma G6_cards :
    (Hset G6).card = 2 ∧ (Lset G6).card = 4 ∧ deltaPrime G6 = 0 := by
  decide

lemma G6_isThreeCoreCritical : IsThreeCoreCritical G6 := by
  refine ⟨⟨0⟩, ?_, ?_⟩
  · intro v; decide +revert
  · intro S hne hdeg
    -- Helper: if any L-vertex `x` is in `S`, all 3 of its G6-neighbors are in `S.neighborSet x`.
    have hL_full : ∀ x : Fin 6, 2 ≤ x.val → x ∈ S.verts → S.neighborSet x = G6.neighborSet x := by
      intro x hx2 hxS
      have hcardG : (G6.neighborSet x).ncard = G6.degree x := by
        rw [← G6.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G6.coe_neighborFinset]
      have hdeg3 : (G6.neighborSet x).ncard = 3 := by
        rw [hcardG]
        fin_cases x <;> simp_all [G6_deg_vals]
      exact Set.eq_of_subset_of_ncard_le (fun y hy => S.adj_sub hy) (by rw [hdeg3]; exact hdeg x hxS)
    -- Step 1: S contains at least one L-vertex (if an H-vertex is in S, it has ≥ 3 neighbors in S, all in L!).
    have hexL : ∃ x : Fin 6, 2 ≤ x.val ∧ x ∈ S.verts := by
      obtain ⟨v0, hv0⟩ := hne
      by_cases h2 : 2 ≤ v0.val
      · exact ⟨v0, h2, hv0⟩
      · have hpos : 0 < (S.neighborSet v0).ncard := by have := hdeg v0 hv0; omega
        obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S.neighborSet v0).ncard ≠ 0)
        have hadj : G6.Adj v0 y := S.adj_sub hy
        have hy2 : 2 ≤ y.val := by
          change (v0.val < 2 ∧ 2 ≤ y.val) ∨ (2 ≤ v0.val ∧ y.val < 2) ∨
            (v0 = 2 ∧ y = 3) ∨ (v0 = 3 ∧ y = 2) ∨ (v0 = 4 ∧ y = 5) ∨ (v0 = 5 ∧ y = 4) at hadj
          rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨y, hy2, S.edge_vert hy.symm⟩
    -- Step 2: From one L-vertex, both H-vertices 0 and 1 are in S (all L-vertices are adjacent to 0 and 1).
    obtain ⟨x0, hx0_2, hx0_S⟩ := hexL
    have h0S : (0 : Fin 6) ∈ S.verts := by
      have hmem : (0 : Fin 6) ∈ S.neighborSet x0 := by
        rw [hL_full x0 hx0_2 hx0_S]; unfold G6; simp [hx0_2]
      exact S.edge_vert hmem.symm
    have h1S : (1 : Fin 6) ∈ S.verts := by
      have hmem : (1 : Fin 6) ∈ S.neighborSet x0 := by
        rw [hL_full x0 hx0_2 hx0_S]; unfold G6; simp [hx0_2]
      exact S.edge_vert hmem.symm
    -- Step 3: Vertex 0 has ≥ 3 neighbors in S (all in {2,3,4,5}), so it hits BOTH {2,3} and {4,5};
    -- by hL_full, hitting one vertex of {2,3} brings in its partner, and similarly for {4,5}!
    have h0_nbrs_ge3 : 3 ≤ (S.neighborSet 0).ncard := hdeg 0 h0S
    have h23 : (2 : Fin 6) ∈ S.verts ∨ (3 : Fin 6) ∈ S.verts := by
      by_contra hnone
      push Not at hnone
      have hsub : S.neighborSet 0 ⊆ ({4, 5} : Set (Fin 6)) := by
        intro y hy
        have hadj := S.adj_sub hy
        have hyS := S.edge_vert hy.symm
        unfold G6 at hadj; simp only at hadj
        fin_cases y <;> simp_all
      have hle2 : (S.neighborSet 0).ncard ≤ ({4, 5} : Set (Fin 6)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2c : ({4, 5} : Set (Fin 6)).ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
      omega
    have h45 : (4 : Fin 6) ∈ S.verts ∨ (5 : Fin 6) ∈ S.verts := by
      by_contra hnone
      push Not at hnone
      have hsub : S.neighborSet 0 ⊆ ({2, 3} : Set (Fin 6)) := by
        intro y hy
        have hadj := S.adj_sub hy
        have hyS := S.edge_vert hy.symm
        unfold G6 at hadj; simp only at hadj
        fin_cases y <;> simp_all
      have hle2 : (S.neighborSet 0).ncard ≤ ({2, 3} : Set (Fin 6)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2c : ({2, 3} : Set (Fin 6)).ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
      omega
    have h2S : (2 : Fin 6) ∈ S.verts := by
      rcases h23 with h2 | h3
      · exact h2
      · have hmem : (2 : Fin 6) ∈ S.neighborSet 3 := by rw [hL_full 3 (by decide) h3]; decide
        exact S.edge_vert hmem.symm
    have h3S : (3 : Fin 6) ∈ S.verts := by
      have hmem : (3 : Fin 6) ∈ S.neighborSet 2 := by rw [hL_full 2 (by decide) h2S]; decide
      exact S.edge_vert hmem.symm
    have h4S : (4 : Fin 6) ∈ S.verts := by
      rcases h45 with h4 | h5
      · exact h4
      · have hmem : (4 : Fin 6) ∈ S.neighborSet 5 := by rw [hL_full 5 (by decide) h5]; decide
        exact S.edge_vert hmem.symm
    have h5S : (5 : Fin 6) ∈ S.verts := by
      have hmem : (5 : Fin 6) ∈ S.neighborSet 4 := by rw [hL_full 4 (by decide) h4S]; decide
      exact S.edge_vert hmem.symm
    have hallV : S.verts = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      fin_cases x <;> assumption
    ext u w
    · simp [hallV]
    · constructor
      · intro h; exact S.adj_sub h
      · intro hadj
        by_cases hu2 : 2 ≤ u.val
        · have huS : u ∈ S.verts := by rw [hallV]; trivial
          have : w ∈ S.neighborSet u := by rw [hL_full u hu2 huS]; exact hadj
          exact this
        · have hw2 : 2 ≤ w.val := by
            change (u.val < 2 ∧ 2 ≤ w.val) ∨ (2 ≤ u.val ∧ w.val < 2) ∨
              (u = 2 ∧ w = 3) ∨ (u = 3 ∧ w = 2) ∨ (u = 4 ∧ w = 5) ∨ (u = 5 ∧ w = 4) at hadj
            rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hwS : w ∈ S.verts := by rw [hallV]; trivial
          have : u ∈ S.neighborSet w := by rw [hL_full w hw2 hwS]; exact hadj.symm
          exact this.symm

/-- **Formal Sharpness & Mutation Test:**
`G6` satisfies all hypotheses of `theorem1_main` at `g = 3` (`3 ≤ G6.egirth`, `IsThreeCoreCritical G6`)
with `h = 2 > 0` and achieves **exact equality** `(3 + 1) * |L| = (3 - 1) * (4 * h + δ')`,
proving that strengthening the bound by even `+1` is false! -/
theorem theorem1_mutation_tight_at_g3 :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsThreeCoreCritical G → (3 : ℕ∞) ≤ G.egirth →
        (3 - 1) * (4 * (Hset G).card + deltaPrime G) + 1 ≤ (3 + 1) * (Lset G).card) := by
  intro hmut
  have hbad := hmut (Fin 6) G6 G6_isThreeCoreCritical SimpleGraph.three_le_egirth
  obtain ⟨hH, hL, hdp⟩ := G6_cards
  rw [hH, hL, hdp] at hbad
  omega

/-- **Hypothesis-Sensitivity Mutation Test 1 (Girth hypothesis is required):**
`G6` is `3`-core-critical with `h = 2`, `|L| = 4`, `δ' = 0`, and girth `3`;
the `g = 4` inequality `(4 - 1) * (4h + δ') ≤ (4 + 1) * |L|` becomes `24 ≤ 20`, which is false. -/
theorem theorem1_mutation_needs_girth_hypothesis :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsThreeCoreCritical G →
        (4 - 1) * (4 * (Hset G).card + deltaPrime G) ≤ (4 + 1) * (Lset G).card) := by
  intro hmut
  have hbad := hmut (Fin 6) G6 G6_isThreeCoreCritical
  obtain ⟨hH, hL, hdp⟩ := G6_cards
  rw [hH, hL, hdp] at hbad
  omega

lemma K5_cards :
    (Hset (⊤ : SimpleGraph (Fin 5))).card = 5 ∧
    (Lset (⊤ : SimpleGraph (Fin 5))).card = 0 ∧
    deltaPrime (⊤ : SimpleGraph (Fin 5)) = 0 := by
  decide

lemma K5_not_isThreeCoreCritical : ¬ IsThreeCoreCritical (⊤ : SimpleGraph (Fin 5)) := by
  intro hcrit
  let S : (⊤ : SimpleGraph (Fin 5)).Subgraph :=
    (⊤ : (⊤ : SimpleGraph (Fin 5)).Subgraph).deleteVerts ({4} : Set (Fin 5))
  have hne : S.verts.Nonempty := ⟨0, by
    simp only [S, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and]; decide⟩
  have hdeg : ∀ v : Fin 5, v ∈ S.verts → 3 ≤ (S.neighborSet v).ncard := by
    intro v hv
    simp only [S, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and] at hv
    have hset : S.neighborSet v = (({0, 1, 2, 3} : Finset (Fin 5)).erase v : Set (Fin 5)) := by
      ext w
      simp only [Subgraph.mem_neighborSet, S, Subgraph.deleteVerts_adj, Subgraph.top_adj,
        SimpleGraph.top_adj, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> fin_cases w <;> simp_all
    rw [hset, Set.ncard_coe_finset]
    fin_cases v <;> simp_all
  have htop := hcrit.critical S hne hdeg
  have h4 : (4 : Fin 5) ∈ S.verts := by rw [htop]; trivial
  simp [S] at h4

/-- **Hypothesis-Sensitivity Mutation Test 2 (3-core-criticality hypothesis is required):**
`K_5` has `δ ≥ 3` and `egirth ≥ 3`, with `h = 5`, `|L| = 0`, `δ' = 0`; the conclusion
`40 ≤ 0` fails, and `K_5` is not `3`-core-critical because it contains `K_4`. -/
theorem theorem1_mutation_needs_criticality_hypothesis :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → (∀ v : V, 3 ≤ G.degree v) → (3 : ℕ∞) ≤ G.egirth →
        (3 - 1) * (4 * (Hset G).card + deltaPrime G) ≤ (3 + 1) * (Lset G).card) := by
  intro hmut
  have hbad := hmut (Fin 5) (⊤ : SimpleGraph (Fin 5)) ⟨0⟩ (fun v => by decide +revert)
    SimpleGraph.three_le_egirth
  obtain ⟨hH, hL, hdp⟩ := K5_cards
  rw [hH, hL, hdp] at hbad
  omega

/-- **General Connected Cubic Lemma:**
Every finite connected `3`-regular simple graph is `3`-core-critical. -/
theorem connected_cubic_isThreeCoreCritical {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : ∀ v : V, G.degree v = 3) :
    IsThreeCoreCritical G := by
  refine ⟨hconn.nonempty, fun v => by rw [hcubic v], ?_⟩
  intro S hne hdeg
  have hfull : ∀ v : V, v ∈ S.verts → S.neighborSet v = G.neighborSet v := by
    intro v hv
    have hcardG : (G.neighborSet v).ncard = 3 := by
      rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hcubic v]
    exact Set.eq_of_subset_of_ncard_le (fun w hw => S.adj_sub hw) (by rw [hcardG]; exact hdeg v hv)
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S.verts → b ∈ S.verts := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      have hy : y ∈ S.verts := by
        have hmem : y ∈ S.neighborSet x := by rw [hfull x hx]; exact hxy
        exact S.edge_vert hmem.symm
      exact ih hy
  obtain ⟨v0, hv0⟩ := hne
  have hallV : S.verts = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨w⟩ := hconn v0 x
    exact hwalk w hv0
  ext u w
  · simp [hallV]
  · constructor
    · intro hS; exact S.adj_sub hS
    · intro hG
      have huS : u ∈ S.verts := by rw [hallV]; trivial
      have hmem : w ∈ S.neighborSet u := by rw [hfull u huS]; exact hG
      exact hmem

/-- The Petersen graph on `Fin 10`: outer 5-cycle `0-1-2-3-4-0`, inner 5-star `5-7-9-6-8-5`,
and spokes `i-(i+5)`. -/
def petersen : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val ∧
      ((u.val - 5 + 2) % 5 = v.val - 5 ∨ (v.val - 5 + 2) % 5 = u.val - 5)) ∨
    (u.val < 5 ∧ v.val = u.val + 5) ∨
    (v.val < 5 ∧ u.val = v.val + 5)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, Or.inr h3⟩
    · exact Or.inl ⟨h2, h1, Or.inl h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, Or.inl h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel petersen.Adj := fun u v => by unfold petersen; infer_instance

lemma petersen_cubic : ∀ v : Fin 10, petersen.degree v = 3 := by
  intro v; decide +revert

lemma petersen_connected : petersen.Connected := by
  refine SimpleGraph.Connected.mk ?_
  have h0 : ∀ v : Fin 10, petersen.Reachable 0 v := by
    intro v
    have h01 : petersen.Adj 0 1 := by decide
    have h12 : petersen.Adj 1 2 := by decide
    have h23 : petersen.Adj 2 3 := by decide
    have h04 : petersen.Adj 0 4 := by decide
    have h05 : petersen.Adj 0 5 := by decide
    have h16 : petersen.Adj 1 6 := by decide
    have h27 : petersen.Adj 2 7 := by decide
    have h38 : petersen.Adj 3 8 := by decide
    have h49 : petersen.Adj 4 9 := by decide
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact h04.reachable
    · exact h05.reachable
    · exact h01.reachable.trans h16.reachable
    · exact (h01.reachable.trans h12.reachable).trans h27.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h38.reachable
    · exact h04.reachable.trans h49.reachable
  intro u v
  exact (h0 u).symm.trans (h0 v)

/-- **Non-Vacuity at Girth ≥ 5:** the Petersen graph is `3`-core-critical. -/
theorem petersen_isThreeCoreCritical : IsThreeCoreCritical petersen :=
  connected_cubic_isThreeCoreCritical petersen petersen_connected petersen_cubic

lemma petersen_no_common_adj :
    ∀ x y : Fin 10, petersen.Adj x y →
      Disjoint (petersen.neighborFinset x) (petersen.neighborFinset y) := by
  decide

lemma petersen_common_le_one :
    ∀ x y : Fin 10, x ≠ y →
      (petersen.neighborFinset x ∩ petersen.neighborFinset y).card ≤ 1 := by
  decide

/-- **Non-Vacuity at Girth ≥ 5:** the Petersen graph has `egirth ≥ 5`. -/
theorem petersen_girth_ge_five : (5 : ℕ∞) ≤ petersen.egirth := by
  rw [SimpleGraph.le_egirth]
  intro v w hw
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have hne3 : w.length ≠ 3 := by
    intro h3
    cases w with
    | nil => simp at h3
    | cons h1 w1 =>
      cases w1 with
      | nil => simp at h3
      | cons h2 w2 =>
        cases w2 with
        | nil => simp at h3
        | cons h3' w3 =>
          cases w3 with
          | cons _ _ => simp at h3
          | nil =>
            rename_i a b
            have hdisj := petersen_no_common_adj v a h1
            have hb1 : b ∈ petersen.neighborFinset v := by
              rw [SimpleGraph.mem_neighborFinset]; exact h3'.symm
            have hb2 : b ∈ petersen.neighborFinset a := by
              rw [SimpleGraph.mem_neighborFinset]; exact h2
            exact Finset.disjoint_left.mp hdisj hb1 hb2
  have hne4 : w.length ≠ 4 := by
    intro h4
    cases w with
    | nil => simp at h4
    | cons h1 w1 =>
      cases w1 with
      | nil => simp at h4
      | cons h2 w2 =>
        cases w2 with
        | nil => simp at h4
        | cons h3' w3 =>
          cases w3 with
          | nil => simp at h4
          | cons h4' w4 =>
            cases w4 with
            | cons _ _ => simp at h4
            | nil =>
              rename_i a b c
              have hnod := hw.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
                or_false, not_or] at hnod
              have hac : a ≠ c := hnod.1.2.1
              have hbv : b ≠ v := hnod.2.1.2
              have hle := petersen_common_le_one v b hbv.symm
              have ha_mem : a ∈ petersen.neighborFinset v ∩ petersen.neighborFinset b := by
                simp [SimpleGraph.mem_neighborFinset, h1, h2.symm]
              have hc_mem : c ∈ petersen.neighborFinset v ∩ petersen.neighborFinset b := by
                simp [SimpleGraph.mem_neighborFinset, h4'.symm, h3']
              have hsub : ({a, c} : Finset (Fin 10)) ⊆
                  petersen.neighborFinset v ∩ petersen.neighborFinset b := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              have h2le : 2 ≤ (petersen.neighborFinset v ∩ petersen.neighborFinset b).card := by
                calc 2 = ({a, c} : Finset (Fin 10)).card := (Finset.card_pair hac).symm
                  _ ≤ _ := Finset.card_le_card hsub
              omega
  have hge5 : 5 ≤ w.length := by omega
  exact_mod_cast hge5

end C3Theorem1
