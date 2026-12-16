import C3Theorem1.Stage4Theorem1
import Mathlib.Combinatorics.SimpleGraph.Clique

open SimpleGraph Finset

namespace C3Theorem1

open scoped Classical

variable {V : Type*} [Fintype V]

/-- A graph has no simple cycle of power-of-two length (`2^k` for `k ≥ 2`, i.e., `4, 8, 16, ...`). -/
def HasNoPow2Cycle {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ (v : W) (w : H.Walk v v), w.IsCycle → ∀ k : ℕ, 2 ≤ k → w.length ≠ 2 ^ k

/-- Lexicographic minimality for an Erdős–Gyárfás counterexample within a subgraph-closed
(monotone) class: `G` has `V ≠ ∅`, `δ(G) ≥ 3`, no power-of-2 cycle, and no proper nonempty
subgraph with `δ ≥ 3` and no power-of-2 cycle can be lexicographically smaller in `(|V|, |E|)`. -/
structure IsMinimalEGCounterexample (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  nonempty : Nonempty V
  minDeg : ∀ v : V, 3 ≤ G.degree v
  noPow2 : HasNoPow2Cycle G
  lexMin : ∀ (S : G.Subgraph), S.verts.Nonempty →
    (∀ v : V, v ∈ S.verts → 3 ≤ (S.neighborSet v).ncard) →
    HasNoPow2Cycle S.coe →
    ¬ (S.verts.ncard < Fintype.card V ∨
        (S.verts.ncard = Fintype.card V ∧ S.edgeSet.ncard < G.edgeSet.ncard))

/-- Subgraphs inherit absence of power-of-2 cycles (cycles map injectively via `S.hom`). -/
lemma hasNoPow2Cycle_subgraph {G : SimpleGraph V} (h : HasNoPow2Cycle G) (S : G.Subgraph) :
    HasNoPow2Cycle S.coe := by
  intro v w hw k hk
  have hinj : Function.Injective S.hom := Subtype.val_injective
  have hwG : (w.map S.hom).IsCycle := hw.map hinj
  have hlen : (w.map S.hom).length = w.length := SimpleGraph.Walk.length_map S.hom w
  rw [← hlen]
  exact h (S.hom v) (w.map S.hom) hwG k hk

/-- **Lemma 0 (Minimality implies 3-core criticality and `C_4`-freeness).** -/
lemma minimal_is_three_core_critical (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : IsMinimalEGCounterexample G) :
    IsThreeCoreCritical G := by
  refine ⟨hmin.nonempty, hmin.minDeg, ?_⟩
  intro S hne hdeg
  have hno2S : HasNoPow2Cycle S.coe := hasNoPow2Cycle_subgraph hmin.noPow2 S
  have hnotlt := hmin.lexMin S hne hdeg hno2S
  push Not at hnotlt
  rcases hnotlt with ⟨hvge, hege⟩
  have hcard_univ : (Set.univ : Set V).ncard = Fintype.card V := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hverts_eq : S.verts = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ S.verts)
    rw [hcard_univ]; exact hvge
  have hv_eq_card : S.verts.ncard = Fintype.card V := by
    rw [hverts_eq, hcard_univ]
  have hedge_le : G.edgeSet.ncard ≤ S.edgeSet.ncard := hege hv_eq_card
  have hedge_sub : S.edgeSet ⊆ G.edgeSet := S.edgeSet_subset
  have hedge_eq : S.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le hedge_sub hedge_le (Set.toFinite _)
  ext u w
  · simp [hverts_eq]
  · constructor
    · intro hS; exact S.adj_sub hS
    · intro hG
      have hmem : s(u, w) ∈ S.edgeSet := by
        rw [hedge_eq]; exact hG
      exact (S.mem_edgeSet).mp hmem

lemma minimal_c4_free (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : IsMinimalEGCounterexample G) :
    ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≠ 4 := by
  intro v w hw
  exact hmin.noPow2 v w hw 2 (by decide)

/-- **Triangle-free + `C_4`-free implies `girth ≥ 5`.** -/
lemma girth_ge_five_of_trifree_c4free (G : SimpleGraph V)
    (htri : G.CliqueFree 3)
    (hc4 : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≠ 4) :
    (5 : ℕ∞) ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro v w hw
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have hne4 : w.length ≠ 4 := hc4 v w hw
  have hne3 : w.length ≠ 3 := by
    intro hlen3
    -- A 3-cycle `v - a - b - v` produces a 3-clique `{v, a, b}`.
    let a := w.getVert 1
    let b := w.getVert 2
    have hva : G.Adj v a := by
      have := w.adj_getVert_succ (show 0 < w.length by omega)
      simpa [a] using this
    have hab : G.Adj a b := by
      have := w.adj_getVert_succ (show 1 < w.length by omega)
      simpa [a, b] using this
    have hbv : G.Adj b v := by
      have h1 := w.adj_getVert_succ (show 2 < w.length by omega)
      have h3 : w.getVert 3 = v := by
        rw [← hlen3]; exact w.getVert_length
      simpa [b, h3] using h1
    have h3cl : G.IsNClique 3 ({v, a, b} : Finset V) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hva
        · exact hbv.symm
        · exact hva.symm
        · exact absurd rfl hxy
        · exact hab
        · exact hbv
        · exact hab.symm
        · exact absurd rfl hxy
      · have hne_va : v ≠ a := hva.ne
        have hne_vb : v ≠ b := hbv.ne.symm
        have hne_ab : a ≠ b := hab.ne
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_ab]
        · simp [hne_va, hne_vb]
    exact htri {v, a, b} h3cl
  have hge5 : 5 ≤ w.length := by omega
  exact_mod_cast hge5

/-- In any 2-colorable (bipartite) graph, endpoints of a walk share a color iff the walk has even length. -/
lemma walk_color_eq_iff_even_length {W : Type*} {H : SimpleGraph W}
    (c : H.Coloring (Fin 2)) :
    ∀ {a b : W} (p : H.Walk a b), c a = c b ↔ Even p.length
  | a, _, .nil => by simp
  | a, b, .cons h p => by
      have ih := walk_color_eq_iff_even_length c p
      have hne : c a ≠ c _ := c.valid h
      simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
      have hfin : ∀ x y z : Fin 2, x ≠ y → (x = z ↔ y ≠ z) := by decide
      rw [hfin (c a) (c _) (c b) hne, not_iff_not]
      exact ih

/-- **Bipartite (2-colorable) + `C_4`-free implies `girth ≥ 6`.** -/
lemma girth_ge_six_of_bipartite_c4free (G : SimpleGraph V)
    (hbip : Nonempty (G.Coloring (Fin 2)))
    (hc4 : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≠ 4) :
    (6 : ℕ∞) ≤ G.egirth := by
  obtain ⟨c⟩ := hbip
  rw [SimpleGraph.le_egirth]
  intro v w hw
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have hne4 : w.length ≠ 4 := hc4 v w hw
  have heven : Even w.length := (walk_color_eq_iff_even_length c w).mp rfl
  rcases heven with ⟨k, hk⟩
  have hge6 : 6 ≤ w.length := by omega
  exact_mod_cast hge6

/-- **Corollary 1 (End-to-End Machine-Checked):**
Every minimal triangle-free Erdős–Gyárfás counterexample satisfies
`|L| ≥ (8/11) n` and `|H| ≤ (3/11) n`. -/
theorem corollary1_minimal_trifree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : IsMinimalEGCounterexample G) (htri : G.CliqueFree 3) :
    8 * Fintype.card V ≤ 11 * (Lset G).card ∧ 11 * (Hset G).card ≤ 3 * Fintype.card V := by
  have hcrit := minimal_is_three_core_critical G hmin
  have hg5 := girth_ge_five_of_trifree_c4free G htri (minimal_c4_free G hmin)
  exact corollary1_girth5 G hcrit hg5

/-- **Corollary 2 (End-to-End Machine-Checked):**
Every minimal bipartite Erdős–Gyárfás counterexample satisfies
`|L| ≥ (20/27) n` and `|H| ≤ (7/27) n`. -/
theorem corollary2_minimal_bipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : IsMinimalEGCounterexample G) (hbip : Nonempty (G.Coloring (Fin 2))) :
    20 * Fintype.card V ≤ 27 * (Lset G).card ∧ 27 * (Hset G).card ≤ 7 * Fintype.card V := by
  have hcrit := minimal_is_three_core_critical G hmin
  have hg6 := girth_ge_six_of_bipartite_c4free G hbip (minimal_c4_free G hmin)
  exact corollary2_girth6 G hcrit hg6

end C3Theorem1
