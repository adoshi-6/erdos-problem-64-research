/-
  OddCyclePlusOneH1a.lean (Phase 8 — Direction 1: Odd-Cycle-Plus-One Structure)

  Kernel-verified, non-asymptotic theorem for ALL cubic graphs (finite or infinite):

    Theorem (cubic_every_edge_on_C5_has_C4_or_C8):
      Let G be any simple graph with at least one edge such that:
        (1) every vertex has degree exactly 3, and
        (2) every edge of G lies on a simple 5-cycle.
      Then G contains either a simple 4-cycle (C_4) or a simple 8-cycle (C_8).

  Self-contained (zero Mathlib imports), 0 sorry, pure standard axioms.
-/

namespace AgentOddCyclePlusOneH1a

structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ ⦃u v⦄, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v

def HasC4 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

def HasC8 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v0 v1 v2 v3 v4 v5 v6 v7 : V,
    [v0, v1, v2, v3, v4, v5, v6, v7].Nodup ∧
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
    G.Adj v4 v5 ∧ G.Adj v5 v6 ∧ G.Adj v6 v7 ∧ G.Adj v7 v0

def EdgeOnC5 {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ c d e : V,
    [u, v, c, d, e].Nodup ∧
    G.Adj u v ∧ G.Adj v c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e u

def IsCubic {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ a b c : V,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ w : V, G.Adj v w ↔ w = a ∨ w = b ∨ w = c

private theorem ns {α : Type} {x y : α} (h : ¬ x = y) : y ≠ x := fun e => h e.symm

private theorem cubic_third_nb {V : Type} {G : SimpleGraph V} (hcub : IsCubic G)
    {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    ∃ w : V, w ≠ a ∧ w ≠ b ∧ G.Adj v w ∧
      ∀ z : V, G.Adj v z → z = a ∨ z = b ∨ z = w := by
  rcases hcub v with ⟨x, y, z, hxy, hxz, hyz, hiff⟩
  have h1 := (hiff a).mp hva
  have h2 := (hiff b).mp hvb
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨z, ns hxz, ns hyz, (hiff z).mpr (Or.inr (Or.inr rfl)), fun u hu => (hiff u).mp hu⟩
  · exact ⟨y, ns hxy, hyz, (hiff y).mpr (Or.inr (Or.inl rfl)),
      fun u hu => by rcases (hiff u).mp hu with rfl | rfl | rfl <;> simp⟩
  · exact ⟨z, ns hyz, ns hxz, (hiff z).mpr (Or.inr (Or.inr rfl)),
      fun u hu => by rcases (hiff u).mp hu with rfl | rfl | rfl <;> simp⟩
  · exact absurd rfl hab
  · exact ⟨x, hxy, hxz, (hiff x).mpr (Or.inl rfl),
      fun u hu => by rcases (hiff u).mp hu with rfl | rfl | rfl <;> simp⟩
  · exact ⟨y, hyz, ns hxy, (hiff y).mpr (Or.inr (Or.inl rfl)),
      fun u hu => by rcases (hiff u).mp hu with rfl | rfl | rfl <;> simp⟩
  · exact ⟨x, hxz, hxy, (hiff x).mpr (Or.inl rfl),
      fun u hu => by rcases (hiff u).mp hu with rfl | rfl | rfl <;> simp⟩
  · exact absurd rfl hab

private theorem cubic_no_four_nbs {V : Type} {G : SimpleGraph V} (hcub : IsCubic G)
    {v a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d) : False := by
  rcases cubic_third_nb hcub hab ha hb with ⟨w, _, _, _, hall⟩
  rcases hall c hc with rfl | rfl | rfl
  · exact hac rfl
  · exact hbc rfl
  · rcases hall d hd with rfl | rfl | rfl
    · exact had rfl
    · exact hbd rfl
    · exact hcd rfl

private theorem c5_no_chord {V : Type} {G : SimpleGraph V} (hno4 : ¬ HasC4 G)
    {v0 v1 v2 v3 v4 : V}
    (hnodup : [v0, v1, v2, v3, v4].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0) :
    ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hno4 ⟨v0, v2, v3, v4, h02, h03, h04, h23, h24, h34, h, e23, e34, e40⟩
  · intro h; exact hno4 ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, e01, e12, e23, G.symm h⟩
  · intro h; exact hno4 ⟨v1, v3, v4, v0, h13, h14, ns h01, h34, ns h03, ns h04, h, e34, e40, e01⟩
  · intro h; exact hno4 ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, e12, e23, e34, G.symm h⟩
  · intro h; exact hno4 ⟨v2, v4, v0, v1, h24, ns h02, ns h12, ns h04, ns h14, h01, h, e40, e01, e12⟩

private theorem c5_with_ear_forces_C4_or_C8 {V : Type} {G : SimpleGraph V}
    (hcub : IsCubic G) (hedgeC5 : ∀ u v, G.Adj u v → EdgeOnC5 G u v)
    (hno4 : ¬ HasC4 G) (hno8 : ¬ HasC8 G)
    {v0 v1 v2 v3 v4 w0 w1 w2 : V}
    (hnodup : [v0, v1, v2, v3, v4].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hw0_ne1 : w0 ≠ v1) (hw0_ne4 : w0 ≠ v4) (ew0 : G.Adj v0 w0)
    (hnb0 : ∀ z, G.Adj v0 z → z = v1 ∨ z = v4 ∨ z = w0)
    (hw1_ne0 : w1 ≠ v0) (hw1_ne2 : w1 ≠ v2) (ew1 : G.Adj v1 w1)
    (hnb1 : ∀ z, G.Adj v1 z → z = v0 ∨ z = v2 ∨ z = w1)
    (hw2_ne1 : w2 ≠ v1) (hw2_ne3 : w2 ≠ v3) (ew2 : G.Adj v2 w2)
    (hnb2 : ∀ z, G.Adj v2 z → z = v1 ∨ z = v3 ∨ z = w2)
    (ew0w2 : G.Adj w0 w2) : False := by
  have hnc := c5_no_chord hno4 hnodup e01 e12 e23 e34 e40
  rcases hnc with ⟨nc02, nc03, nc13, nc14, nc24⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  have hw0_ne0 : w0 ≠ v0 := fun h => G.loopless v0 (h ▸ ew0)
  have hw0_ne2 : w0 ≠ v2 := fun h => nc02 (h ▸ ew0)
  have hw0_ne3 : w0 ≠ v3 := fun h => nc03 (h ▸ ew0)
  have hw1_ne1 : w1 ≠ v1 := fun h => G.loopless v1 (h ▸ ew1)
  have hw1_ne3 : w1 ≠ v3 := fun h => nc13 (h ▸ ew1)
  have hw1_ne4 : w1 ≠ v4 := fun h => nc14 (h ▸ ew1)
  have hw2_ne0 : w2 ≠ v0 := fun h => nc02 (G.symm (h ▸ ew2))
  have hw2_ne2 : w2 ≠ v2 := fun h => G.loopless v2 (h ▸ ew2)
  have hw2_ne4 : w2 ≠ v4 := fun h => nc24 (h ▸ ew2)
  have hw0_ne_w2 : w0 ≠ w2 := fun h => G.loopless w0 (h ▸ ew0w2)
  have hw0_ne_w1 : w0 ≠ w1 := by
    intro h; subst h
    exact hno4 ⟨v1, v2, w2, w0, h12, ns hw2_ne1, ns hw1_ne1, ns hw2_ne2, ns hw1_ne2,
      ns hw0_ne_w2, e12, ew2, G.symm ew0w2, G.symm ew1⟩
  have hw1_ne_w2 : w1 ≠ w2 := by
    intro h; subst h
    exact hno4 ⟨v0, v1, w1, w0, h01, ns hw1_ne0, ns hw0_ne0, ns hw1_ne1, ns hw0_ne1,
      ns hw0_ne_w1, e01, ew1, G.symm ew0w2, G.symm ew0⟩
  rcases hedgeC5 w1 v1 (G.symm ew1) with ⟨a, b, c, hnd, _, hv1a, hab, hbc, hcw1⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨_, hw1a, hw1b, hw1c⟩, ⟨hv1a_ne, hv1b_ne, hv1c_ne⟩, ⟨hab_ne, hac_ne⟩, hbc_ne, _⟩
  have ha_cases : a = v0 ∨ a = v2 := by
    rcases hnb1 a hv1a with ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr ha
    · exact absurd ha.symm hw1a
  rcases ha_cases with ha | ha
  · subst a
    have hb_cases : b = v4 ∨ b = w0 := by
      rcases hnb0 b hab with hb | hb | hb
      · exact absurd hb.symm hv1b_ne
      · exact Or.inl hb
      · exact Or.inr hb
    rcases hb_cases with hb | hb
    · subst b
      have hc_ne_v2 : c ≠ v2 := fun h => nc24 (G.symm (h ▸ hbc))
      have hc_ne_w0 : c ≠ w0 := by
        intro h; subst c
        exact hno4 ⟨v0, v1, w1, w0, h01, ns hw1_ne0, ns hw0_ne0, ns hw1_ne1, ns hw0_ne1,
          ns hw0_ne_w1, e01, ew1, G.symm hcw1, G.symm ew0⟩
      have hc_ne_w2 : c ≠ w2 := by
        intro h; subst c
        exact hno4 ⟨v2, v3, v4, w2, h23, h24, ns hw2_ne2, h34, ns hw2_ne3, ns hw2_ne4,
          e23, e34, hbc, G.symm ew2⟩
      apply hno8
      refine ⟨w1, v1, v2, w2, w0, v0, v4, c, ?_,
        G.symm ew1, e12, ew2, G.symm ew0w2, G.symm ew0, G.symm e40, hbc, hcw1⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hw1_ne1, hw1_ne2, hw1_ne_w2, ns hw0_ne_w1, hw1_ne0, hw1_ne4, hw1c⟩,
             ⟨h12, ns hw2_ne1, ns hw0_ne1, ns h01, h14, hv1c_ne⟩,
             ⟨ns hw2_ne2, ns hw0_ne2, ns h02, h24, ns hc_ne_v2⟩,
             ⟨ns hw0_ne_w2, hw2_ne0, hw2_ne4, ns hc_ne_w2⟩,
             ⟨hw0_ne0, hw0_ne4, ns hc_ne_w0⟩,
             ⟨h04, hac_ne⟩,
             hbc_ne, ⟨not_false, List.nodup_nil⟩⟩
    · subst b
      have hc_ne_v2 : c ≠ v2 := by
        intro h; subst c
        exact hno4 ⟨v0, v1, v2, w0, h01, h02, ns hw0_ne0, h12, ns hw0_ne1, ns hw0_ne2,
          e01, e12, G.symm hbc, G.symm ew0⟩
      have hc_ne_v3 : c ≠ v3 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h24 (ns hw0_ne2) (ns hw1_ne2) (ns hw0_ne4) (ns hw1_ne4) hw0_ne_w1
          (G.symm e23) e34 (G.symm hbc) hcw1
      have hc_ne_v4 : c ≠ v4 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub (ns h03) (ns hw0_ne3) (ns hw1_ne3) (ns hw0_ne0) (ns hw1_ne0) hw0_ne_w1
          (G.symm e34) e40 (G.symm hbc) hcw1
      apply hno8
      refine ⟨c, w1, v1, v2, v3, v4, v0, w0, ?_,
        hcw1, G.symm ew1, e12, e23, e34, e40, ew0, hbc⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨ns hw1c, ns hv1c_ne, hc_ne_v2, hc_ne_v3, hc_ne_v4, ns hac_ne, ns hbc_ne⟩,
             ⟨hw1_ne1, hw1_ne2, hw1_ne3, hw1_ne4, hw1_ne0, ns hw0_ne_w1⟩,
             ⟨h12, h13, h14, ns h01, ns hw0_ne1⟩,
             ⟨h23, h24, ns h02, ns hw0_ne2⟩,
             ⟨h34, ns h03, ns hw0_ne3⟩,
             ⟨ns h04, ns hw0_ne4⟩,
             ns hw0_ne0, ⟨not_false, List.nodup_nil⟩⟩
  · subst a
    have hb_cases : b = v3 ∨ b = w2 := by
      rcases hnb2 b hab with hb | hb | hb
      · exact absurd hb.symm hv1b_ne
      · exact Or.inl hb
      · exact Or.inr hb
    rcases hb_cases with hb | hb
    · subst b
      have hc_ne_v0 : c ≠ v0 := fun h => nc03 (G.symm (h ▸ hbc))
      have hc_ne_w2 : c ≠ w2 := by
        intro h; subst c
        exact hno4 ⟨v1, v2, w2, w1, h12, ns hw2_ne1, ns hw1_ne1, ns hw2_ne2, ns hw1_ne2,
          ns hw1_ne_w2, e12, ew2, hcw1, G.symm ew1⟩
      have hc_ne_w0 : c ≠ w0 := by
        intro h; subst c
        exact hno4 ⟨v0, v4, v3, w0, h04, h03, ns hw0_ne0, ns h34, ns hw0_ne4, ns hw0_ne3,
          G.symm e40, G.symm e34, hbc, G.symm ew0⟩
      apply hno8
      refine ⟨w1, v1, v0, w0, w2, v2, v3, c, ?_,
        G.symm ew1, G.symm e01, ew0, ew0w2, G.symm ew2, e23, hbc, hcw1⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hw1_ne1, hw1_ne0, ns hw0_ne_w1, hw1_ne_w2, hw1_ne2, hw1_ne3, hw1c⟩,
             ⟨ns h01, ns hw0_ne1, ns hw2_ne1, h12, h13, hv1c_ne⟩,
             ⟨ns hw0_ne0, ns hw2_ne0, h02, h03, ns hc_ne_v0⟩,
             ⟨hw0_ne_w2, hw0_ne2, hw0_ne3, ns hc_ne_w0⟩,
             ⟨hw2_ne2, hw2_ne3, ns hc_ne_w2⟩,
             ⟨h23, hac_ne⟩,
             hbc_ne, ⟨not_false, List.nodup_nil⟩⟩
    · subst b
      have hc_ne_v0 : c ≠ v0 := by
        intro h; subst c
        exact hno4 ⟨v0, v1, v2, w2, h01, h02, ns hw2_ne0, h12, ns hw2_ne1, ns hw2_ne2,
          e01, e12, ew2, hbc⟩
      have hc_ne_v4 : c ≠ v4 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub (ns h03) (ns hw2_ne3) (ns hw1_ne3) (ns hw2_ne0) (ns hw1_ne0) (ns hw1_ne_w2)
          (G.symm e34) e40 (G.symm hbc) hcw1
      have hc_ne_v3 : c ≠ v3 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h24 (ns hw2_ne2) (ns hw1_ne2) (ns hw2_ne4) (ns hw1_ne4) (ns hw1_ne_w2)
          (G.symm e23) e34 (G.symm hbc) hcw1
      apply hno8
      refine ⟨c, w1, v1, v0, v4, v3, v2, w2, ?_,
        hcw1, G.symm ew1, G.symm e01, G.symm e40, G.symm e34, G.symm e23, ew2, hbc⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨ns hw1c, ns hv1c_ne, hc_ne_v0, hc_ne_v4, hc_ne_v3, ns hac_ne, ns hbc_ne⟩,
             ⟨hw1_ne1, hw1_ne0, hw1_ne4, hw1_ne3, hw1_ne2, hw1_ne_w2⟩,
             ⟨ns h01, h14, h13, h12, ns hw2_ne1⟩,
             ⟨h04, h03, h02, ns hw2_ne0⟩,
             ⟨ns h34, ns h24, ns hw2_ne4⟩,
             ⟨ns h23, ns hw2_ne3⟩,
             ns hw2_ne2, ⟨not_false, List.nodup_nil⟩⟩

-- ============================================================================
-- MAIN THEOREM H1a (Direction 1: Odd-Cycle-Plus-One Base Case k = 2)
-- ============================================================================
theorem cubic_every_edge_on_C5_has_C4_or_C8 {V : Type} (G : SimpleGraph V)
    (hcub : IsCubic G)
    (hedgeC5 : ∀ u v, G.Adj u v → EdgeOnC5 G u v)
    (hnonempty : ∃ u v, G.Adj u v) :
    HasC4 G ∨ HasC8 G := by
  apply Classical.byContradiction
  intro hnone
  have hno4 : ¬ HasC4 G := fun h => hnone (Or.inl h)
  have hno8 : ¬ HasC8 G := fun h => hnone (Or.inr h)
  rcases hnonempty with ⟨u0, u1, hu01⟩
  rcases hedgeC5 u0 u1 hu01 with ⟨v2, v3, v4, hnodup, e01, e12, e23, e34, e40⟩
  have hnc := c5_no_chord hno4 hnodup e01 e12 e23 e34 e40
  rcases hnc with ⟨nc02, nc03, nc13, nc14, nc24⟩
  have hnd_copy := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_copy
  rcases hnd_copy with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  rcases cubic_third_nb hcub h14 e01 (G.symm e40) with ⟨w0, hw0_1, hw0_4, ew0, hnb0⟩
  rcases cubic_third_nb hcub h02 (G.symm e01) e12 with ⟨w1, hw1_0, hw1_2, ew1, hnb1⟩
  rcases cubic_third_nb hcub h13 (G.symm e12) e23 with ⟨w2, hw2_1, hw2_3, ew2, hnb2⟩
  rcases cubic_third_nb hcub h24 (G.symm e23) e34 with ⟨w3, hw3_2, hw3_4, ew3, hnb3⟩
  rcases cubic_third_nb hcub (ns h03) (G.symm e34) e40 with ⟨w4, hw4_3, hw4_0, ew4, hnb4⟩
  rcases hedgeC5 w0 u0 (G.symm ew0) with ⟨a, b, c, hnd', _, hu0a, hab, hbc, hcw0⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  rcases hnd' with ⟨⟨hw0_u0, hw0a, hw0b, hw0c⟩, ⟨hu0a_ne, hu0b_ne, hu0c_ne⟩, ⟨hab_ne, hac_ne⟩, hbc_ne, _⟩
  have hw0_ne2 : w0 ≠ v2 := fun h => nc02 (h ▸ ew0)
  have hw0_ne3 : w0 ≠ v3 := fun h => nc03 (h ▸ ew0)
  have hw1_ne1 : w1 ≠ u1 := fun h => G.loopless u1 (h ▸ ew1)
  have hw1_ne3 : w1 ≠ v3 := fun h => nc13 (h ▸ ew1)
  have hw1_ne4 : w1 ≠ v4 := fun h => nc14 (h ▸ ew1)
  have hw4_ne4 : w4 ≠ v4 := fun h => G.loopless v4 (h ▸ ew4)
  have hw4_ne1 : w4 ≠ u1 := fun h => nc14 (G.symm (h ▸ ew4))
  have hw4_ne2 : w4 ≠ v2 := fun h => nc24 (G.symm (h ▸ ew4))
  have ha_cases : a = u1 ∨ a = v4 := by
    rcases hnb0 a hu0a with ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr ha
    · exact absurd ha.symm hw0a
  rcases ha_cases with ha | ha
  · subst a
    have hb_cases : b = v2 ∨ b = w1 := by
      rcases hnb1 b hab with hb | hb | hb
      · exact absurd hb.symm hu0b_ne
      · exact Or.inl hb
      · exact Or.inr hb
    rcases hb_cases with hb | hb
    · subst b
      have hc_cases : c = v3 ∨ c = w2 := by
        rcases hnb2 c hbc with hc | hc | hc
        · exact absurd hc.symm hac_ne
        · exact Or.inl hc
        · exact Or.inr hc
      rcases hc_cases with hc | hc
      · subst c
        exact hno4 ⟨u0, v4, v3, w0, h04, h03, ns hw0_u0, ns h34, ns hw0_4, ns hw0_ne3,
          G.symm e40, G.symm e34, hcw0, G.symm ew0⟩
      · subst c
        exact c5_with_ear_forces_C4_or_C8 hcub hedgeC5 hno4 hno8 hnodup
          e01 e12 e23 e34 e40 hw0_1 hw0_4 ew0 hnb0 hw1_0 hw1_2 ew1 hnb1 hw2_1 hw2_3 ew2 hnb2 (G.symm hcw0)
    · subst b
      have hc_ne_v2 : c ≠ v2 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h13 (ns hw1_ne1) (ns hw0_1) (ns hw1_ne3) (ns hw0_ne3) (ns hw0b)
          (G.symm e12) e23 (G.symm hbc) hcw0
      have hc_ne_v3 : c ≠ v3 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h24 (ns hw1_2) (ns hw0_ne2) (ns hw1_ne4) (ns hw0_4) (ns hw0b)
          (G.symm e23) e34 (G.symm hbc) hcw0
      have hc_ne_v4 : c ≠ v4 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub (ns h03) (ns hw1_ne3) (ns hw0_ne3) (ns hw1_0) (ns hw0_u0) (ns hw0b)
          (G.symm e34) e40 (G.symm hbc) hcw0
      apply hno8
      refine ⟨u0, v4, v3, v2, u1, w1, c, w0, ?_,
        G.symm e40, G.symm e34, G.symm e23, G.symm e12, ew1, hbc, hcw0, G.symm ew0⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨h04, h03, h02, h01, ns hw1_0, hu0c_ne, ns hw0_u0⟩,
             ⟨ns h34, ns h24, ns h14, ns hw1_ne4, ns hc_ne_v4, ns hw0_4⟩,
             ⟨ns h23, ns h13, ns hw1_ne3, ns hc_ne_v3, ns hw0_ne3⟩,
             ⟨ns h12, ns hw1_2, ns hc_ne_v2, ns hw0_ne2⟩,
             ⟨ns hw1_ne1, hac_ne, ns hw0_1⟩,
             ⟨hbc_ne, ns hw0b⟩,
             ns hw0c, ⟨not_false, List.nodup_nil⟩⟩
  · subst a
    have hb_cases : b = v3 ∨ b = w4 := by
      rcases hnb4 b hab with hb | hb | hb
      · exact Or.inl hb
      · exact absurd hb.symm hu0b_ne
      · exact Or.inr hb
    rcases hb_cases with hb | hb
    · subst b
      have hc_cases : c = v2 ∨ c = w3 := by
        rcases hnb3 c hbc with hc | hc | hc
        · exact Or.inl hc
        · exact absurd hc.symm hac_ne
        · exact Or.inr hc
      rcases hc_cases with hc | hc
      · subst c
        exact hno4 ⟨u0, u1, v2, w0, h01, h02, ns hw0_u0, h12, ns hw0_1, ns hw0_ne2,
          e01, e12, hcw0, G.symm ew0⟩
      · subst c
        have hnd_rev : [u0, v4, v3, v2, u1].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨⟨h04, h03, h02, h01⟩, ⟨ns h34, ns h24, ns h14⟩, ⟨ns h23, ns h13⟩, ns h12, ⟨not_false, List.nodup_nil⟩⟩
        have hnb0' : ∀ z, G.Adj u0 z → z = v4 ∨ z = u1 ∨ z = w0 := fun z hz => by
          rcases hnb0 z hz with rfl | rfl | rfl <;> simp
        have hnb4' : ∀ z, G.Adj v4 z → z = u0 ∨ z = v3 ∨ z = w4 := fun z hz => by
          rcases hnb4 z hz with rfl | rfl | rfl <;> simp
        have hnb3' : ∀ z, G.Adj v3 z → z = v4 ∨ z = v2 ∨ z = w3 := fun z hz => by
          rcases hnb3 z hz with rfl | rfl | rfl <;> simp
        exact c5_with_ear_forces_C4_or_C8 hcub hedgeC5 hno4 hno8 hnd_rev
          (G.symm e40) (G.symm e34) (G.symm e23) (G.symm e12) (G.symm e01)
          hw0_4 hw0_1 ew0 hnb0' hw4_0 hw4_3 ew4 hnb4' hw3_4 hw3_2 ew3 hnb3' (G.symm hcw0)
    · subst b
      have hc_ne_v3 : c ≠ v3 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h24 (ns hw4_ne2) (ns hw0_ne2) (ns hw4_ne4) (ns hw0_4) (ns hw0b)
          (G.symm e23) e34 (G.symm hbc) hcw0
      have hc_ne_v2 : c ≠ v2 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h13 (ns hw4_ne1) (ns hw0_1) (ns hw4_3) (ns hw0_ne3) (ns hw0b)
          (G.symm e12) e23 (G.symm hbc) hcw0
      have hc_ne_u1 : c ≠ u1 := by
        intro h; subst c
        exact cubic_no_four_nbs hcub h02 (ns hw4_0) (ns hw0_u0) (ns hw4_ne2) (ns hw0_ne2) (ns hw0b)
          (G.symm e01) e12 (G.symm hbc) hcw0
      apply hno8
      refine ⟨u0, u1, v2, v3, v4, w4, c, w0, ?_,
        e01, e12, e23, e34, ew4, hbc, hcw0, G.symm ew0⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨h01, h02, h03, h04, ns hw4_0, hu0c_ne, ns hw0_u0⟩,
             ⟨h12, h13, h14, ns hw4_ne1, ns hc_ne_u1, ns hw0_1⟩,
             ⟨h23, h24, ns hw4_ne2, ns hc_ne_v2, ns hw0_ne2⟩,
             ⟨h34, ns hw4_3, ns hc_ne_v3, ns hw0_ne3⟩,
             ⟨ns hw4_ne4, hac_ne, ns hw0_4⟩,
             ⟨hbc_ne, ns hw0b⟩,
             ns hw0c, ⟨not_false, List.nodup_nil⟩⟩

#print axioms cubic_every_edge_on_C5_has_C4_or_C8

end AgentOddCyclePlusOneH1a
