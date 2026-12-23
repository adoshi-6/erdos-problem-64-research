/-
  OddCyclePlusOneH1aPlus.lean (Sprint Day 2 — H1a+: Triangles + Pentagons)
  =======================================================================
  Kernel-verified, non-asymptotic theorem for ALL cubic graphs (finite or infinite):

    Theorem (cubic_every_edge_on_C3_or_C5_has_C4_or_C8):
      Let G be any simple graph with at least one edge such that:
        (1) every vertex has degree exactly 3, and
        (2) every edge of G lies on a simple 3-cycle (C_3) OR a simple 5-cycle (C_5).
      Then G contains either a simple 4-cycle (C_4) or a simple 8-cycle (C_8).

  Why this matters:
    By Ducoffe-Dumitru (arXiv:2609.28594, Lemma 2.1), every edge of a minimal
    delta >= 3 counterexample to Erdos-Gyarfas lies on a (2^k + 1)-cycle for some k >= 1
    (including k = 1, i.e., triangles C_3). Our Phase 8 theorem H1a ruled out the k = 2
    case (C_5 only); this theorem rules out the full {k = 1, k = 2} regime (C_3 U C_5)
    for all cubic graphs.

  Proof strategy:
    1. If G has no triangle, every edge lies on a C_5, so H1a applies directly.
    2. Otherwise G has a triangle (u1, u2, u3). Assuming ¬HasC4 G and ¬HasC8 G:
       - The three external spoke neighbors v1, v2, v3 are pairwise distinct,
         disjoint from {u1, u2, u3}, and pairwise nonadjacent (else C_4).
       - No spoke edge u_i v_i can lie on a C_3 (else C_4), so each spoke lies on a C_5,
         which forces v_i to share a common neighbor w_{ij} with some v_j (j != i).
       - By pigeonhole on {1, 2, 3}, some v_b (WLOG v_2) has a common neighbor w12 with v1
         and a common neighbor w23 with v3.
       - If w12 != w23, then (u1, v1, w12, v2, w23, v3, u3, u2) is a simple C_8!
       - Hence w12 = w23 = w, so N(w) = {v1, v2, v3}.
       - Let x1 be the third neighbor of v1 (distinct from u1, w). Edge v1 x1 cannot lie
         on a C_3 (since u1, w are full), so it lies on a C_5.
       - Every valid C_5 through v1 x1 either creates a C_4 (v1, w, v_j, x1) or forces
         an edge x1 x_j where x_j is the third neighbor of v_j (j in {2, 3}), which
         immediately yields the simple C_8 (u1, v1, x1, x_j, v_j, w, v_k, u_k)!

  Imports AgentOddCyclePlusOneH1a (already kernel-verified in Phase 8) or stands alone.
  Zero Mathlib imports, 0 sorry, pure standard axioms.
-/

import OddCyclePlusOneH1a

namespace SprintOddCyclePlusOneH1aPlus

open AgentOddCyclePlusOneH1a

def EdgeOnC3 {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u

def HasC3 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ u v : V, EdgeOnC3 G u v

private theorem ns {α : Type} {x y : α} (h : x ≠ y) : y ≠ x := fun e => h e.symm

private theorem cubic_third {V : Type} {G : SimpleGraph V} (hcub : IsCubic G)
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

/-- Helper: in a C4-free cubic graph, a triangle (u1, u2, u3) with external neighbors (v1, v2, v3)
    has v1, v2, v3 distinct from each other and from u1, u2, u3, and pairwise nonadjacent;
    moreover if spoke u1 v1 lies on C3 or C5, then v1 shares a common neighbor with v2 or v3. -/
private theorem spoke_common_nb {V : Type} {G : SimpleGraph V}
    (hno4 : ¬ HasC4 G)
    (hcov : ∀ u v : V, G.Adj u v → EdgeOnC3 G u v ∨ EdgeOnC5 G u v)
    {u1 u2 u3 v1 v2 v3 : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (e12 : G.Adj u1 u2) (e23 : G.Adj u2 u3) (e31 : G.Adj u3 u1)
    (hv1_ne2 : v1 ≠ u2) (hv1_ne3 : v1 ≠ u3) (ev1 : G.Adj u1 v1)
    (hall1 : ∀ z, G.Adj u1 z → z = u2 ∨ z = u3 ∨ z = v1)
    (hall2 : ∀ z, G.Adj u2 z → z = u1 ∨ z = u3 ∨ z = v2)
    (hall3 : ∀ z, G.Adj u3 z → z = u1 ∨ z = u2 ∨ z = v3)
    (hnev12 : ¬ G.Adj v1 v2) (hnev13 : ¬ G.Adj v1 v3) :
    (∃ w : V, G.Adj v1 w ∧ G.Adj w v2) ∨ (∃ w : V, G.Adj v1 w ∧ G.Adj w v3) := by
  have hv1_ne1 : v1 ≠ u1 := fun h => G.loopless u1 (h ▸ ev1)
  rcases hcov u1 v1 ev1 with ⟨w, _, hwu1, hwv1, _, e_v1w, e_wu1⟩ | ⟨c, d, e, hnodup, _, e_v1c, e_cd, e_de, e_eu1⟩
  · -- Edge u1 v1 cannot lie on C3
    exfalso
    rcases hall1 w (G.symm e_wu1) with hw | hw | hw
    · subst hw
      exact hno4 ⟨u1, v1, w, u3, ns hv1_ne1, h12, h13, hv1_ne2, hv1_ne3, h23,
        ev1, e_v1w, e23, e31⟩
    · subst hw
      exact hno4 ⟨u1, v1, w, u2, ns hv1_ne1, h13, h12, hv1_ne3, hv1_ne2, ns h23,
        ev1, e_v1w, G.symm e23, G.symm e12⟩
    · exact hwv1 hw.symm
  · -- C5: u1 - v1 - c - d - e - u1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    rcases hnodup with ⟨⟨_, hu1c, hu1d, hu1e⟩, ⟨hv1c, hv1d, hv1e⟩, ⟨hcd, hce⟩, hde, _⟩
    rcases hall1 e (G.symm e_eu1) with he | he | he
    · -- e = u2, so d is adjacent to u2 and d != u1
      subst he
      rcases hall2 d (G.symm e_de) with hd | hd | hd
      · exact absurd hd.symm hu1d
      · -- d = u3, so c is adjacent to u3 and c != u2, c != u1
        subst hd
        rcases hall3 c (G.symm e_cd) with hc | hc | hc
        · exact absurd hc.symm hu1c
        · exact absurd hc hce
        · exact absurd (hc ▸ e_v1c) hnev13
      · -- d = v2, so c is common neighbor of v1 and v2!
        exact Or.inl ⟨c, e_v1c, hd ▸ e_cd⟩
    · -- e = u3, symmetric!
      subst he
      rcases hall3 d (G.symm e_de) with hd | hd | hd
      · exact absurd hd.symm hu1d
      · subst hd
        rcases hall2 c (G.symm e_cd) with hc | hc | hc
        · exact absurd hc.symm hu1c
        · exact absurd hc hce
        · exact absurd (hc ▸ e_v1c) hnev12
      · exact Or.inr ⟨c, e_v1c, hd ▸ e_cd⟩
    · exact absurd he.symm hv1e

/-- Core triangle-elimination lemma: in a cubic {C4, C8}-free graph where every edge lies on
    C3 or C5, no triangle can exist. -/
private theorem no_C3_of_C3_or_C5 {V : Type} {G : SimpleGraph V}
    (hcub : IsCubic G) (hno4 : ¬ HasC4 G) (hno8 : ¬ HasC8 G)
    (hcov : ∀ u v : V, G.Adj u v → EdgeOnC3 G u v ∨ EdgeOnC5 G u v)
    (hC3 : HasC3 G) : False := by
  rcases hC3 with ⟨u1, u2, u3, h12, h13, h23, e12, e23, e31⟩
  rcases cubic_third hcub h23 e12 (G.symm e31) with ⟨v1, hv1_ne2, hv1_ne3, ev1, hall1⟩
  rcases cubic_third hcub h13 (G.symm e12) e23 with ⟨v2, hv2_ne1, hv2_ne3, ev2, hall2⟩
  rcases cubic_third hcub h12 e31 (G.symm e23) with ⟨v3, hv3_ne1, hv3_ne2, ev3, hall3⟩
  have hv1_ne1 : v1 ≠ u1 := fun h => G.loopless u1 (h ▸ ev1)
  have hv2_ne2 : v2 ≠ u2 := fun h => G.loopless u2 (h ▸ ev2)
  have hv3_ne3 : v3 ≠ u3 := fun h => G.loopless u3 (h ▸ ev3)
  -- v1, v2, v3 are pairwise distinct (else C4)
  have hv12 : v1 ≠ v2 := by
    rintro rfl
    exact hno4 ⟨u1, v1, u2, u3, ns hv1_ne1, h12, h13, hv1_ne2, hv1_ne3, h23,
      ev1, G.symm ev2, e23, e31⟩
  have hv13 : v1 ≠ v3 := by
    rintro rfl
    exact hno4 ⟨u1, v1, u3, u2, ns hv1_ne1, h13, h12, hv1_ne3, hv1_ne2, ns h23,
      ev1, G.symm ev3, G.symm e23, G.symm e12⟩
  have hv23 : v2 ≠ v3 := by
    rintro rfl
    exact hno4 ⟨u2, v2, u3, u1, ns hv2_ne2, h23, ns h12, hv2_ne3, hv2_ne1, ns h13,
      ev2, G.symm ev3, e31, e12⟩
  -- v1, v2, v3 are pairwise nonadjacent (else C4)
  have hnev12 : ¬ G.Adj v1 v2 := fun h =>
    hno4 ⟨u1, v1, v2, u2, ns hv1_ne1, ns hv2_ne1, h12, hv12, hv1_ne2, hv2_ne2,
      ev1, h, G.symm ev2, G.symm e12⟩
  have hnev13 : ¬ G.Adj v1 v3 := fun h =>
    hno4 ⟨u1, v1, v3, u3, ns hv1_ne1, ns hv3_ne1, h13, hv13, hv1_ne3, hv3_ne3,
      ev1, h, G.symm ev3, e31⟩
  have hnev23 : ¬ G.Adj v2 v3 := fun h =>
    hno4 ⟨u2, v2, v3, u3, ns hv2_ne2, ns hv3_ne2, h23, hv23, hv2_ne3, hv3_ne3,
      ev2, h, G.symm ev3, G.symm e23⟩
  -- Helper: any vertex w adjacent to two distinct v_a, v_b is disjoint from {u1,u2,u3,v1,v2,v3}
  have w_fresh : ∀ w : V,
      ((G.Adj v1 w ∧ G.Adj w v2) ∨ (G.Adj v1 w ∧ G.Adj w v3) ∨ (G.Adj v2 w ∧ G.Adj w v3)) →
      w ≠ u1 ∧ w ≠ u2 ∧ w ≠ u3 ∧ w ≠ v1 ∧ w ≠ v2 ∧ w ≠ v3 := by
    intro w hw
    have nu1 : w ≠ u1 := by
      rintro rfl
      rcases hw with ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩
      · rcases hall1 v2 h2 with rfl | rfl | rfl
        · exact hv2_ne2 rfl
        · exact hv2_ne3 rfl
        · exact hv12 rfl
      · rcases hall1 v3 h3 with rfl | rfl | rfl
        · exact hv3_ne2 rfl
        · exact hv3_ne3 rfl
        · exact hv13 rfl
      · rcases hall1 v2 (G.symm h2) with rfl | rfl | rfl
        · exact hv2_ne2 rfl
        · exact hv2_ne3 rfl
        · exact hv12 rfl
    have nu2 : w ≠ u2 := by
      rintro rfl
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
      · rcases hall2 v1 (G.symm h1) with rfl | rfl | rfl
        · exact hv1_ne1 rfl
        · exact hv1_ne3 rfl
        · exact hv12 rfl
      · rcases hall2 v1 (G.symm h1) with rfl | rfl | rfl
        · exact hv1_ne1 rfl
        · exact hv1_ne3 rfl
        · exact hv12 rfl
      · rcases hall2 v3 h3 with rfl | rfl | rfl
        · exact hv3_ne1 rfl
        · exact hv3_ne3 rfl
        · exact hv23 rfl
    have nu3 : w ≠ u3 := by
      rintro rfl
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases hall3 v1 (G.symm h1) with rfl | rfl | rfl
        · exact hv1_ne1 rfl
        · exact hv1_ne2 rfl
        · exact hv13 rfl
      · rcases hall3 v1 (G.symm h1) with rfl | rfl | rfl
        · exact hv1_ne1 rfl
        · exact hv1_ne2 rfl
        · exact hv13 rfl
      · rcases hall3 v2 (G.symm h2) with rfl | rfl | rfl
        · exact hv2_ne1 rfl
        · exact hv2_ne2 rfl
        · exact hv23 rfl
    have nv1 : w ≠ v1 := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.loopless w h1
      · exact G.loopless w h1
      · exact hnev12 (G.symm h1)
    have nv2 : w ≠ v2 := by
      intro h; subst h
      rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.loopless w h2
      · exact hnev12 h1
      · exact G.loopless w h1
    have nv3 : w ≠ v3 := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hnev13 h1
      · exact G.loopless w h2
      · exact G.loopless w h2
    exact ⟨nu1, nu2, nu3, nv1, nv2, nv3⟩
  -- Core subcase: given a hub vertex w adjacent to v1, v2, v3, derive False via spoke v1 x1!
  have hub_contradiction : ∀ w : V,
      G.Adj w v1 → G.Adj w v2 → G.Adj w v3 → False := by
    intro w ew1 ew2 ew3
    rcases w_fresh w (Or.inl ⟨G.symm ew1, ew2⟩) with ⟨hwu1, hwu2, hwu3, hwv1, hwv2, hwv3⟩
    rcases cubic_third hcub hv12 ew1 ew2 with ⟨w3, _, _, ew3', hallw'⟩
    have hallw : ∀ z, G.Adj w z → z = v1 ∨ z = v2 ∨ z = v3 := by
      rcases hallw' v3 ew3 with rfl | rfl | rfl
      · exact absurd rfl (ns hv13)
      · exact absurd rfl (ns hv23)
      · exact hallw'
    rcases cubic_third hcub (ns hwu1) (G.symm ev1) (G.symm ew1) with ⟨x1, hx1u1, hx1w, ev1x1, hallv1⟩
    have hx1_ne_v1 : x1 ≠ v1 := fun h => G.loopless v1 (h ▸ ev1x1)
    -- x1 != u2, u3, v2, v3
    have hx1u2 : x1 ≠ u2 := by
      rintro rfl
      rcases hall2 v1 (G.symm ev1x1) with rfl | rfl | rfl
      · exact hv1_ne1 rfl
      · exact hv1_ne3 rfl
      · exact hv12 rfl
    have hx1u3 : x1 ≠ u3 := by
      rintro rfl
      rcases hall3 v1 (G.symm ev1x1) with rfl | rfl | rfl
      · exact hv1_ne1 rfl
      · exact hv1_ne2 rfl
      · exact hv13 rfl
    have hx1v2 : x1 ≠ v2 := fun h => hnev12 (h ▸ ev1x1)
    have hx1v3 : x1 ≠ v3 := fun h => hnev13 (h ▸ ev1x1)
    -- Edge v1 x1 lies on C3 or C5
    rcases hcov v1 x1 ev1x1 with ⟨q, _, hqv1, hqx1, _, ex1q, eqv1⟩ | ⟨c, d, e, hnodup, _, ex1c, ecd, ede, eev1⟩
    · -- C3 impossible since u1 and w are full
      rcases hallv1 q (G.symm eqv1) with rfl | rfl | rfl
      · rcases hall1 x1 (G.symm ex1q) with rfl | rfl | rfl
        · exact hx1u2 rfl
        · exact hx1u3 rfl
        · exact hx1_ne_v1 rfl
      · rcases hallw x1 (G.symm ex1q) with rfl | rfl | rfl
        · exact hx1_ne_v1 rfl
        · exact hx1v2 rfl
        · exact hx1v3 rfl
      · exact hqx1 rfl
    · -- C5: v1 - x1 - c - d - e - v1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      rcases hnodup with ⟨⟨_, hv1c, hv1d, hv1e⟩, ⟨hx1c, hx1d, hx1e⟩, ⟨hcd, hce⟩, hde, _⟩
      rcases hallv1 e (G.symm eev1) with he | he | he
      · -- e = u1 => d in {u2, u3}
        subst he
        rcases hall1 d (G.symm ede) with hd | hd | hd
        · -- d = u2 => c in {u3, v2}
          subst hd
          rcases hall2 c (G.symm ecd) with hc | hc | hc
          · exact hce hc
          · subst hc
            rcases hall3 x1 (G.symm ex1c) with hx | hx | hx
            · exact hx1u1 hx
            · exact hx1u2 hx
            · exact hx1v3 hx
          · -- c = v2 => C4 (v1, w, v2, x1)
            exact hno4 ⟨v1, w, v2, x1, ns hwv1, hv12, ns hx1_ne_v1, hwv2, ns hx1w, ns hx1v2,
              G.symm ew1, ew2, G.symm (hc ▸ ex1c), G.symm ev1x1⟩
        · -- d = u3 => c in {u2, v3}
          subst hd
          rcases hall3 c (G.symm ecd) with hc | hc | hc
          · exact hce hc
          · subst hc
            rcases hall2 x1 (G.symm ex1c) with hx | hx | hx
            · exact hx1u1 hx
            · exact hx1u3 hx
            · exact hx1v2 hx
          · -- c = v3 => C4 (v1, w, v3, x1)
            exact hno4 ⟨v1, w, v3, x1, ns hwv1, hv13, ns hx1_ne_v1, hwv3, ns hx1w, ns hx1v3,
              G.symm ew1, ew3, G.symm (hc ▸ ex1c), G.symm ev1x1⟩
        · exact hv1d hd.symm
      · -- e = w => d in {v2, v3}
        rcases hallw d (G.symm (he ▸ ede)) with hd | hd | hd
        · exact hv1d hd.symm
        · -- d = v2, c adjacent to x1 and v2, c != w, c != v1, c != x1
          have ecv2 : G.Adj c v2 := hd ▸ ecd
          have hcv2 : c ≠ v2 := hd ▸ hcd
          have hcw : c ≠ w := he ▸ hce
          have hcu1 : c ≠ u1 := by
            intro h; subst h
            rcases hall1 v2 ecv2 with h' | h' | h'
            · exact hv2_ne2 h'
            · exact hv2_ne3 h'
            · exact hv12 h'.symm
          have hcu2 : c ≠ u2 := by
            intro h; subst h
            rcases hall2 x1 (G.symm ex1c) with h' | h' | h'
            · exact hx1u1 h'
            · exact hx1u3 h'
            · exact hx1v2 h'
          have hcu3 : c ≠ u3 := by
            intro h; subst h
            rcases hall3 v2 ecv2 with h' | h' | h'
            · exact hv2_ne1 h'
            · exact hv2_ne2 h'
            · exact hv23 h'
          have hcv3 : c ≠ v3 := fun h => hnev23 (G.symm (h ▸ ecv2))
          -- Simple C8: (u1, v1, x1, c, v2, w, v3, u3)
          exact hno8 ⟨u1, v1, x1, c, v2, w, v3, u3,
            by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
               exact ⟨⟨ns hv1_ne1, ns hx1u1, ns hcu1, ns hv2_ne1, ns hwu1, ns hv3_ne1, h13⟩,
                 ⟨ns hx1_ne_v1, hv1c, hv12, ns hwv1, hv13, hv1_ne3⟩,
                 ⟨hx1c, hx1v2, hx1w, hx1v3, hx1u3⟩,
                 ⟨hcv2, hcw, hcv3, hcu3⟩,
                 ⟨ns hwv2, hv23, hv2_ne3⟩,
                 ⟨hwv3, hwu3⟩,
                 hv3_ne3, ⟨not_false, List.nodup_nil⟩⟩,
            ev1, ev1x1, ex1c, ecv2, G.symm ew2, ew3, G.symm ev3, e31⟩
        · -- d = v3, symmetric! Simple C8: (u1, v1, x1, c, v3, w, v2, u2)
          have ecv3 : G.Adj c v3 := hd ▸ ecd
          have hcv3 : c ≠ v3 := hd ▸ hcd
          have hcw : c ≠ w := he ▸ hce
          have hcu1 : c ≠ u1 := by
            intro h; subst h
            rcases hall1 v3 ecv3 with h' | h' | h'
            · exact hv3_ne2 h'
            · exact hv3_ne3 h'
            · exact hv13 h'.symm
          have hcu2 : c ≠ u2 := by
            intro h; subst h
            rcases hall2 v3 ecv3 with h' | h' | h'
            · exact hv3_ne1 h'
            · exact hv3_ne3 h'
            · exact hv23 h'.symm
          have hcu3 : c ≠ u3 := by
            intro h; subst h
            rcases hall3 x1 (G.symm ex1c) with h' | h' | h'
            · exact hx1u1 h'
            · exact hx1u2 h'
            · exact hx1v3 h'
          have hcv2 : c ≠ v2 := fun h => hnev23 (h ▸ ecv3)
          exact hno8 ⟨u1, v1, x1, c, v3, w, v2, u2,
            by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
               exact ⟨⟨ns hv1_ne1, ns hx1u1, ns hcu1, ns hv3_ne1, ns hwu1, ns hv2_ne1, h12⟩,
                 ⟨ns hx1_ne_v1, hv1c, hv13, ns hwv1, hv12, hv1_ne2⟩,
                 ⟨hx1c, hx1v3, hx1w, hx1v2, hx1u2⟩,
                 ⟨hcv3, hcw, hcv2, hcu2⟩,
                 ⟨ns hwv3, ns hv23, hv3_ne2⟩,
                 ⟨hwv2, hwu2⟩,
                 hv2_ne2, ⟨not_false, List.nodup_nil⟩⟩,
            ev1, ev1x1, ex1c, ecv3, G.symm ew3, ew2, G.symm ev2, G.symm e12⟩
      · exact hx1e he.symm
  -- Now apply spoke_common_nb to all 3 spokes!
  have hs1 := spoke_common_nb hno4 hcov h12 h13 h23 e12 e23 e31
    hv1_ne2 hv1_ne3 ev1 hall1 hall2 hall3 hnev12 hnev13
  have hs3 := spoke_common_nb hno4 hcov (ns h13) (ns h23) h12 e31 e12 e23
    hv3_ne1 hv3_ne2 ev3 (fun z hz => by rcases hall3 z hz with rfl | rfl | rfl <;> simp)
    (fun z hz => by rcases hall1 z hz with rfl | rfl | rfl <;> simp)
    (fun z hz => by rcases hall2 z hz with rfl | rfl | rfl <;> simp)
    (fun h => hnev13 (G.symm h)) (fun h => hnev23 (G.symm h))
  -- Combine hs1 (v1~v2 or v1~v3) and hs3 (v3~v1 or v3~v2)
  rcases hs1 with ⟨w12, ew12_1, ew12_2⟩ | ⟨w13, ew13_1, ew13_3⟩
  · rcases hs3 with ⟨w31, ew31_3, ew31_1⟩ | ⟨w32, ew32_3, ew32_2⟩
    · -- v1 has w12 to v2 and w31 to v3
      by_cases heq : w12 = w31
      · subst heq; exact hub_contradiction w12 (G.symm ew12_1) ew12_2 (G.symm ew31_3)
      · rcases w_fresh w12 (Or.inl ⟨ew12_1, ew12_2⟩) with ⟨h1u1, h1u2, h1u3, h1v1, h1v2, h1v3⟩
        rcases w_fresh w31 (Or.inr (Or.inl ⟨G.symm ew31_1, G.symm ew31_3⟩)) with ⟨h2u1, h2u2, h2u3, h2v1, h2v2, h2v3⟩
        -- Simple C8: (u2, v2, w12, v1, w31, v3, u3, u1)
        exact hno8 ⟨u2, v2, w12, v1, w31, v3, u3, u1,
          by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
             exact ⟨⟨ns hv2_ne2, ns h1u2, ns hv1_ne2, ns h2u2, ns hv3_ne2, h23, ns h12⟩,
               ⟨ns h1v2, ns hv12, ns h2v2, hv23, hv2_ne3, hv2_ne1⟩,
               ⟨h1v1, heq, h1v3, h1u3, h1u1⟩,
               ⟨ns h2v1, hv13, hv1_ne3, hv1_ne1⟩,
               ⟨h2v3, h2u3, h2u1⟩,
               ⟨hv3_ne3, hv3_ne1⟩,
               ns h13, ⟨not_false, List.nodup_nil⟩⟩,
          ev2, G.symm ew12_2, G.symm ew12_1, G.symm ew31_1, G.symm ew31_3, G.symm ev3, e31, e12⟩
    · -- v2 has w12 to v1 and w32 to v3
      by_cases heq : w12 = w32
      · subst heq; exact hub_contradiction w12 (G.symm ew12_1) ew12_2 (G.symm ew32_3)
      · rcases w_fresh w12 (Or.inl ⟨ew12_1, ew12_2⟩) with ⟨h1u1, h1u2, h1u3, h1v1, h1v2, h1v3⟩
        rcases w_fresh w32 (Or.inr (Or.inr ⟨G.symm ew32_2, G.symm ew32_3⟩)) with ⟨h2u1, h2u2, h2u3, h2v1, h2v2, h2v3⟩
        -- Simple C8: (u1, v1, w12, v2, w32, v3, u3, u2)
        exact hno8 ⟨u1, v1, w12, v2, w32, v3, u3, u2,
          by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
             exact ⟨⟨ns hv1_ne1, ns h1u1, ns hv2_ne1, ns h2u1, ns hv3_ne1, h13, h12⟩,
               ⟨ns h1v1, hv12, ns h2v1, hv13, hv1_ne3, hv1_ne2⟩,
               ⟨h1v2, heq, h1v3, h1u3, h1u2⟩,
               ⟨ns h2v2, hv23, hv2_ne3, hv2_ne2⟩,
               ⟨h2v3, h2u3, h2u2⟩,
               ⟨hv3_ne3, hv3_ne2⟩,
               ns h23, ⟨not_false, List.nodup_nil⟩⟩,
          ev1, ew12_1, ew12_2, G.symm ew32_2, G.symm ew32_3, G.symm ev3, G.symm e23, G.symm e12⟩
  · -- v1 has w13 to v3; check spoke v2!
    have hs2 := spoke_common_nb hno4 hcov (ns h12) h23 h13 (G.symm e12) (G.symm e31) (G.symm e23)
      hv2_ne1 hv2_ne3 ev2 hall2 hall1
      (fun z hz => by rcases hall3 z hz with rfl | rfl | rfl <;> simp)
      (fun h => hnev12 (G.symm h)) hnev23
    rcases hs2 with ⟨w21, ew21_2, ew21_1⟩ | ⟨w23, ew23_2, ew23_3⟩
    · -- v1 has w21 to v2 and w13 to v3
      by_cases heq : w21 = w13
      · subst heq; exact hub_contradiction w21 ew21_1 (G.symm ew21_2) ew13_3
      · rcases w_fresh w21 (Or.inl ⟨G.symm ew21_1, G.symm ew21_2⟩) with ⟨h1u1, h1u2, h1u3, h1v1, h1v2, h1v3⟩
        rcases w_fresh w13 (Or.inr (Or.inl ⟨ew13_1, ew13_3⟩)) with ⟨h2u1, h2u2, h2u3, h2v1, h2v2, h2v3⟩
        exact hno8 ⟨u2, v2, w21, v1, w13, v3, u3, u1,
          by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
             exact ⟨⟨ns hv2_ne2, ns h1u2, ns hv1_ne2, ns h2u2, ns hv3_ne2, h23, ns h12⟩,
               ⟨ns h1v2, ns hv12, ns h2v2, hv23, hv2_ne3, hv2_ne1⟩,
               ⟨h1v1, heq, h1v3, h1u3, h1u1⟩,
               ⟨ns h2v1, hv13, hv1_ne3, hv1_ne1⟩,
               ⟨h2v3, h2u3, h2u1⟩,
               ⟨hv3_ne3, hv3_ne1⟩,
               ns h13, ⟨not_false, List.nodup_nil⟩⟩,
          ev2, ew21_2, ew21_1, ew13_1, ew13_3, G.symm ev3, e31, e12⟩
    · -- v3 has w13 to v1 and w23 to v2
      by_cases heq : w13 = w23
      · subst heq; exact hub_contradiction w13 (G.symm ew13_1) (G.symm ew23_2) ew13_3
      · rcases w_fresh w13 (Or.inr (Or.inl ⟨ew13_1, ew13_3⟩)) with ⟨h1u1, h1u2, h1u3, h1v1, h1v2, h1v3⟩
        rcases w_fresh w23 (Or.inr (Or.inr ⟨ew23_2, ew23_3⟩)) with ⟨h2u1, h2u2, h2u3, h2v1, h2v2, h2v3⟩
        -- Simple C8: (u1, v1, w13, v3, w23, v2, u2, u3)
        exact hno8 ⟨u1, v1, w13, v3, w23, v2, u2, u3,
          by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
             exact ⟨⟨ns hv1_ne1, ns h1u1, ns hv3_ne1, ns h2u1, ns hv2_ne1, h12, h13⟩,
               ⟨ns h1v1, hv13, ns h2v1, hv12, hv1_ne2, hv1_ne3⟩,
               ⟨h1v3, heq, h1v2, h1u2, h1u3⟩,
               ⟨ns h2v3, ns hv23, hv3_ne2, hv3_ne3⟩,
               ⟨h2v2, h2u2, h2u3⟩,
               ⟨hv2_ne2, hv2_ne3⟩,
               h23, ⟨not_false, List.nodup_nil⟩⟩,
          ev1, ew13_1, ew13_3, G.symm ew23_3, G.symm ew23_2, G.symm ev2, e23, e31⟩

/-- Main Theorem H1a+: Every cubic graph with at least one edge in which every edge lies on a
    simple C_3 or a simple C_5 contains either a simple C_4 or a simple C_8. -/
theorem cubic_every_edge_on_C3_or_C5_has_C4_or_C8 {V : Type} (G : SimpleGraph V)
    (hcub : IsCubic G)
    (hcov : ∀ u v : V, G.Adj u v → EdgeOnC3 G u v ∨ EdgeOnC5 G u v)
    (hne : ∃ u v : V, G.Adj u v) :
    HasC4 G ∨ HasC8 G := by
  by_cases h4 : HasC4 G
  · exact Or.inl h4
  by_cases h8 : HasC8 G
  · exact Or.inr h8
  exfalso
  have hnoC3 : ¬ HasC3 G := fun h3 => no_C3_of_C3_or_C5 hcub h4 h8 hcov h3
  have hc5 : ∀ u v : V, G.Adj u v → EdgeOnC5 G u v := by
    intro u v huv
    rcases hcov u v huv with h3 | h5
    · exact absurd ⟨u, v, h3⟩ hnoC3
    · exact h5
  rcases cubic_every_edge_on_C5_has_C4_or_C8 G hcub hc5 hne with h4' | h8'
  · exact h4 h4'
  · exact h8 h8'

#print axioms cubic_every_edge_on_C3_or_C5_has_C4_or_C8

end SprintOddCyclePlusOneH1aPlus
