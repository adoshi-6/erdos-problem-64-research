/-
  OddCyclePlusOneH1aAudit.lean (Phase 9 Task A — Non-Vacuity & Fidelity Audit of H1a)

  Proves in Lean 4 (zero sorry, pure standard axioms) that:
    1. The Petersen graph (10 vertices) satisfies IsCubic, EdgeOnC5 on every edge,
       and has an edge (hence cubic_every_edge_on_C5_has_C4_or_C8 applies),
       and explicitly exhibits a simple C_8 in Petersen.
    2. The Dodecahedron graph (20 vertices) satisfies IsCubic, EdgeOnC5 on every edge,
       and has an edge (hence cubic_every_edge_on_C5_has_C4_or_C8 applies),
       and explicitly exhibits a simple C_8 in the Dodecahedron.

  Uses the exact same SimpleGraph, IsCubic, EdgeOnC5, HasC4, HasC8 definitions as
  OddCyclePlusOneH1a.lean (verified via import OddCyclePlusOneH1a).
-/
import OddCyclePlusOneH1a

namespace AgentOddCyclePlusOneH1aAudit

open AgentOddCyclePlusOneH1a

-- ============================================================================
-- 1. PETERSEN GRAPH (Fin 10): outer 5-cycle 0..4, inner star 5..9 (step 2), spokes i <-> i+5
-- ============================================================================
def petNb : Fin 10 → Fin 10 × Fin 10 × Fin 10
  | ⟨0, _⟩ => (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩)
  | ⟨2, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩)
  | ⟨3, _⟩ => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩)
  | ⟨4, _⟩ => (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩)
  | ⟨5, _⟩ => (⟨0, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩)
  | ⟨6, _⟩ => (⟨1, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩)
  | ⟨7, _⟩ => (⟨2, by decide⟩, ⟨9, by decide⟩, ⟨5, by decide⟩)
  | ⟨8, _⟩ => (⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩)
  | ⟨9, _⟩ => (⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩)

def petAdj (u v : Fin 10) : Bool :=
  let (a, b, c) := petNb u
  v == a || v == b || v == c

def Petersen : SimpleGraph (Fin 10) where
  Adj u v := petAdj u v = true
  symm := by
    have h : ∀ u v : Fin 10, petAdj u v = true → petAdj v u = true := by decide
    exact fun u v => h u v
  loopless := by
    have h : ∀ v : Fin 10, petAdj v v = false := by decide
    intro v hv; rw [h v] at hv; exact Bool.false_ne_true hv

theorem petersen_is_cubic : IsCubic Petersen := by
  intro v
  refine ⟨(petNb v).1, (petNb v).2.1, (petNb v).2.2, ?_, ?_, ?_, ?_⟩
  · revert v; decide
  · revert v; decide
  · revert v; decide
  · intro w
    have h : ∀ u x : Fin 10, (petAdj u x = true ↔ x = (petNb u).1 ∨ x = (petNb u).2.1 ∨ x = (petNb u).2.2) := by decide
    exact h v w

-- Decidable check for EdgeOnC5 on finite Fin n graphs
private def checkEdgeOnC5 {n : Nat} (adj : Fin n → Fin n → Bool) (u v : Fin n) : Bool :=
  (List.finRange n).any fun c =>
    c != u && c != v && adj v c &&
    (List.finRange n).any fun d =>
      d != u && d != v && d != c && adj c d &&
      (List.finRange n).any fun e =>
        e != u && e != v && e != c && e != d && adj d e && adj e u

private theorem edgeOnC5_of_check {n : Nat} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hadj : ∀ x y, G.Adj x y ↔ adj x y = true) {u v : Fin n}
    (huv : G.Adj u v) (hchk : checkEdgeOnC5 adj u v = true) : EdgeOnC5 G u v := by
  unfold checkEdgeOnC5 at hchk
  rw [List.any_eq_true] at hchk
  rcases hchk with ⟨c, _, hc⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  rcases hc with ⟨⟨⟨hcu, hcv⟩, hvc⟩, hd⟩
  rw [List.any_eq_true] at hd
  rcases hd with ⟨d, _, hd⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  rcases hd with ⟨⟨⟨⟨hdu, hdv⟩, hdc⟩, hcd⟩, he⟩
  rw [List.any_eq_true] at he
  rcases he with ⟨e, _, he⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  rcases he with ⟨⟨⟨⟨⟨heu, hev⟩, hec⟩, hed⟩, hde⟩, heu_adj⟩
  have huv_ne : u ≠ v := fun h => G.loopless u (h ▸ huv)
  refine ⟨c, d, e, ?_, huv, (hadj v c).mpr hvc, (hadj c d).mpr hcd, (hadj d e).mpr hde, (hadj e u).mpr heu_adj⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨huv_ne, Ne.symm hcu, Ne.symm hdu, Ne.symm heu⟩,
         ⟨Ne.symm hcv, Ne.symm hdv, Ne.symm hev⟩,
         ⟨Ne.symm hdc, Ne.symm hec⟩,
         Ne.symm hed, ⟨not_false, List.nodup_nil⟩⟩

theorem petersen_every_edge_on_C5 : ∀ u v : Fin 10, Petersen.Adj u v → EdgeOnC5 Petersen u v := by
  have hall : ∀ u v : Fin 10, petAdj u v = true → checkEdgeOnC5 petAdj u v = true := by decide
  intro u v huv
  exact edgeOnC5_of_check (fun _ _ => Iff.rfl) huv (hall u v huv)

theorem petersen_nonempty : ∃ u v : Fin 10, Petersen.Adj u v :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩

theorem petersen_h1a_applied : HasC4 Petersen ∨ HasC8 Petersen :=
  cubic_every_edge_on_C5_has_C4_or_C8 Petersen petersen_is_cubic petersen_every_edge_on_C5 petersen_nonempty

theorem petersen_has_C8 : HasC8 Petersen := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩,
          ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨5, by decide⟩,
          by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 2. DODECAHEDRON GRAPH (Fin 20): standard 3-regular planar graph of girth 5
--    Outer 5-cycle: 0..4; middle 10-cycle: 5..14; inner 5-cycle: 15..19
-- ============================================================================
def dodNb (v : Fin 20) : Fin 20 × Fin 20 × Fin 20 :=
  match v.val with
  | 0  => (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | 1  => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩)
  | 2  => (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩)
  | 3  => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩)
  | 4  => (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨13, by decide⟩)
  | 5  => (⟨0, by decide⟩, ⟨6, by decide⟩, ⟨14, by decide⟩)
  | 6  => (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨15, by decide⟩)
  | 7  => (⟨1, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩)
  | 8  => (⟨7, by decide⟩, ⟨9, by decide⟩, ⟨16, by decide⟩)
  | 9  => (⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩)
  | 10 => (⟨9, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩)
  | 11 => (⟨3, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩)
  | 12 => (⟨11, by decide⟩, ⟨13, by decide⟩, ⟨18, by decide⟩)
  | 13 => (⟨4, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩)
  | 14 => (⟨13, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩)
  | 15 => (⟨6, by decide⟩, ⟨16, by decide⟩, ⟨19, by decide⟩)
  | 16 => (⟨8, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩)
  | 17 => (⟨10, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩)
  | 18 => (⟨12, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩)
  | _  => (⟨14, by decide⟩, ⟨18, by decide⟩, ⟨15, by decide⟩)

def dodAdj (u v : Fin 20) : Bool :=
  let (a, b, c) := dodNb u
  v == a || v == b || v == c

def Dodecahedron : SimpleGraph (Fin 20) where
  Adj u v := dodAdj u v = true
  symm := by
    have h : ∀ u v : Fin 20, dodAdj u v = true → dodAdj v u = true := by decide
    exact fun u v => h u v
  loopless := by
    have h : ∀ v : Fin 20, dodAdj v v = false := by decide
    intro v hv; rw [h v] at hv; exact Bool.false_ne_true hv

theorem dodecahedron_is_cubic : IsCubic Dodecahedron := by
  intro v
  refine ⟨(dodNb v).1, (dodNb v).2.1, (dodNb v).2.2, ?_, ?_, ?_, ?_⟩
  · revert v; decide
  · revert v; decide
  · revert v; decide
  · intro w
    have h : ∀ u x : Fin 20, (dodAdj u x = true ↔ x = (dodNb u).1 ∨ x = (dodNb u).2.1 ∨ x = (dodNb u).2.2) := by decide
    exact h v w

theorem dodecahedron_every_edge_on_C5 : ∀ u v : Fin 20, Dodecahedron.Adj u v → EdgeOnC5 Dodecahedron u v := by
  have hall : ∀ u v : Fin 20, dodAdj u v = true → checkEdgeOnC5 dodAdj u v = true := by decide
  intro u v huv
  exact edgeOnC5_of_check (fun _ _ => Iff.rfl) huv (hall u v huv)

theorem dodecahedron_nonempty : ∃ u v : Fin 20, Dodecahedron.Adj u v :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by change dodAdj _ _ = true; decide⟩

theorem dodecahedron_h1a_applied : HasC4 Dodecahedron ∨ HasC8 Dodecahedron :=
  cubic_every_edge_on_C5_has_C4_or_C8 Dodecahedron dodecahedron_is_cubic dodecahedron_every_edge_on_C5 dodecahedron_nonempty

theorem dodecahedron_has_C8 : HasC8 Dodecahedron := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
          ⟨4, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨5, by decide⟩,
          by decide,
          by change dodAdj _ _ = true; decide, by change dodAdj _ _ = true; decide,
          by change dodAdj _ _ = true; decide, by change dodAdj _ _ = true; decide,
          by change dodAdj _ _ = true; decide, by change dodAdj _ _ = true; decide,
          by change dodAdj _ _ = true; decide, by change dodAdj _ _ = true; decide⟩

#print axioms petersen_is_cubic
#print axioms petersen_every_edge_on_C5
#print axioms petersen_h1a_applied
#print axioms petersen_has_C8
#print axioms dodecahedron_is_cubic
#print axioms dodecahedron_every_edge_on_C5
#print axioms dodecahedron_h1a_applied
#print axioms dodecahedron_has_C8

end AgentOddCyclePlusOneH1aAudit
