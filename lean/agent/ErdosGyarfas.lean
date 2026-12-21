/-
Phase 0: Formal statement of Erdos Problem #64 (Erdos-Gyarfas Conjecture)
and four verified fidelity test lemmas (K4, K_{3,3}, Petersen, C_5).

Zero external dependencies; verified on Lean 4.37.0-rc2.
Compare with google-deepmind/formal-conjectures:
  FormalConjectures/ErdosProblems/64.lean (theorem Erdos64.erdos_64).
-/

namespace AgentErdosGyarfas

/-- A finite simple graph on vertex type `V` (matching Mathlib's `SimpleGraph`). -/
structure SimpleGraph (V : Type u) where
  Adj : V → V → Prop
  symm : ∀ {u v : V}, Adj u v → Adj v u
  loopless : ∀ (v : V), ¬ Adj v v

/-- Walks in a simple graph (matching Mathlib's `SimpleGraph.Walk`). -/
inductive Walk {V : Type u} (G : SimpleGraph V) : V → V → Type u
  | nil {u : V} : Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

def length {V : Type u} {G : SimpleGraph V} {u v : V} : Walk G u v → Nat
  | .nil => 0
  | .cons _ p => p.length + 1

def support {V : Type u} {G : SimpleGraph V} {u v : V} : Walk G u v → List V
  | .nil => [u]
  | .cons _ p => u :: p.support

/-- A closed walk `c : Walk G v v` is a simple cycle iff it has length >= 3
    and its `support.tail` has no duplicate vertices (since `G` is simple,
    this guarantees all `c.length` vertices and edges are distinct). -/
def IsCycle {V : Type u} {G : SimpleGraph V} {v : V} (c : Walk G v v) : Prop :=
  3 ≤ c.length ∧ c.support.tail.Nodup

end Walk

/-- Vertex degree in a finite simple graph on `Fin n` with decidable adjacency. -/
def deg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => decide (G.Adj v w))).length

/-- Minimum degree of a graph on `Fin n` (0 when `n = 0`, matching Mathlib's `SimpleGraph.minDegree`). -/
def minDegree {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Nat :=
  match List.finRange n with
  | [] => 0
  | v :: vs => vs.foldl (fun acc w => Nat.min acc (deg G w)) (deg G v)

/--
Erdos Problem #64 (Erdos-Gyarfas Conjecture, 1995):
Every finite simple graph with minimum degree at least 3 contains a simple cycle
of length 2^k for some k >= 2.
-/
theorem erdos_gyarfas {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : 3 ≤ minDegree G) :
    ∃ (k : Nat) (v : Fin n) (c : Walk G v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

-- ============================================================================
-- PHASE 0c: FOUR FIDELITY TEST LEMMAS (ALL PROVED WITHOUT SORRY)
-- ============================================================================

-- Helper: build a cycle of length 4 from 4 distinct vertices with edges
private theorem mk_cycle4 {V : Type} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnd : [b, c, d, a].Nodup) :
    ∃ (v : V) (w : Walk G v v), w.IsCycle ∧ w.length = 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  exact ⟨Nat.le_succ 3, hnd⟩

-- 1. Complete graph K_4 has a simple 4-cycle
def K4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm h := h.symm
  loopless _ h := h rfl

instance : DecidableRel K4.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

theorem K4_has_C4 :
    ∃ (v : Fin 4) (c : Walk K4 v v), c.IsCycle ∧ c.length = 4 := by
  exact mk_cycle4 (a := ⟨0, by decide⟩) (b := ⟨1, by decide⟩)
    (c := ⟨2, by decide⟩) (d := ⟨3, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- 2. Complete bipartite graph K_{3,3} has a simple 4-cycle
def K33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  loopless := by
    intro v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

instance : DecidableRel K33.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)))

theorem K33_has_C4 :
    ∃ (v : Fin 6) (c : Walk K33 v v), c.IsCycle ∧ c.length = 4 := by
  exact mk_cycle4 (a := ⟨0, by decide⟩) (b := ⟨3, by decide⟩)
    (c := ⟨1, by decide⟩) (d := ⟨4, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- 3. Petersen graph (n = 10: outer 5-cycle 0-1-2-3-4-0, inner pentagram 5-7-9-6-8-5, spokes i-(i+5))
def petersenAdjB (u v : Fin 10) : Bool :=
  let a := u.val; let b := v.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && (((a - 5) + 2) % 5 == (b - 5) || ((b - 5) + 2) % 5 == (a - 5))) ||
  (a < 5 && b == a + 5) || (b < 5 && a == b + 5)

theorem petersenAdjB_symm : ∀ u v : Fin 10, petersenAdjB u v = petersenAdjB v u := by decide
theorem petersenAdjB_irrefl : ∀ v : Fin 10, petersenAdjB v v = false := by decide

def Petersen : SimpleGraph (Fin 10) where
  Adj u v := petersenAdjB u v = true
  symm := by
    intro u v h
    rw [petersenAdjB_symm]
    exact h
  loopless := by
    intro v h
    rw [petersenAdjB_irrefl] at h
    contradiction

instance : DecidableRel Petersen.Adj := fun u v =>
  inferInstanceAs (Decidable (petersenAdjB u v = true))

-- Explicit 8-cycle in Petersen: 0 - 1 - 2 - 7 - 5 - 8 - 3 - 4 - 0
theorem Petersen_has_C8 :
    ∃ (v : Fin 10) (c : Walk Petersen v v), c.IsCycle ∧ c.length = 8 := by
  let v0 : Fin 10 := ⟨0, by decide⟩
  let v1 : Fin 10 := ⟨1, by decide⟩
  let v2 : Fin 10 := ⟨2, by decide⟩
  let v7 : Fin 10 := ⟨7, by decide⟩
  let v5 : Fin 10 := ⟨5, by decide⟩
  let v8 : Fin 10 := ⟨8, by decide⟩
  let v3 : Fin 10 := ⟨3, by decide⟩
  let v4 : Fin 10 := ⟨4, by decide⟩
  refine ⟨v0,
    .cons (by decide : Petersen.Adj v0 v1)
      (.cons (by decide : Petersen.Adj v1 v2)
        (.cons (by decide : Petersen.Adj v2 v7)
          (.cons (by decide : Petersen.Adj v7 v5)
            (.cons (by decide : Petersen.Adj v5 v8)
              (.cons (by decide : Petersen.Adj v8 v3)
                (.cons (by decide : Petersen.Adj v3 v4)
                  (.cons (by decide : Petersen.Adj v4 v0) .nil))))))),
    ?_, rfl⟩
  exact ⟨by decide, by decide⟩

-- 4. 5-cycle C_5 has minDegree = 2 and has NO 4-cycle and NO 8-cycle
def c5AdjB (u v : Fin 5) : Bool :=
  (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val

theorem c5AdjB_symm : ∀ u v : Fin 5, c5AdjB u v = c5AdjB v u := by decide
theorem c5AdjB_irrefl : ∀ v : Fin 5, c5AdjB v v = false := by decide

def C5 : SimpleGraph (Fin 5) where
  Adj u v := c5AdjB u v = true
  symm := by
    intro u v h
    rw [c5AdjB_symm]
    exact h
  loopless := by
    intro v h
    rw [c5AdjB_irrefl] at h
    contradiction

instance : DecidableRel C5.Adj := fun u v =>
  inferInstanceAs (Decidable (c5AdjB u v = true))

theorem C5_minDegree_eq_two : minDegree C5 = 2 := by decide

theorem C5_no_C4_tuple :
    ∀ a b c d : Fin 5,
      C5.Adj a b → C5.Adj b c → C5.Adj c d → C5.Adj d a →
      ¬ [b, c, d, a].Nodup := by decide

theorem C5_no_C4 :
    ¬ ∃ (v : Fin 5) (c : Walk C5 v v), c.IsCycle ∧ c.length = 4 := by
  rintro ⟨v, c, ⟨_, hnd⟩, hlen⟩
  cases c with
  | nil => simp [Walk.length] at hlen
  | cons h1 p1 =>
    cases p1 with
    | nil => simp [Walk.length] at hlen
    | cons h2 p2 =>
      cases p2 with
      | nil => simp [Walk.length] at hlen
      | cons h3 p3 =>
        cases p3 with
        | nil => simp [Walk.length] at hlen
        | cons h4 p4 =>
          cases p4 with
          | nil => exact C5_no_C4_tuple _ _ _ _ h1 h2 h3 h4 hnd
          | cons _ _ => simp [Walk.length] at hlen

-- Helper: any Nodup list of Fin 5 has length <= 5
private theorem nodup_fin5_le (l : List (Fin 5)) (h : l.Nodup) : l.length ≤ 5 := by
  have hsub : l ⊆ List.finRange 5 := fun x _ => List.mem_finRange x
  have hle : l.length ≤ (List.finRange 5).length := List.Nodup.length_le_of_subset h hsub
  simpa using hle

private theorem walk_support_tail_len {V : Type} {G : SimpleGraph V} {u v : V}
    (w : Walk G u v) : w.support.tail.length = w.length := by
  induction w with
  | nil => rfl
  | cons _ p ih =>
    cases p with
    | nil => rfl
    | cons _ q =>
      simp only [Walk.support, List.tail_cons, List.length_cons, Walk.length] at ih ⊢
      omega

theorem C5_no_C8 :
    ¬ ∃ (v : Fin 5) (c : Walk C5 v v), c.IsCycle ∧ c.length = 8 := by
  rintro ⟨v, c, ⟨_, hnd⟩, hlen⟩
  have h1 : c.support.tail.length ≤ 5 := nodup_fin5_le c.support.tail hnd
  rw [walk_support_tail_len, hlen] at h1
  omega

#print axioms K4_has_C4
#print axioms K33_has_C4
#print axioms Petersen_has_C8
#print axioms C5_minDegree_eq_two
#print axioms C5_no_C4
#print axioms C5_no_C8

end AgentErdosGyarfas
