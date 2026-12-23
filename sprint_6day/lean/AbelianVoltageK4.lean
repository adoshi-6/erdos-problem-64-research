/-
  AbelianVoltageK4.lean (ARL 6-Day Sprint — Direction 5B: Abelian Graph Covers)

  Kernel-verified, non-asymptotic theorem for ALL abelian groups A (finite or infinite):

    Theorem (abelian_voltage_K4_has_C4_or_C8_or_C16):
      Let (A, +, 0, -) be ANY abelian group and let x, y, z : A be ANY voltage
      assignment on the non-tree edges (1,2), (2,3), (3,1) of K_4 (with spanning
      star (0,1), (0,2), (0,3) gauge-fixed to 0).
      Then the derived cubic covering graph K_4 x_alpha A ALWAYS contains a simple
      cycle of length 4, 8, or 16.

  Self-contained (zero Mathlib imports), 0 sorry, pure standard axioms.
-/

namespace SprintAbelianVoltageK4

structure AbGroup (A : Type) where
  add : A → A → A
  zero : A
  neg : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero

structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ ⦃u v⦄, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v

def HasC4 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v0 v1 v2 v3 : V,
    [v0, v1, v2, v3].Nodup ∧
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v0

def HasC8 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v0 v1 v2 v3 v4 v5 v6 v7 : V,
    [v0, v1, v2, v3, v4, v5, v6, v7].Nodup ∧
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
    G.Adj v4 v5 ∧ G.Adj v5 v6 ∧ G.Adj v6 v7 ∧ G.Adj v7 v0

def HasC16 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : V,
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15].Nodup ∧
    G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
    G.Adj v4 v5 ∧ G.Adj v5 v6 ∧ G.Adj v6 v7 ∧ G.Adj v7 v8 ∧
    G.Adj v8 v9 ∧ G.Adj v9 v10 ∧ G.Adj v10 v11 ∧ G.Adj v11 v12 ∧
    G.Adj v12 v13 ∧ G.Adj v13 v14 ∧ G.Adj v14 v15 ∧ G.Adj v15 v0

section Alg
variable {A : Type} (G : AbGroup A)

local infixl:65 " ⊞ " => G.add
local prefix:75 "⊖" => G.neg
local notation "𝟎" => G.zero

private theorem add_zero (a : A) : a ⊞ 𝟎 = a := by
  rw [G.add_comm, G.zero_add]

private theorem neg_add_cancel (a : A) : (⊖a) ⊞ a = 𝟎 := by
  rw [G.add_comm, G.add_neg_cancel]

private theorem add_left_cancel {a b c : A} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (G.add (⊖a)) h
  rw [← G.add_assoc, ← G.add_assoc, neg_add_cancel, G.zero_add, G.zero_add] at h1
  exact h1

private theorem add_right_cancel {a b c : A} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [G.add_comm a c, G.add_comm b c] at h
  exact add_left_cancel G h

private theorem neg_zero : (⊖𝟎) = 𝟎 := by
  have h : 𝟎 ⊞ (⊖𝟎) = 𝟎 ⊞ 𝟎 := by rw [G.add_neg_cancel, G.zero_add]
  exact add_left_cancel G h

private theorem neg_neg (a : A) : (⊖(⊖a)) = a := by
  have h : (⊖a) ⊞ (⊖(⊖a)) = (⊖a) ⊞ a := by rw [G.add_neg_cancel, neg_add_cancel]
  exact add_left_cancel G h

private theorem add_neg_cancel_right (a b : A) : (a ⊞ b) ⊞ (⊖b) = a := by
  rw [G.add_assoc, G.add_neg_cancel, add_zero]

private theorem neg_add_cancel_right (a b : A) : (a ⊞ (⊖b)) ⊞ b = a := by
  rw [G.add_assoc, neg_add_cancel, add_zero]

private theorem eq_zero_of_neg_eq_zero {a : A} (h : (⊖a) = 𝟎) : a = 𝟎 := by
  have := congrArg G.neg h; rw [neg_neg, neg_zero] at this; exact this

private theorem ne_of_add_ne_zero {a b : A} (h : a ⊞ b ≠ 𝟎) : a ≠ ⊖b := by
  intro heq; subst heq; exact h (neg_add_cancel G b)

private theorem sub_ne_zero_of_ne {a b : A} (h : a ≠ b) : a ⊞ (⊖b) ≠ 𝟎 := by
  intro hz
  have h1 : (a ⊞ (⊖b)) ⊞ b = 𝟎 ⊞ b := congrArg (fun t => t ⊞ b) hz
  rw [neg_add_cancel_right, G.zero_add] at h1
  exact h h1

def voltEdge (x y z : A) (u v : Fin 4) : A :=
  if u.val = 1 ∧ v.val = 2 then x
  else if u.val = 2 ∧ v.val = 1 then ⊖x
  else if u.val = 2 ∧ v.val = 3 then y
  else if u.val = 3 ∧ v.val = 2 then ⊖y
  else if u.val = 3 ∧ v.val = 1 then z
  else if u.val = 1 ∧ v.val = 3 then ⊖z
  else 𝟎

private theorem voltEdge_anti (x y z : A) (u v : Fin 4) :
    voltEdge G x y z v u = ⊖(voltEdge G x y z u v) := by
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
    simp [voltEdge, neg_zero, neg_neg]

def K4Lift (x y z : A) : SimpleGraph (Fin 4 × A) where
  Adj p q := p.1 ≠ q.1 ∧ q.2 = p.2 ⊞ voltEdge G x y z p.1 q.1
  symm := by
    intro p q ⟨hne, hq⟩
    refine ⟨hne.symm, ?_⟩
    rw [hq, voltEdge_anti, neg_add_cancel_right]
  loopless := by
    intro p ⟨hne, _⟩; exact hne rfl

private theorem lift_adj {x y z : A} {u v : Fin 4} {a b : A}
    (huv : u ≠ v) (hb : b = a ⊞ voltEdge G x y z u v) :
    (K4Lift G x y z).Adj (u, a) (v, b) := ⟨huv, hb⟩

private theorem vne_fst {u v : Fin 4} {a b : A} (h : u ≠ v) : (u, a) ≠ (v, b) :=
  fun heq => h (congrArg Prod.fst heq)

private theorem vne_snd {u : Fin 4} {a b : A} (h : a ≠ b) : (u, a) ≠ (u, b) :=
  fun heq => h (congrArg Prod.snd heq)

-- 1. Generic C4 lemma: if p ⊞ q = 0 along [u0, u1, u2, u3]
private theorem k4_walk4 {x y z : A} (p q : A) (u0 u1 u2 u3 : Fin 4)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (e01 : voltEdge G x y z u0 u1 = 𝟎) (e03 : voltEdge G x y z u0 u3 = 𝟎)
    (e12 : voltEdge G x y z u1 u2 = p) (e23 : voltEdge G x y z u2 u3 = q)
    (hpq : p ⊞ q = 𝟎) :
    HasC4 (K4Lift G x y z) := by
  have e30 : voltEdge G x y z u3 u0 = 𝟎 := by rw [voltEdge_anti, e03, neg_zero]
  refine ⟨(u0, 𝟎), (u1, 𝟎), (u2, p), (u3, 𝟎), ?_,
    lift_adj G h01 (by rw [e01, G.zero_add]),
    lift_adj G h12 (by rw [e12, G.zero_add]),
    lift_adj G h23 (by rw [e23, hpq]),
    lift_adj G h03.symm (by rw [e30, G.zero_add])⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨vne_fst h01, vne_fst h02, vne_fst h03⟩,
         ⟨vne_fst h12, vne_fst h13⟩,
         vne_fst h23, ⟨not_false, List.nodup_nil⟩⟩

-- 2. Generic C8 lemma (doubled 4-cycle): if (p ⊞ q) ⊞ (p ⊞ q) = 0 and p ⊞ q ≠ 0
private theorem k4_walk8_double {x y z : A} (p q : A) (u0 u1 u2 u3 : Fin 4)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (e01 : voltEdge G x y z u0 u1 = 𝟎) (e03 : voltEdge G x y z u0 u3 = 𝟎)
    (e12 : voltEdge G x y z u1 u2 = p) (e23 : voltEdge G x y z u2 u3 = q)
    (hpq : p ⊞ q ≠ 𝟎) (h2pq : (p ⊞ q) ⊞ (p ⊞ q) = 𝟎) :
    HasC8 (K4Lift G x y z) := by
  have e30 : voltEdge G x y z u3 u0 = 𝟎 := by rw [voltEdge_anti, e03, neg_zero]
  let s := p ⊞ q
  have hps : p ≠ s ⊞ p := fun h => hpq (by
    have h1 : 𝟎 ⊞ p = s ⊞ p := by rw [G.zero_add]; exact h
    exact (add_right_cancel G h1).symm)
  refine ⟨(u0, 𝟎), (u1, 𝟎), (u2, p), (u3, s), (u0, s), (u1, s), (u2, s ⊞ p), (u3, 𝟎), ?_,
    lift_adj G h01 (by rw [e01, G.zero_add]),
    lift_adj G h12 (by rw [e12, G.zero_add]),
    lift_adj G h23 (by rw [e23]),
    lift_adj G h03.symm (by rw [e30, add_zero]),
    lift_adj G h01 (by rw [e01, add_zero]),
    lift_adj G h12 (by rw [e12]),
    lift_adj G h23 (by rw [e23, G.add_assoc]; exact h2pq.symm),
    lift_adj G h03.symm (by rw [e30, G.zero_add])⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨vne_fst h01, vne_fst h02, vne_fst h03, vne_snd hpq.symm, vne_fst h01, vne_fst h02, vne_fst h03⟩,
         ⟨vne_fst h12, vne_fst h13, vne_fst h01.symm, vne_snd hpq.symm, vne_fst h12, vne_fst h13⟩,
         ⟨vne_fst h23, vne_fst h02.symm, vne_fst h12.symm, vne_snd hps, vne_fst h23⟩,
         ⟨vne_fst h03.symm, vne_fst h13.symm, vne_fst h23.symm, vne_snd hpq⟩,
         ⟨vne_fst h01, vne_fst h02, vne_fst h03⟩,
         ⟨vne_fst h12, vne_fst h13⟩,
         vne_fst h23, ⟨not_false, List.nodup_nil⟩⟩

-- 3. Generic C8 lemma (equal voltages p = q ≠ 0 with r ⊞ p ≠ 0):
-- walk [u0, u3, u1, u2, u0, u1, u3, u2] with e12 = p, e23 = q = p, e31 = r
private theorem k4_walk8_eq {x y z : A} (p r : A) (u0 u1 u2 u3 : Fin 4)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (e01 : voltEdge G x y z u0 u1 = 𝟎) (e02 : voltEdge G x y z u0 u2 = 𝟎) (e03 : voltEdge G x y z u0 u3 = 𝟎)
    (e12 : voltEdge G x y z u1 u2 = p) (e23 : voltEdge G x y z u2 u3 = p) (e31 : voltEdge G x y z u3 u1 = r)
    (hp : p ≠ 𝟎) (hrp : r ⊞ p ≠ 𝟎) :
    HasC8 (K4Lift G x y z) := by
  have e20 : voltEdge G x y z u2 u0 = 𝟎 := by rw [voltEdge_anti, e02, neg_zero]
  have e13 : voltEdge G x y z u1 u3 = ⊖r := by rw [voltEdge_anti, e31]
  have e32 : voltEdge G x y z u3 u2 = ⊖p := by rw [voltEdge_anti, e23]
  have hr_ne_rp : r ≠ r ⊞ p := fun h => hp (by
    have h1 : r ⊞ 𝟎 = r ⊞ p := by rw [add_zero]; exact h
    exact (add_left_cancel G h1).symm)
  refine ⟨(u0, 𝟎), (u3, 𝟎), (u1, r), (u2, r ⊞ p), (u0, r ⊞ p), (u1, r ⊞ p), (u3, p), (u2, 𝟎), ?_,
    lift_adj G h03 (by rw [e03, G.zero_add]),
    lift_adj G h13.symm (by rw [e31, G.zero_add]),
    lift_adj G h12 (by rw [e12]),
    lift_adj G h02.symm (by rw [e20, add_zero]),
    lift_adj G h01 (by rw [e01, add_zero]),
    lift_adj G h13 (by rw [e13, G.add_comm r p, add_neg_cancel_right]),
    lift_adj G h23.symm (by rw [e32, G.add_neg_cancel]),
    lift_adj G h02.symm (by rw [e20, G.zero_add])⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨vne_fst h03, vne_fst h01, vne_fst h02, vne_snd hrp.symm, vne_fst h01, vne_fst h03, vne_fst h02⟩,
         ⟨vne_fst h13.symm, vne_fst h23.symm, vne_fst h03.symm, vne_fst h13.symm, vne_snd hp.symm, vne_fst h23.symm⟩,
         ⟨vne_fst h12, vne_fst h01.symm, vne_snd hr_ne_rp, vne_fst h13, vne_fst h12⟩,
         ⟨vne_fst h02.symm, vne_fst h12.symm, vne_fst h23, vne_snd hrp⟩,
         ⟨vne_fst h01, vne_fst h03, vne_fst h02⟩,
         ⟨vne_fst h13, vne_fst h12⟩,
         vne_fst h23.symm, ⟨not_false, List.nodup_nil⟩⟩

-- 4. Core Diamond Walk #2 lemma (length 16)
private theorem diamond_walk16 {x y z : A} (p q : A)
    (u0 u1 u2 u3 : Fin 4)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (e01 : voltEdge G x y z u0 u1 = 𝟎) (e02 : voltEdge G x y z u0 u2 = 𝟎) (e03 : voltEdge G x y z u0 u3 = 𝟎)
    (e12 : voltEdge G x y z u1 u2 = p) (e23 : voltEdge G x y z u2 u3 = q)
    (hp : p ≠ 𝟎) (hq : q ≠ 𝟎) (hpq_ne : p ≠ q) (hpq : p ⊞ q ≠ 𝟎)
    (h2p : p ⊞ p ≠ 𝟎) (h2pq : (p ⊞ p) ⊞ q ≠ 𝟎) :
    HasC16 (K4Lift G x y z) := by
  have e10 : voltEdge G x y z u1 u0 = 𝟎 := by rw [voltEdge_anti, e01, neg_zero]
  have e20 : voltEdge G x y z u2 u0 = 𝟎 := by rw [voltEdge_anti, e02, neg_zero]
  have e30 : voltEdge G x y z u3 u0 = 𝟎 := by rw [voltEdge_anti, e03, neg_zero]
  have e21 : voltEdge G x y z u2 u1 = ⊖p := by rw [voltEdge_anti, e12]
  have e32 : voltEdge G x y z u3 u2 = ⊖q := by rw [voltEdge_anti, e23]
  let p2 := p ⊞ p
  let nq := ⊖q
  let pq := p ⊞ nq
  let p2q := p2 ⊞ nq
  let v0  := (u0, 𝟎); let v1  := (u1, 𝟎); let v2  := (u2, p); let v3  := (u0, p)
  let v4  := (u1, p); let v5  := (u2, p2); let v6  := (u0, p2); let v7  := (u3, p2)
  let v8  := (u2, p2q); let v9  := (u1, pq); let v10 := (u0, pq); let v11 := (u2, pq)
  let v12 := (u1, nq); let v13 := (u0, nq); let v14 := (u2, nq); let v15 := (u3, 𝟎)
  have hnq : nq ≠ 𝟎 := fun h => hq (eq_zero_of_neg_eq_zero G h)
  have hpq' : pq ≠ 𝟎 := sub_ne_zero_of_ne G hpq_ne
  have hp_ne_p2 : p ≠ p2 := fun h => hp (by
    have h1 : p ⊞ 𝟎 = p ⊞ p := by rw [add_zero]; exact h
    exact (add_left_cancel G h1).symm)
  have hp_ne_pq : p ≠ pq := fun h => hnq (by
    have h1 : p ⊞ 𝟎 = p ⊞ nq := by rw [add_zero]; exact h
    exact (add_left_cancel G h1).symm)
  have hp_ne_nq : p ≠ nq := ne_of_add_ne_zero G hpq
  have hp2_ne_pq : p2 ≠ pq := fun h => hpq (by
    have h2 : p = nq := add_left_cancel G h
    rw [h2, neg_add_cancel])
  have hp2_ne_nq : p2 ≠ nq := ne_of_add_ne_zero G h2pq
  have hp2_ne_p2q : p2 ≠ p2q := fun h => hnq (by
    have h1 : p2 ⊞ 𝟎 = p2 ⊞ nq := by rw [add_zero]; exact h
    exact (add_left_cancel G h1).symm)
  have hp_ne_p2q : p ≠ p2q := fun h => hpq' (by
    have h1 : p ⊞ 𝟎 = p ⊞ (p ⊞ nq) := by rw [add_zero, ← G.add_assoc]; exact h
    exact (add_left_cancel G h1).symm)
  have hp2q_ne_pq : p2q ≠ pq := fun h => hp (by
    have h1 : p ⊞ pq = 𝟎 ⊞ pq := by
      rw [G.zero_add]; dsimp only [p2q, p2, pq]; rw [← G.add_assoc]; exact h
    exact add_right_cancel G h1)
  have hp2q_ne_nq : p2q ≠ nq := fun h => h2p (by
    have h1 : p2 ⊞ nq = 𝟎 ⊞ nq := by rw [G.zero_add]; exact h
    exact add_right_cancel G h1)
  have hpq_ne_nq : pq ≠ nq := fun h => hp (by
    have h1 : p ⊞ nq = 𝟎 ⊞ nq := by rw [G.zero_add]; exact h
    exact add_right_cancel G h1)
  have a01 : (K4Lift G x y z).Adj v0 v1 := lift_adj G h01 (by rw [e01, G.zero_add])
  have a12 : (K4Lift G x y z).Adj v1 v2 := lift_adj G h12 (by rw [e12, G.zero_add])
  have a23 : (K4Lift G x y z).Adj v2 v3 := lift_adj G h02.symm (by rw [e20, add_zero])
  have a34 : (K4Lift G x y z).Adj v3 v4 := lift_adj G h01 (by rw [e01, add_zero])
  have a45 : (K4Lift G x y z).Adj v4 v5 := lift_adj G h12 (by rw [e12])
  have a56 : (K4Lift G x y z).Adj v5 v6 := lift_adj G h02.symm (by rw [e20, add_zero])
  have a67 : (K4Lift G x y z).Adj v6 v7 := lift_adj G h03 (by rw [e03, add_zero])
  have a78 : (K4Lift G x y z).Adj v7 v8 := lift_adj G h23.symm (by rw [e32])
  have a89 : (K4Lift G x y z).Adj v8 v9 := lift_adj G h12.symm (by
    rw [e21]; dsimp only [p2q, p2, pq]; rw [G.add_comm (p ⊞ p) nq, G.add_assoc, G.add_assoc,
      G.add_neg_cancel, add_zero, G.add_comm])
  have a910 : (K4Lift G x y z).Adj v9 v10 := lift_adj G h01.symm (by rw [e10, add_zero])
  have a1011 : (K4Lift G x y z).Adj v10 v11 := lift_adj G h02 (by rw [e02, add_zero])
  have a1112 : (K4Lift G x y z).Adj v11 v12 := lift_adj G h12.symm (by
    rw [e21]; dsimp only [pq]; rw [G.add_comm p nq, G.add_assoc, G.add_neg_cancel, add_zero])
  have a1213 : (K4Lift G x y z).Adj v12 v13 := lift_adj G h01.symm (by rw [e10, add_zero])
  have a1314 : (K4Lift G x y z).Adj v13 v14 := lift_adj G h02 (by rw [e02, add_zero])
  have a1415 : (K4Lift G x y z).Adj v14 v15 := lift_adj G h23 (by
    rw [e23]; dsimp only [nq]; rw [neg_add_cancel])
  have a150 : (K4Lift G x y z).Adj v15 v0 := lift_adj G h03.symm (by rw [e30, G.zero_add])
  refine ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, ?_,
    a01, a12, a23, a34, a45, a56, a67, a78, a89, a910, a1011, a1112, a1213, a1314, a1415, a150⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨not_false, List.nodup_nil⟩⟩
  · exact ⟨vne_fst h01, vne_fst h02, vne_snd hp.symm, vne_fst h01, vne_fst h02, vne_snd h2p.symm,
      vne_fst h03, vne_fst h02, vne_fst h01, vne_snd hpq'.symm, vne_fst h02, vne_fst h01,
      vne_snd hnq.symm, vne_fst h02, vne_fst h03⟩
  · exact ⟨vne_fst h12, vne_fst h01.symm, vne_snd hp.symm, vne_fst h12, vne_fst h01.symm,
      vne_fst h13, vne_fst h12, vne_snd hpq'.symm, vne_fst h01.symm, vne_fst h12,
      vne_snd hnq.symm, vne_fst h01.symm, vne_fst h12, vne_fst h13⟩
  · exact ⟨vne_fst h02.symm, vne_fst h12.symm, vne_snd hp_ne_p2, vne_fst h02.symm, vne_fst h23,
      vne_snd hp_ne_p2q, vne_fst h12.symm, vne_fst h02.symm, vne_snd hp_ne_pq, vne_fst h12.symm,
      vne_fst h02.symm, vne_snd hp_ne_nq, vne_fst h23⟩
  · exact ⟨vne_fst h01, vne_fst h02, vne_snd hp_ne_p2, vne_fst h03, vne_fst h02, vne_fst h01,
      vne_snd hp_ne_pq, vne_fst h02, vne_fst h01, vne_snd hp_ne_nq, vne_fst h02, vne_fst h03⟩
  · exact ⟨vne_fst h12, vne_fst h01.symm, vne_fst h13, vne_fst h12, vne_snd hp_ne_pq,
      vne_fst h01.symm, vne_fst h12, vne_snd hp_ne_nq, vne_fst h01.symm, vne_fst h12, vne_fst h13⟩
  · exact ⟨vne_fst h02.symm, vne_fst h23, vne_snd hp2_ne_p2q, vne_fst h12.symm, vne_fst h02.symm,
      vne_snd hp2_ne_pq, vne_fst h12.symm, vne_fst h02.symm, vne_snd hp2_ne_nq, vne_fst h23⟩
  · exact ⟨vne_fst h03, vne_fst h02, vne_fst h01, vne_snd hp2_ne_pq, vne_fst h02, vne_fst h01,
      vne_snd hp2_ne_nq, vne_fst h02, vne_fst h03⟩
  · exact ⟨vne_fst h23.symm, vne_fst h13.symm, vne_fst h03.symm, vne_fst h23.symm, vne_fst h13.symm,
      vne_fst h03.symm, vne_fst h23.symm, vne_snd h2p⟩
  · exact ⟨vne_fst h12.symm, vne_fst h02.symm, vne_snd hp2q_ne_pq, vne_fst h12.symm,
      vne_fst h02.symm, vne_snd hp2q_ne_nq, vne_fst h23⟩
  · exact ⟨vne_fst h01.symm, vne_fst h12, vne_snd hpq_ne_nq, vne_fst h01.symm, vne_fst h12, vne_fst h13⟩
  · exact ⟨vne_fst h02, vne_fst h01, vne_snd hpq_ne_nq, vne_fst h02, vne_fst h03⟩
  · exact ⟨vne_fst h12.symm, vne_fst h02.symm, vne_snd hpq_ne_nq, vne_fst h23⟩
  · exact ⟨vne_fst h01.symm, vne_fst h12, vne_fst h13⟩
  · exact ⟨vne_fst h02, vne_fst h03⟩
  · exact vne_fst h23

-- Pure abelian group impossibility helper: if a, b, c are pairwise distinct,
-- all pairwise sums and their doubles are nonzero, then some ordered pair (p, q) of
-- distinct nonzero elements from {a, b, c} satisfies p ⊞ p ≠ 0 and (p ⊞ p) ⊞ q ≠ 0.
private theorem exists_good_pair {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h2ab : (a ⊞ b) ⊞ (a ⊞ b) ≠ 𝟎)
    (h2bc : (b ⊞ c) ⊞ (b ⊞ c) ≠ 𝟎)
    (h2ca : (c ⊞ a) ⊞ (c ⊞ a) ≠ 𝟎) :
    (a ≠ 𝟎 ∧ b ≠ 𝟎 ∧ a ⊞ a ≠ 𝟎 ∧ (a ⊞ a) ⊞ b ≠ 𝟎) ∨
    (b ≠ 𝟎 ∧ a ≠ 𝟎 ∧ b ⊞ b ≠ 𝟎 ∧ (b ⊞ b) ⊞ a ≠ 𝟎) ∨
    (b ≠ 𝟎 ∧ c ≠ 𝟎 ∧ b ⊞ b ≠ 𝟎 ∧ (b ⊞ b) ⊞ c ≠ 𝟎) ∨
    (c ≠ 𝟎 ∧ b ≠ 𝟎 ∧ c ⊞ c ≠ 𝟎 ∧ (c ⊞ c) ⊞ b ≠ 𝟎) ∨
    (c ≠ 𝟎 ∧ a ≠ 𝟎 ∧ c ⊞ c ≠ 𝟎 ∧ (c ⊞ c) ⊞ a ≠ 𝟎) ∨
    (a ≠ 𝟎 ∧ c ≠ 𝟎 ∧ a ⊞ a ≠ 𝟎 ∧ (a ⊞ a) ⊞ c ≠ 𝟎) := by
  apply Classical.byContradiction
  intro hnone
  have no_ab : a ≠ 𝟎 → b ≠ 𝟎 → a ⊞ a = 𝟎 ∨ (a ⊞ a) ⊞ b = 𝟎 := fun ha hb =>
    Classical.byContradiction fun h => hnone (Or.inl ⟨ha, hb, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩)
  have no_ba : b ≠ 𝟎 → a ≠ 𝟎 → b ⊞ b = 𝟎 ∨ (b ⊞ b) ⊞ a = 𝟎 := fun hb ha =>
    Classical.byContradiction fun h => hnone (Or.inr (Or.inl ⟨hb, ha, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩))
  have no_bc : b ≠ 𝟎 → c ≠ 𝟎 → b ⊞ b = 𝟎 ∨ (b ⊞ b) ⊞ c = 𝟎 := fun hb hc =>
    Classical.byContradiction fun h => hnone (Or.inr (Or.inr (Or.inl ⟨hb, hc, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩)))
  have no_cb : c ≠ 𝟎 → b ≠ 𝟎 → c ⊞ c = 𝟎 ∨ (c ⊞ c) ⊞ b = 𝟎 := fun hc hb =>
    Classical.byContradiction fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hb, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩))))
  have no_ca : c ≠ 𝟎 → a ≠ 𝟎 → c ⊞ c = 𝟎 ∨ (c ⊞ c) ⊞ a = 𝟎 := fun hc ha =>
    Classical.byContradiction fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, ha, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩)))))
  have no_ac : a ≠ 𝟎 → c ≠ 𝟎 → a ⊞ a = 𝟎 ∨ (a ⊞ a) ⊞ c = 𝟎 := fun ha hc =>
    Classical.byContradiction fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hc, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩)))))
  -- Helper: (2u + v = 0) and (2v + u = 0) implies u = v
  have sym_kill : ∀ {u v : A}, (u ⊞ u) ⊞ v = 𝟎 → (v ⊞ v) ⊞ u = 𝟎 → u = v := by
    intro u v h1 h2
    have h3 : (u ⊞ u) ⊞ v = (v ⊞ v) ⊞ u := h1.trans h2.symm
    have h4 : (u ⊞ v) ⊞ u = (u ⊞ v) ⊞ v := by
      calc (u ⊞ v) ⊞ u = (u ⊞ u) ⊞ v := by rw [G.add_assoc, G.add_comm v u, ← G.add_assoc]
        _ = (v ⊞ v) ⊞ u := h3
        _ = (u ⊞ v) ⊞ v := by rw [G.add_comm (v ⊞ v) u, ← G.add_assoc]
    exact add_left_cancel G h4
  -- Helper: 2u = 0 and 2v = 0 implies 2(u + v) = 0
  have two_sum : ∀ {u v : A}, u ⊞ u = 𝟎 → v ⊞ v = 𝟎 → (u ⊞ v) ⊞ (u ⊞ v) = 𝟎 := by
    intro u v hu hv
    calc (u ⊞ v) ⊞ (u ⊞ v) = (u ⊞ u) ⊞ (v ⊞ v) := by
          rw [G.add_assoc, ← G.add_assoc v u v, G.add_comm v u, G.add_assoc u v v, ← G.add_assoc]
      _ = 𝟎 ⊞ 𝟎 := by rw [hu, hv]
      _ = 𝟎 := G.zero_add 𝟎
  -- Split on whether a = 0, b = 0, or c = 0 (at most one can be 0 since pairwise distinct)
  by_cases ha0 : a = 𝟎
  · have hb0 : b ≠ 𝟎 := fun h => hab (ha0.trans h.symm)
    have hc0 : c ≠ 𝟎 := fun h => hca (h.trans ha0.symm)
    have h2b : b ⊞ b ≠ 𝟎 := by subst ha0; rw [G.zero_add] at h2ab; exact h2ab
    have h2c : c ⊞ c ≠ 𝟎 := by subst ha0; rw [add_zero] at h2ca; exact h2ca
    rcases no_bc hb0 hc0 with h | h1
    · exact h2b h
    · rcases no_cb hc0 hb0 with h | h2
      · exact h2c h
      · exact hbc (sym_kill h1 h2)
  · by_cases hb0 : b = 𝟎
    · have hc0 : c ≠ 𝟎 := fun h => hbc (hb0.trans h.symm)
      have h2a : a ⊞ a ≠ 𝟎 := by subst hb0; rw [add_zero] at h2ab; exact h2ab
      have h2c : c ⊞ c ≠ 𝟎 := by subst hb0; rw [G.zero_add] at h2bc; exact h2bc
      rcases no_ca hc0 ha0 with h | h1
      · exact h2c h
      · rcases no_ac ha0 hc0 with h | h2
        · exact h2a h
        · exact hca (sym_kill h1 h2)
    · by_cases hc0 : c = 𝟎
      · have h2a : a ⊞ a ≠ 𝟎 := by subst hc0; rw [G.zero_add] at h2ca; exact h2ca
        have h2b : b ⊞ b ≠ 𝟎 := by subst hc0; rw [add_zero] at h2bc; exact h2bc
        rcases no_ab ha0 hb0 with h | h1
        · exact h2a h
        · rcases no_ba hb0 ha0 with h | h2
          · exact h2b h
          · exact hab (sym_kill h1 h2)
      · -- All three a, b, c are nonzero!
        rcases no_ab ha0 hb0 with h2a | h1
        · have h2b : b ⊞ b ≠ 𝟎 := fun h => h2ab (two_sum h2a h)
          rcases no_ba hb0 ha0 with h | hba
          · exact h2b h
          · rcases no_bc hb0 hc0 with h | hbc'
            · exact h2b h
            · exact hca (add_left_cancel G (hba.trans hbc'.symm)).symm
        · rcases no_ba hb0 ha0 with h2b | h2
          · have h2a : a ⊞ a ≠ 𝟎 := fun h => h2ab (two_sum h h2b)
            rcases no_ac ha0 hc0 with h | hac'
            · exact h2a h
            · exact hbc (add_left_cancel G (h1.trans hac'.symm))
          · exact hab (sym_kill h1 h2)

-- ============================================================================
-- MAIN THEOREM (Direction 5B: Universal Abelian Voltage-Cover Theorem for K4)
-- ============================================================================
theorem abelian_voltage_K4_has_C4_or_C8_or_C16 (x y z : A) :
    HasC4 (K4Lift G x y z) ∨ HasC8 (K4Lift G x y z) ∨ HasC16 (K4Lift G x y z) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  -- 1. Check the three C4 cases: x+y=0, y+z=0, z+x=0
  by_cases hxy : x ⊞ y = 𝟎
  · exact Or.inl (k4_walk4 G x y f0 f1 f2 f3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl hxy)
  by_cases hyz : y ⊞ z = 𝟎
  · exact Or.inl (k4_walk4 G y z f0 f2 f3 f1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl hyz)
  by_cases hzx : z ⊞ x = 𝟎
  · exact Or.inl (k4_walk4 G z x f0 f3 f1 f2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl hzx)
  -- 2. Check the three doubled-C4 C8 cases
  by_cases h2xy : (x ⊞ y) ⊞ (x ⊞ y) = 𝟎
  · exact Or.inr (Or.inl (k4_walk8_double G x y f0 f1 f2 f3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl hxy h2xy))
  by_cases h2yz : (y ⊞ z) ⊞ (y ⊞ z) = 𝟎
  · exact Or.inr (Or.inl (k4_walk8_double G y z f0 f2 f3 f1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl hyz h2yz))
  by_cases h2zx : (z ⊞ x) ⊞ (z ⊞ x) = 𝟎
  · exact Or.inr (Or.inl (k4_walk8_double G z x f0 f3 f1 f2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl hzx h2zx))
  -- 3. Check the three equal-voltage C8 cases: x=y, y=z, z=x
  by_cases heq_xy : x = y
  · have hx0 : x ≠ 𝟎 := fun hx => hxy (by rw [← heq_xy, hx, G.zero_add])
    exact Or.inr (Or.inl (k4_walk8_eq G x z f0 f1 f2 f3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by simp [voltEdge, f2, f3, heq_xy]) rfl hx0 hzx))
  by_cases heq_yz : y = z
  · have hy0 : y ≠ 𝟎 := fun hy => hyz (by rw [← heq_yz, hy, G.zero_add])
    exact Or.inr (Or.inl (k4_walk8_eq G y x f0 f2 f3 f1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by simp [voltEdge, f3, f1, heq_yz]) rfl hy0 hxy))
  by_cases heq_zx : z = x
  · have hz0 : z ≠ 𝟎 := fun hz => hzx (by rw [← heq_zx, hz, G.zero_add])
    exact Or.inr (Or.inl (k4_walk8_eq G z y f0 f3 f1 f2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by simp [voltEdge, f1, f2, heq_zx]) rfl hz0 hyz))
  -- 4. Otherwise exists_good_pair gives one of the 6 permutations of diamond_walk16!
  have hgp := exists_good_pair G heq_xy heq_yz heq_zx h2xy h2yz h2zx
  rcases hgp with ⟨hx, hy, h2x, h2xy'⟩ | ⟨hy, hx, h2y, h2yx'⟩ | ⟨hy, hz, h2y, h2yz'⟩ |
                  ⟨hz, hy, h2z, h2zy'⟩ | ⟨hz, hx, h2z, h2zx'⟩ | ⟨hx, hz, h2x, h2xz'⟩
  · -- (x, y) via (f0, f1, f2, f3)
    exact Or.inr (Or.inr (diamond_walk16 G x y f0 f1 f2 f3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl hx hy heq_xy hxy h2x h2xy'))
  · -- (-y, -x) via (f0, f3, f2, f1) — wait: e(3,2)=-y, e(2,1)=-x!
    have hny : ⊖y ≠ 𝟎 := fun h => hy (eq_zero_of_neg_eq_zero G h)
    have hnx : ⊖x ≠ 𝟎 := fun h => hx (eq_zero_of_neg_eq_zero G h)
    have hneq : ⊖y ≠ ⊖x := fun h => heq_xy (by have := congrArg G.neg h; rw [neg_neg, neg_neg] at this; exact this.symm)
    have hsum : (⊖y) ⊞ (⊖x) ≠ 𝟎 := fun h => hxy (by
      have h1 := congrArg (fun t => t ⊞ (x ⊞ y)) h
      rw [G.zero_add, G.add_comm x y, G.add_assoc, ← G.add_assoc (⊖x) y x, G.add_comm (⊖x) y,
          G.add_assoc y (⊖x) x, neg_add_cancel, add_zero, neg_add_cancel] at h1
      rw [G.add_comm]; exact h1.symm)
    have h2ny : (⊖y) ⊞ (⊖y) ≠ 𝟎 := fun h => h2y (by
      have h1 := congrArg (fun t => t ⊞ (y ⊞ y)) h
      rw [G.zero_add, G.add_assoc, ← G.add_assoc (⊖y) y y, neg_add_cancel, G.zero_add, neg_add_cancel] at h1
      exact h1.symm)
    have h2nyx : ((⊖y) ⊞ (⊖y)) ⊞ (⊖x) ≠ 𝟎 := fun h => h2yx' (by
      have h1 := congrArg (fun t => t ⊞ ((y ⊞ y) ⊞ x)) h
      rw [G.zero_add, G.add_comm (y ⊞ y) x, G.add_assoc, ← G.add_assoc (⊖x) x (y ⊞ y),
          neg_add_cancel, G.zero_add, G.add_assoc, ← G.add_assoc (⊖y) y y, neg_add_cancel,
          G.zero_add, neg_add_cancel] at h1
      rw [G.add_comm]; exact h1.symm)
    exact Or.inr (Or.inr (diamond_walk16 G (⊖y) (⊖x) f0 f3 f2 f1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl hny hnx hneq hsum h2ny h2nyx))
  · -- (y, z) via (f0, f2, f3, f1)
    exact Or.inr (Or.inr (diamond_walk16 G y z f0 f2 f3 f1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl hy hz heq_yz hyz h2y h2yz'))
  · -- (-z, -y) via (f0, f1, f3, f2)
    have hnz : ⊖z ≠ 𝟎 := fun h => hz (eq_zero_of_neg_eq_zero G h)
    have hny : ⊖y ≠ 𝟎 := fun h => hy (eq_zero_of_neg_eq_zero G h)
    have hneq : ⊖z ≠ ⊖y := fun h => heq_yz (by have := congrArg G.neg h; rw [neg_neg, neg_neg] at this; exact this.symm)
    have hsum : (⊖z) ⊞ (⊖y) ≠ 𝟎 := fun h => hyz (by
      have h1 := congrArg (fun t => t ⊞ (y ⊞ z)) h
      rw [G.zero_add, G.add_comm y z, G.add_assoc, ← G.add_assoc (⊖y) z y, G.add_comm (⊖y) z,
          G.add_assoc z (⊖y) y, neg_add_cancel, add_zero, neg_add_cancel] at h1
      rw [G.add_comm]; exact h1.symm)
    have h2nz : (⊖z) ⊞ (⊖z) ≠ 𝟎 := fun h => h2z (by
      have h1 := congrArg (fun t => t ⊞ (z ⊞ z)) h
      rw [G.zero_add, G.add_assoc, ← G.add_assoc (⊖z) z z, neg_add_cancel, G.zero_add, neg_add_cancel] at h1
      exact h1.symm)
    have h2nzy : ((⊖z) ⊞ (⊖z)) ⊞ (⊖y) ≠ 𝟎 := fun h => h2zy' (by
      have h1 := congrArg (fun t => t ⊞ ((z ⊞ z) ⊞ y)) h
      rw [G.zero_add, G.add_comm (z ⊞ z) y, G.add_assoc, ← G.add_assoc (⊖y) y (z ⊞ z),
          neg_add_cancel, G.zero_add, G.add_assoc, ← G.add_assoc (⊖z) z z, neg_add_cancel,
          G.zero_add, neg_add_cancel] at h1
      rw [G.add_comm]; exact h1.symm)
    exact Or.inr (Or.inr (diamond_walk16 G (⊖z) (⊖y) f0 f1 f3 f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl hnz hny hneq hsum h2nz h2nzy))
  · -- (z, x) via (f0, f3, f1, f2)
    exact Or.inr (Or.inr (diamond_walk16 G z x f0 f3 f1 f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl hz hx heq_zx hzx h2z h2zx'))
  · -- (-x, -z) via (f0, f2, f1, f3)
    have hnx : ⊖x ≠ 𝟎 := fun h => hx (eq_zero_of_neg_eq_zero G h)
    have hnz : ⊖z ≠ 𝟎 := fun h => hz (eq_zero_of_neg_eq_zero G h)
    have hneq : ⊖x ≠ ⊖z := fun h => heq_zx (by have := congrArg G.neg h; rw [neg_neg, neg_neg] at this; exact this.symm)
    have hsum : (⊖x) ⊞ (⊖z) ≠ 𝟎 := fun h => hzx (by
      have h1 := congrArg (fun t => t ⊞ (z ⊞ x)) h
      rw [G.zero_add, G.add_comm z x, G.add_assoc, ← G.add_assoc (⊖z) x z, G.add_comm (⊖z) x,
          G.add_assoc x (⊖z) z, neg_add_cancel, add_zero, neg_add_cancel] at h1
      rw [G.add_comm]; exact h1.symm)
    have h2nx : (⊖x) ⊞ (⊖x) ≠ 𝟎 := fun h => h2x (by
      have h1 := congrArg (fun t => t ⊞ (x ⊞ x)) h
      rw [G.zero_add, G.add_assoc, ← G.add_assoc (⊖x) x x, neg_add_cancel, G.zero_add, neg_add_cancel] at h1
      exact h1.symm)
    have h2nxz : ((⊖x) ⊞ (⊖x)) ⊞ (⊖z) ≠ 𝟎 := fun h => h2xz' (by
      have h1 := congrArg (fun t => t ⊞ ((x ⊞ x) ⊞ z)) h
      rw [G.zero_add, G.add_comm (x ⊞ x) z, G.add_assoc, ← G.add_assoc (⊖z) z (x ⊞ x),
          neg_add_cancel, G.zero_add, G.add_assoc, ← G.add_assoc (⊖x) x x, neg_add_cancel,
          G.zero_add, neg_add_cancel] at h1
      rw [G.add_comm]; exact h1.symm)
    exact Or.inr (Or.inr (diamond_walk16 G (⊖x) (⊖z) f0 f2 f1 f3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl hnx hnz hneq hsum h2nx h2nxz))

#print axioms abelian_voltage_K4_has_C4_or_C8_or_C16

end Alg
end SprintAbelianVoltageK4
