/-
  AbelianVoltageDyadicBarbell.lean (Sprint Day 3 — General Barbell Theorem)
  =========================================================================
  Universal, non-asymptotic topological theorem for abelian voltage covers of
  ARBITRARY base graphs containing a barbell subgraph B(a, b, d):

    Theorem (abelian_voltage_barbell_has_cycle):
      For ANY abelian group (G, +, 0, -) (finite or infinite, arbitrary rank and torsion),
      ANY a >= 3, b >= 3, d >= 1, and ANY voltage assignment (x, y) in G^2:
      The abelian voltage cover BarbellLift G a b d x y ALWAYS contains a simple cycle
      of length in {a, b, a + b + 2*d, 2*(a + b + 2*d)}.

    Corollary (abelian_voltage_dyadic_barbell_has_pow2_cycle):
      Whenever a = 2^r (r >= 2), b = 2^s (s >= 2), and a + b + 2*d = 2^t,
      EVERY abelian voltage cover of ANY base graph containing B(a, b, d)
      contains a simple cycle of power-of-2 length in {2^r, 2^s, 2^t, 2^(t+1)}.

  Zero Mathlib imports; pure Lean 4 kernel proof; verified with lean4checker --fresh.
-/

namespace SprintAbelianVoltageDyadicBarbell

class AddAbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_zero : ∀ a : G, add a zero = a
  add_left_neg : ∀ a : G, add (neg a) a = zero
  add_comm : ∀ a b : G, add a b = add b a

scoped notation "𝟘" => AddAbGroup.zero
scoped infixl:65 " ⊞ " => AddAbGroup.add
scoped prefix:75 "⊟ " => AddAbGroup.neg

private theorem dpos {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h := by split <;> first | rfl | exact absurd h ‹_›
private theorem dneg {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h := by split <;> first | exact absurd ‹_› h | rfl

variable {G : Type} [AddAbGroup G]

theorem add_left_cancel {a b c : G} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊟ a) ⊞ (a ⊞ b) = (⊟ a) ⊞ (a ⊞ c) := congrArg (AddAbGroup.add (⊟ a)) h
  rw [← AddAbGroup.add_assoc, ← AddAbGroup.add_assoc, AddAbGroup.add_left_neg,
      AddAbGroup.zero_add, AddAbGroup.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [AddAbGroup.add_comm a c, AddAbGroup.add_comm b c] at h
  exact add_left_cancel h

/-! ### Base Barbell Graph B(a, b, d) and its Abelian Voltage Cover -/

inductive BaseV (a b d : Nat) where
  | c1 : Fin a → BaseV a b d
  | mid : Fin (d - 1) → BaseV a b d
  | c2 : Fin b → BaseV a b d
  deriving DecidableEq

/-- Directed adjacency in B(a, b, d) ×_{(x,y)} G. -/
def BarbellDirAdj {a b d : Nat} (x y : G) (u v : BaseV a b d × G) : Prop :=
  match u, v with
  | (BaseV.c1 i, g), (BaseV.c1 j, h) =>
      (i.val + 1 = j.val ∧ h = g) ∨
      (i.val = a - 1 ∧ j.val = 0 ∧ h = g ⊞ x)
  | (BaseV.c2 i, g), (BaseV.c2 j, h) =>
      (i.val + 1 = j.val ∧ h = g) ∨
      (i.val = b - 1 ∧ j.val = 0 ∧ h = g ⊞ y)
  | (BaseV.c1 i, g), (BaseV.c2 j, h) =>
      d = 1 ∧ i.val = 0 ∧ j.val = 0 ∧ h = g
  | (BaseV.c1 i, g), (BaseV.mid j, h) =>
      2 ≤ d ∧ i.val = 0 ∧ j.val = 0 ∧ h = g
  | (BaseV.mid i, g), (BaseV.mid j, h) =>
      i.val + 1 = j.val ∧ h = g
  | (BaseV.mid i, g), (BaseV.c2 j, h) =>
      2 ≤ d ∧ i.val = d - 2 ∧ j.val = 0 ∧ h = g
  | _, _ => False

def BarbellAdj {a b d : Nat} (x y : G) (u v : BaseV a b d × G) : Prop :=
  BarbellDirAdj x y u v ∨ BarbellDirAdj x y v u

theorem BarbellAdj_symm {a b d : Nat} (x y : G) {u v : BaseV a b d × G}
    (h : BarbellAdj x y u v) : BarbellAdj x y v u := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

def HasSimpleCycle (a b d : Nat) (x y : G) (L : Nat) : Prop :=
  ∃ f : Fin L → BaseV a b d × G,
    (∀ i j : Fin L, i ≠ j → f i ≠ f j) ∧
    (∀ i : Fin L, BarbellAdj x y (f i)
      (f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))

/-! ### Case 1 & 2: Trivial lift of C1 (when x = 0) or C2 (when y = 0) -/

theorem cycle_C1_of_x_zero {a b d : Nat} (ha : 3 ≤ a) (x y : G) (hx : x = 𝟘) :
    HasSimpleCycle a b d x y a := by
  refine ⟨fun i => (BaseV.c1 i, 𝟘), ?_, ?_⟩
  · intro i j hij heq
    exact hij (BaseV.c1.inj (congrArg Prod.fst heq))
  · intro i
    left; dsimp [BarbellDirAdj]
    by_cases hlast : i.val = a - 1
    · right
      refine ⟨hlast, ?_, ?_⟩
      · have h1 : i.val + 1 = a := by omega
        rw [h1, Nat.mod_self]
      · rw [hx, AddAbGroup.add_zero]
    · left
      exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, rfl⟩

theorem cycle_C2_of_y_zero {a b d : Nat} (hb : 3 ≤ b) (x y : G) (hy : y = 𝟘) :
    HasSimpleCycle a b d x y b := by
  refine ⟨fun i => (BaseV.c2 i, 𝟘), ?_, ?_⟩
  · intro i j hij heq
    exact hij (BaseV.c2.inj (congrArg Prod.fst heq))
  · intro i
    left; dsimp [BarbellDirAdj]
    by_cases hlast : i.val = b - 1
    · right
      refine ⟨hlast, ?_, ?_⟩
      · have h1 : i.val + 1 = b := by omega
        rw [h1, Nat.mod_self]
      · rw [hy, AddAbGroup.add_zero]
    · left
      exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, rfl⟩

/-! ### Path segments along P (forward and backward) -/

def pathFwd {a b d : Nat} (ha : 3 ≤ a) (g : G) (t : Nat) (ht : t < d) : BaseV a b d × G :=
  if h0 : t = 0 then (BaseV.c1 ⟨0, by omega⟩, g)
  else (BaseV.mid ⟨t - 1, by omega⟩, g)

def pathBwd {a b d : Nat} (hb : 3 ≤ b) (g : G) (t : Nat) (ht : t < d) : BaseV a b d × G :=
  if h0 : t = 0 then (BaseV.c2 ⟨0, by omega⟩, g)
  else (BaseV.mid ⟨d - 1 - t, by omega⟩, g)

theorem pathFwd_step {a b d : Nat} (ha : 3 ≤ a) (x y g : G) (t : Nat) (ht : t + 1 < d) :
    BarbellAdj x y (pathFwd (b := b) ha g t (by omega)) (pathFwd (b := b) ha g (t + 1) ht) := by
  left; unfold pathFwd
  by_cases h0 : t = 0
  · subst h0
    rw [dpos (by omega), dneg (by omega)]
    dsimp [BarbellDirAdj]; exact ⟨by omega, rfl, rfl, rfl⟩
  · rw [dneg h0, dneg (by omega)]
    dsimp [BarbellDirAdj]; exact ⟨by omega, rfl⟩

theorem pathFwd_end {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 1 ≤ d) (x y g : G) :
    BarbellAdj x y (pathFwd (b := b) (d := d) ha g (d - 1) (by omega)) (BaseV.c2 ⟨0, by omega⟩, g) := by
  left; unfold pathFwd
  by_cases h0 : d - 1 = 0
  · rw [dpos (by omega)]; dsimp [BarbellDirAdj]; exact ⟨by omega, rfl, rfl, rfl⟩
  · rw [dneg h0]; dsimp [BarbellDirAdj]; exact ⟨by omega, by omega, rfl, rfl⟩

theorem pathBwd_step {a b d : Nat} (hb : 3 ≤ b) (x y g : G) (t : Nat) (ht : t + 1 < d) :
    BarbellAdj x y (pathBwd (a := a) hb g t (by omega)) (pathBwd (a := a) hb g (t + 1) ht) := by
  right; unfold pathBwd
  by_cases h0 : t = 0
  · subst h0
    rw [dneg (by omega : ¬ (0 + 1 = 0)), dpos (rfl : (0 : Nat) = 0)]
    dsimp [BarbellDirAdj]; exact ⟨by omega, by omega, rfl, rfl⟩
  · rw [dneg (by omega : ¬ (t + 1 = 0)), dneg h0]
    dsimp [BarbellDirAdj]; exact ⟨by omega, rfl⟩

theorem pathBwd_end {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 1 ≤ d) (x y g : G) :
    BarbellAdj x y (pathBwd (a := a) (d := d) hb g (d - 1) (by omega)) (BaseV.c1 ⟨0, by omega⟩, g) := by
  right; unfold pathBwd
  by_cases h0 : d - 1 = 0
  · rw [dpos (by omega)]; dsimp [BarbellDirAdj]; exact ⟨by omega, rfl, rfl, rfl⟩
  · rw [dneg h0]; dsimp [BarbellDirAdj]; exact ⟨by omega, rfl, by omega, rfl⟩

/-! ### Case 3a: x ⊞ y = 0 and x ≠ 0 -> simple cycle of length a + d + b + d -/

def walkSumPos {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (x : G)
    (i : Fin (a + d + b + d)) : BaseV a b d × G :=
  if h1 : i.val < a then (BaseV.c1 ⟨i.val, h1⟩, 𝟘)
  else if h2 : i.val < a + d then pathFwd ha x (i.val - a) (by omega)
  else if h3 : i.val < a + d + b then (BaseV.c2 ⟨i.val - (a + d), by omega⟩, x)
  else pathBwd hb 𝟘 (i.val - (a + d + b)) (by omega)

noncomputable def invSumPos {a b d : Nat} (x : G) (v : BaseV a b d × G) : Nat :=
  open Classical in
  match v with
  | (BaseV.c1 k, g) => if g = 𝟘 then k.val else a
  | (BaseV.mid k, g) => if g = x then a + 1 + k.val else a + d + b + (d - 1 - k.val)
  | (BaseV.c2 k, g) => if g = x then a + d + k.val else a + d + b

theorem invSumPos_left {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (x : G) (hx : x ≠ 𝟘)
    (i : Fin (a + d + b + d)) : invSumPos x (walkSumPos ha hb x i) = i.val := by
  classical
  unfold walkSumPos
  by_cases h1 : i.val < a
  · rw [dpos (by omega)]; simp [invSumPos]
  · rw [dneg h1]
    by_cases h2 : i.val < a + d
    · rw [dpos (by omega)]; unfold pathFwd
      by_cases h0 : i.val - a = 0
      · rw [dpos (by omega)]; simp [invSumPos, hx]; omega
      · rw [dneg h0]; simp [invSumPos]; omega
    · rw [dneg h2]
      by_cases h3 : i.val < a + d + b
      · rw [dpos (by omega)]; simp [invSumPos]; omega
      · rw [dneg h3]; unfold pathBwd
        by_cases h0 : i.val - (a + d + b) = 0
        · rw [dpos (by omega)]; simp [invSumPos, Ne.symm hx]; omega
        · rw [dneg h0]; simp [invSumPos, Ne.symm hx]; omega

theorem cycle_sum_pos {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 1 ≤ d)
    (x y : G) (hx : x ≠ 𝟘) (hxy : x ⊞ y = 𝟘) :
    HasSimpleCycle a b d x y (a + d + b + d) := by
  refine ⟨walkSumPos ha hb x, ?_, ?_⟩
  · intro i j hij heq
    apply hij; apply Fin.ext
    have h := congrArg (invSumPos x) heq
    rw [invSumPos_left ha hb x hx i, invSumPos_left ha hb x hx j] at h
    exact h
  · intro i
    let L := a + d + b + d
    let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    show BarbellAdj x y (walkSumPos ha hb x i) (walkSumPos ha hb x nxt)
    by_cases h1 : i.val + 1 < a
    · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      unfold walkSumPos
      rw [dpos (by omega), dpos (by omega)]
      · left; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
    · by_cases h1e : i.val + 1 = a
      · have hnxt : nxt.val = a := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h1e]
        unfold walkSumPos
        rw [dpos (by omega), dneg (by omega),
            dpos (by omega)]
        · unfold pathFwd; rw [dpos (by omega)]
          · left; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, (AddAbGroup.zero_add x).symm⟩
      · by_cases h2 : i.val + 1 < a + d
        · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          unfold walkSumPos
          rw [dneg (by omega), dpos (by omega),
              dneg (by omega), dpos (by omega)]
          · have hstep := pathFwd_step (b := b) (d := d) ha x y x (i.val - a) (by omega)
            have heq_idx : nxt.val - a = (i.val - a) + 1 := by omega
            simp only [heq_idx]; exact hstep
        · by_cases h2e : i.val + 1 = a + d
          · have hnxt : nxt.val = a + d := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h2e]
            unfold walkSumPos
            rw [dneg (by omega), dpos (by omega),
                dneg (by omega), dneg (by omega),
                dpos (by omega)]
            · have hidx : i.val - a = d - 1 := by omega
              have h0 : nxt.val - (a + d) = 0 := by omega
              simpa [hidx, h0] using pathFwd_end ha hb hd x y x
          · by_cases h3 : i.val + 1 < a + d + b
            · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              unfold walkSumPos
              rw [dneg (by omega), dneg (by omega),
                  dpos (by omega),
                  dneg (by omega), dneg (by omega),
                  dpos (by omega)]
              · left; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
            · by_cases h3e : i.val + 1 = a + d + b
              · have hnxt : nxt.val = a + d + b := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h3e]
                unfold walkSumPos
                rw [dneg (by omega), dneg (by omega),
                    dpos (by omega),
                    dneg (by omega), dneg (by omega),
                    dneg (by omega)]
                · unfold pathBwd; rw [dpos (by omega)]
                  · left; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, hxy.symm⟩
              · by_cases h4 : i.val + 1 < L
                · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt h4
                  unfold walkSumPos
                  rw [dneg (by omega), dneg (by omega),
                      dneg (by omega),
                      dneg (by omega), dneg (by omega),
                      dneg (by omega)]
                  have hstep := pathBwd_step (a := a) (d := d) hb x y 𝟘 (i.val - (a + d + b)) (by omega)
                  have heq_idx : nxt.val - (a + d + b) = (i.val - (a + d + b)) + 1 := by omega
                  simp only [heq_idx]; exact hstep
                · have hnxt : nxt.val = 0 := by
                    have hlast : i.val + 1 = L := by omega
                    rw [show nxt.val = (i.val + 1) % L from rfl, hlast, Nat.mod_self]
                  unfold walkSumPos
                  rw [dneg (by omega), dneg (by omega),
                      dneg (by omega), dpos (by omega)]
                  · have hidx : i.val - (a + d + b) = d - 1 := by omega
                    simpa [hidx, hnxt] using pathBwd_end ha hb hd x y 𝟘

/-! ### Case 3b: x = y and x ≠ 0 -> simple cycle of length a + d + b + d -/

def walkSumNeg {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (x : G)
    (i : Fin (a + d + b + d)) : BaseV a b d × G :=
  if h1 : i.val < a then (BaseV.c1 ⟨i.val, h1⟩, 𝟘)
  else if h2 : i.val < a + d then pathFwd ha x (i.val - a) (by omega)
  else if h3 : i.val < a + d + b then
    if h0 : i.val = a + d then (BaseV.c2 ⟨0, by omega⟩, x)
    else (BaseV.c2 ⟨b - (i.val - (a + d)), by omega⟩, 𝟘)
  else pathBwd hb 𝟘 (i.val - (a + d + b)) (by omega)

noncomputable def invSumNeg {a b d : Nat} (x : G) (v : BaseV a b d × G) : Nat :=
  open Classical in
  match v with
  | (BaseV.c1 k, g) => if g = 𝟘 then k.val else a
  | (BaseV.mid k, g) => if g = x then a + 1 + k.val else a + d + b + (d - 1 - k.val)
  | (BaseV.c2 k, g) =>
      if g = x then a + d
      else if k.val = 0 then a + d + b
      else a + d + (b - k.val)

theorem invSumNeg_left {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (x : G) (hx : x ≠ 𝟘)
    (i : Fin (a + d + b + d)) : invSumNeg x (walkSumNeg ha hb x i) = i.val := by
  classical
  unfold walkSumNeg
  by_cases h1 : i.val < a
  · rw [dpos (by omega)]; simp [invSumNeg]
  · rw [dneg h1]
    by_cases h2 : i.val < a + d
    · rw [dpos (by omega)]; unfold pathFwd
      by_cases h0 : i.val - a = 0
      · rw [dpos (by omega)]; simp [invSumNeg, hx]; omega
      · rw [dneg h0]; simp [invSumNeg]; omega
    · rw [dneg h2]
      by_cases h3 : i.val < a + d + b
      · rw [dpos (by omega)]
        by_cases h0 : i.val = a + d
        · rw [dpos h0]; simp [invSumNeg]; omega
        · rw [dneg h0]; simp [invSumNeg, Ne.symm hx]
          have hnz : b - (i.val - (a + d)) ≠ 0 := by omega
          split <;> omega
      · rw [dneg h3]; unfold pathBwd
        by_cases h0 : i.val - (a + d + b) = 0
        · rw [dpos (by omega)]; simp [invSumNeg, Ne.symm hx]; omega
        · rw [dneg h0]; simp [invSumNeg, Ne.symm hx]; omega

theorem cycle_sum_neg {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 1 ≤ d)
    (x y : G) (hx : x ≠ 𝟘) (hxy : x = y) :
    HasSimpleCycle a b d x y (a + d + b + d) := by
  refine ⟨walkSumNeg ha hb x, ?_, ?_⟩
  · intro i j hij heq
    apply hij; apply Fin.ext
    have h := congrArg (invSumNeg x) heq
    rw [invSumNeg_left ha hb x hx i, invSumNeg_left ha hb x hx j] at h
    exact h
  · intro i
    let L := a + d + b + d
    let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    show BarbellAdj x y (walkSumNeg ha hb x i) (walkSumNeg ha hb x nxt)
    by_cases h1 : i.val + 1 < a
    · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      unfold walkSumNeg
      rw [dpos (by omega), dpos (by omega)]
      · left; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
    · by_cases h1e : i.val + 1 = a
      · have hnxt : nxt.val = a := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h1e]
        unfold walkSumNeg
        rw [dpos (by omega), dneg (by omega),
            dpos (by omega)]
        · unfold pathFwd; rw [dpos (by omega)]
          · left; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, (AddAbGroup.zero_add x).symm⟩
      · by_cases h2 : i.val + 1 < a + d
        · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          unfold walkSumNeg
          rw [dneg (by omega), dpos (by omega),
              dneg (by omega), dpos (by omega)]
          · have hstep := pathFwd_step (b := b) (d := d) ha x y x (i.val - a) (by omega)
            have heq_idx : nxt.val - a = (i.val - a) + 1 := by omega
            simp only [heq_idx]; exact hstep
        · by_cases h2e : i.val + 1 = a + d
          · have hnxt : nxt.val = a + d := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h2e]
            unfold walkSumNeg
            rw [dneg (by omega), dpos (by omega),
                dneg (by omega), dneg (by omega),
                dpos (by omega), dpos hnxt]
            · have hidx : i.val - a = d - 1 := by omega
              simpa [hidx] using pathFwd_end ha hb hd x y x
          · by_cases h3a : i.val = a + d
            · have hnxt : nxt.val = a + d + 1 := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega)]; omega
              unfold walkSumNeg
              rw [dneg (by omega), dneg (by omega),
                  dpos (by omega), dpos h3a,
                  dneg (by omega), dneg (by omega),
                  dpos (by omega), dneg (by omega : nxt.val ≠ a + d)]
              · right; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, by rw [AddAbGroup.zero_add, hxy]⟩
            · by_cases h3 : i.val + 1 < a + d + b
              · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                unfold walkSumNeg
                rw [dneg (by omega), dneg (by omega),
                    dpos (by omega), dneg h3a,
                    dneg (by omega), dneg (by omega),
                    dpos (by omega), dneg (by omega : nxt.val ≠ a + d)]
                · right; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
              · by_cases h3e : i.val + 1 = a + d + b
                · have hnxt : nxt.val = a + d + b := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h3e]
                  unfold walkSumNeg
                  rw [dneg (by omega), dneg (by omega),
                      dpos (by omega), dneg h3a,
                      dneg (by omega), dneg (by omega),
                      dneg (by omega)]
                  · unfold pathBwd; rw [dpos (by omega)]
                    · right; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
                · by_cases h4 : i.val + 1 < L
                  · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt h4
                    unfold walkSumNeg
                    rw [dneg (by omega), dneg (by omega),
                        dneg (by omega),
                        dneg (by omega), dneg (by omega),
                        dneg (by omega)]
                    have hstep := pathBwd_step (a := a) (d := d) hb x y 𝟘 (i.val - (a + d + b)) (by omega)
                    have heq_idx : nxt.val - (a + d + b) = (i.val - (a + d + b)) + 1 := by omega
                    simp only [heq_idx]; exact hstep
                  · have hnxt : nxt.val = 0 := by
                      have hlast : i.val + 1 = L := by omega
                      rw [show nxt.val = (i.val + 1) % L from rfl, hlast, Nat.mod_self]
                    unfold walkSumNeg
                    rw [dneg (by omega), dneg (by omega),
                        dneg (by omega), dpos (by omega)]
                    · have hidx : i.val - (a + d + b) = d - 1 := by omega
                      simpa [hidx, hnxt] using pathBwd_end ha hb hd x y 𝟘

/-! ### Case 4: x ≠ 0, y ≠ 0, x ≠ y, x ⊞ y ≠ 0 -> commutator cycle of length 2*(a+d+b+d) -/

def walkComm {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (x y : G)
    (i : Fin ((a + d + b + d) + (a + d + b + d))) : BaseV a b d × G :=
  let M := a + d + b + d
  if h1 : i.val < a then (BaseV.c1 ⟨i.val, h1⟩, 𝟘)
  else if h2 : i.val < a + d then pathFwd ha x (i.val - a) (by omega)
  else if h3 : i.val < a + d + b then (BaseV.c2 ⟨i.val - (a + d), by omega⟩, x)
  else if h4 : i.val < M then pathBwd hb (x ⊞ y) (i.val - (a + d + b)) (by omega)
  else if h5 : i.val < M + a then
    if h0 : i.val = M then (BaseV.c1 ⟨0, by omega⟩, x ⊞ y)
    else (BaseV.c1 ⟨a - (i.val - M), by omega⟩, y)
  else if h6 : i.val < M + a + d then pathFwd ha y (i.val - (M + a)) (by omega)
  else if h7 : i.val < M + a + d + b then
    if h0 : i.val = M + a + d then (BaseV.c2 ⟨0, by omega⟩, y)
    else (BaseV.c2 ⟨b - (i.val - (M + a + d)), by omega⟩, 𝟘)
  else pathBwd hb 𝟘 (i.val - (M + a + d + b)) (by omega)

noncomputable def invComm {a b d : Nat} (x y : G) (v : BaseV a b d × G) : Nat :=
  open Classical in
  let M := a + d + b + d
  match v with
  | (BaseV.c1 k, g) =>
      if g = 𝟘 then k.val
      else if g = x then a
      else if g = x ⊞ y then M
      else if k.val = 0 then M + a
      else M + (a - k.val)
  | (BaseV.mid k, g) =>
      if g = x then a + 1 + k.val
      else if g = x ⊞ y then a + d + b + (d - 1 - k.val)
      else if g = y then M + a + 1 + k.val
      else M + a + d + b + (d - 1 - k.val)
  | (BaseV.c2 k, g) =>
      if g = x then a + d + k.val
      else if g = x ⊞ y then a + d + b
      else if g = y then M + a + d
      else if k.val = 0 then M + a + d + b
      else M + a + d + (b - k.val)

theorem invComm_left {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (x y : G)
    (hx : x ≠ 𝟘) (hy : y ≠ 𝟘) (hxy : x ≠ y) (hsum : x ⊞ y ≠ 𝟘)
    (hxy_x : x ⊞ y ≠ x) (hxy_y : x ⊞ y ≠ y)
    (i : Fin ((a + d + b + d) + (a + d + b + d))) :
    invComm x y (walkComm ha hb x y i) = i.val := by
  classical
  let M := a + d + b + d
  unfold walkComm; dsimp only
  by_cases h1 : i.val < a
  · rw [dpos (by omega)]; simp [invComm]
  · rw [dneg h1]
    by_cases h2 : i.val < a + d
    · rw [dpos (by omega)]; unfold pathFwd
      by_cases h0 : i.val - a = 0
      · rw [dpos (by omega)]; simp [invComm, hx]; omega
      · rw [dneg h0]; simp [invComm]; omega
    · rw [dneg h2]
      by_cases h3 : i.val < a + d + b
      · rw [dpos (by omega)]; simp [invComm]; omega
      · rw [dneg h3]
        by_cases h4 : i.val < M
        · rw [dpos (by omega)]; unfold pathBwd
          by_cases h0 : i.val - (a + d + b) = 0
          · rw [dpos (by omega)]; simp [invComm, hxy_x]; omega
          · rw [dneg h0]; simp [invComm, hxy_x]; omega
        · rw [dneg h4]
          by_cases h5 : i.val < M + a
          · rw [dpos (by omega)]
            by_cases h0 : i.val = M
            · rw [dpos h0]; simp [invComm, hsum, hxy_x]; omega
            · rw [dneg h0]; simp [invComm, hy, Ne.symm hxy, Ne.symm hxy_y]
              have hnz : a - (i.val - M) ≠ 0 := by omega
              split <;> omega
          · rw [dneg h5]
            by_cases h6 : i.val < M + a + d
            · rw [dpos (by omega)]; unfold pathFwd
              by_cases h0 : i.val - (M + a) = 0
              · rw [dpos (by omega)]; simp [invComm, hy, Ne.symm hxy, Ne.symm hxy_y]; omega
              · rw [dneg h0]; simp [invComm, Ne.symm hxy, Ne.symm hxy_y]; omega
            · rw [dneg h6]
              by_cases h7 : i.val < M + a + d + b
              · rw [dpos (by omega)]
                by_cases h0 : i.val = M + a + d
                · rw [dpos h0]; simp [invComm, Ne.symm hxy, Ne.symm hxy_y]; omega
                · rw [dneg h0]; simp [invComm, Ne.symm hx, Ne.symm hsum, Ne.symm hy]
                  have hnz : b - (i.val - (M + a + d)) ≠ 0 := by omega
                  split <;> omega
              · rw [dneg h7]; unfold pathBwd
                by_cases h0 : i.val - (M + a + d + b) = 0
                · rw [dpos (by omega)]; simp [invComm, Ne.symm hx, Ne.symm hsum, Ne.symm hy]; omega
                · rw [dneg h0]; simp [invComm, Ne.symm hx, Ne.symm hsum, Ne.symm hy]; omega

theorem cycle_comm {a b d : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 1 ≤ d)
    (x y : G) (hx : x ≠ 𝟘) (hy : y ≠ 𝟘) (hxy_ne : x ≠ y) (hsum_ne : x ⊞ y ≠ 𝟘) :
    HasSimpleCycle a b d x y ((a + d + b + d) + (a + d + b + d)) := by
  have hxy_x : x ⊞ y ≠ x := fun h => hy (add_left_cancel (h.trans (AddAbGroup.add_zero x).symm))
  have hxy_y : x ⊞ y ≠ y := fun h => hx (add_right_cancel (h.trans (AddAbGroup.zero_add y).symm))
  refine ⟨walkComm ha hb x y, ?_, ?_⟩
  · intro i j hij heq
    apply hij; apply Fin.ext
    have h := congrArg (invComm x y) heq
    rw [invComm_left ha hb x y hx hy hxy_ne hsum_ne hxy_x hxy_y i,
        invComm_left ha hb x y hx hy hxy_ne hsum_ne hxy_x hxy_y j] at h
    exact h
  · intro i
    let M := a + d + b + d
    let L := M + M
    let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    show BarbellAdj x y (walkComm ha hb x y i) (walkComm ha hb x y nxt)
    by_cases h1 : i.val + 1 < a
    · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      unfold walkComm; dsimp only
      rw [dpos (by omega), dpos (by omega)]
      · left; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
    · by_cases h1e : i.val + 1 = a
      · have hnxt : nxt.val = a := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h1e]
        unfold walkComm; dsimp only
        rw [dpos (by omega), dneg (by omega), dpos (by omega)]
        · unfold pathFwd; rw [dpos (by omega)]
          · left; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, (AddAbGroup.zero_add x).symm⟩
      · by_cases h2 : i.val + 1 < a + d
        · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          unfold walkComm; dsimp only
          rw [dneg (by omega), dpos (by omega),
              dneg (by omega), dpos (by omega)]
          · have hstep := pathFwd_step (b := b) (d := d) ha x y x (i.val - a) (by omega)
            have heq_idx : nxt.val - a = (i.val - a) + 1 := by omega
            simp only [heq_idx]; exact hstep
        · by_cases h2e : i.val + 1 = a + d
          · have hnxt : nxt.val = a + d := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h2e]
            unfold walkComm; dsimp only
            rw [dneg (by omega), dpos (by omega),
                dneg (by omega), dneg (by omega),
                dpos (by omega)]
            · have hidx : i.val - a = d - 1 := by omega
              have h0 : nxt.val - (a + d) = 0 := by omega
              simpa [hidx, h0] using pathFwd_end ha hb hd x y x
          · by_cases h3 : i.val + 1 < a + d + b
            · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              unfold walkComm; dsimp only
              rw [dneg (by omega), dneg (by omega),
                  dpos (by omega),
                  dneg (by omega), dneg (by omega),
                  dpos (by omega)]
              · left; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
            · by_cases h3e : i.val + 1 = a + d + b
              · have hnxt : nxt.val = a + d + b := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h3e]
                unfold walkComm; dsimp only
                rw [dneg (by omega), dneg (by omega),
                    dpos (by omega),
                    dneg (by omega), dneg (by omega),
                    dneg (by omega), dpos (by omega)]
                · unfold pathBwd; rw [dpos (by omega)]
                  · left; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, rfl⟩
              · by_cases h4 : i.val + 1 < M
                · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                  unfold walkComm; dsimp only
                  rw [dneg (by omega), dneg (by omega),
                      dneg (by omega), dpos (by omega),
                      dneg (by omega), dneg (by omega),
                      dneg (by omega), dpos (by omega)]
                  · have hstep := pathBwd_step (a := a) (d := d) hb x y (x ⊞ y) (i.val - (a + d + b)) (by omega)
                    have heq_idx : nxt.val - (a + d + b) = (i.val - (a + d + b)) + 1 := by omega
                    simp only [heq_idx]; exact hstep
                · by_cases h4e : i.val + 1 = M
                  · have hnxt : nxt.val = M := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h4e]
                    unfold walkComm; dsimp only
                    rw [dneg (by omega), dneg (by omega),
                        dneg (by omega), dpos (by omega),
                        dneg (by omega), dneg (by omega),
                        dneg (by omega), dneg (by omega),
                        dpos (by omega), dpos hnxt]
                    · have hidx : i.val - (a + d + b) = d - 1 := by omega
                      simpa [hidx] using pathBwd_end ha hb hd x y (x ⊞ y)
                  · by_cases h5a : i.val = M
                    · have hnxt : nxt.val = M + 1 := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega)]; omega
                      unfold walkComm; dsimp only
                      rw [dneg (by omega), dneg (by omega),
                          dneg (by omega), dneg (by omega),
                          dpos (by omega), dpos h5a,
                          dneg (by omega), dneg (by omega),
                          dneg (by omega), dneg (by omega),
                          dpos (by omega), dneg (by omega : nxt.val ≠ M)]
                      · right; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, AddAbGroup.add_comm x y⟩
                    · by_cases h5 : i.val + 1 < M + a
                      · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                        unfold walkComm; dsimp only
                        rw [dneg (by omega), dneg (by omega),
                            dneg (by omega), dneg (by omega),
                            dpos (by omega), dneg h5a,
                            dneg (by omega), dneg (by omega),
                            dneg (by omega), dneg (by omega),
                            dpos (by omega), dneg (by omega : nxt.val ≠ M)]
                        · right; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
                      · by_cases h5e : i.val + 1 = M + a
                        · have hnxt : nxt.val = M + a := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h5e]
                          unfold walkComm; dsimp only
                          rw [dneg (by omega), dneg (by omega),
                              dneg (by omega), dneg (by omega),
                              dpos (by omega), dneg h5a,
                              dneg (by omega), dneg (by omega),
                              dneg (by omega), dneg (by omega),
                              dneg (by omega), dpos (by omega)]
                          · unfold pathFwd; rw [dpos (by omega)]
                            · right; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
                        · by_cases h6 : i.val + 1 < M + a + d
                          · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                            unfold walkComm; dsimp only
                            rw [dneg (by omega), dneg (by omega),
                                dneg (by omega), dneg (by omega),
                                dneg (by omega), dpos (by omega),
                                dneg (by omega), dneg (by omega),
                                dneg (by omega), dneg (by omega),
                                dneg (by omega), dpos (by omega)]
                            · have hstep := pathFwd_step (b := b) (d := d) ha x y y (i.val - (M + a)) (by omega)
                              have heq_idx : nxt.val - (a + d + b + d + a) = (i.val - (a + d + b + d + a)) + 1 := by omega
                              simp only [heq_idx]; exact hstep
                          · by_cases h6e : i.val + 1 = M + a + d
                            · have hnxt : nxt.val = M + a + d := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h6e]
                              unfold walkComm; dsimp only
                              rw [dneg (by omega), dneg (by omega),
                                  dneg (by omega), dneg (by omega),
                                  dneg (by omega), dpos (by omega),
                                  dneg (by omega), dneg (by omega),
                                  dneg (by omega), dneg (by omega),
                                  dneg (by omega), dneg (by omega),
                                  dpos (by omega), dpos hnxt]
                              · have hidx : i.val - (a + d + b + d + a) = d - 1 := by omega
                                simpa [hidx] using pathFwd_end ha hb hd x y y
                            · by_cases h7a : i.val = M + a + d
                              · have hnxt : nxt.val = M + a + d + 1 := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega)]; omega
                                unfold walkComm; dsimp only
                                rw [dneg (by omega), dneg (by omega),
                                    dneg (by omega), dneg (by omega),
                                    dneg (by omega), dneg (by omega),
                                    dpos (by omega), dpos h7a,
                                    dneg (by omega), dneg (by omega),
                                    dneg (by omega), dneg (by omega),
                                    dneg (by omega), dneg (by omega),
                                    dpos (by omega), dneg (by omega : nxt.val ≠ M + a + d)]
                                · right; dsimp [BarbellDirAdj]; right; exact ⟨by omega, rfl, (AddAbGroup.zero_add y).symm⟩
                              · by_cases h7 : i.val + 1 < M + a + d + b
                                · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                                  unfold walkComm; dsimp only
                                  rw [dneg (by omega), dneg (by omega),
                                      dneg (by omega), dneg (by omega),
                                      dneg (by omega), dneg (by omega),
                                      dpos (by omega), dneg h7a,
                                      dneg (by omega), dneg (by omega),
                                      dneg (by omega), dneg (by omega),
                                      dneg (by omega), dneg (by omega),
                                      dpos (by omega), dneg (by omega : nxt.val ≠ M + a + d)]
                                  · right; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
                                · by_cases h7e : i.val + 1 = M + a + d + b
                                  · have hnxt : nxt.val = M + a + d + b := by rw [show nxt.val = (i.val + 1) % L from rfl, Nat.mod_eq_of_lt (by omega), h7e]
                                    unfold walkComm; dsimp only
                                    rw [dneg (by omega), dneg (by omega),
                                        dneg (by omega), dneg (by omega),
                                        dneg (by omega), dneg (by omega),
                                        dpos (by omega), dneg h7a,
                                        dneg (by omega), dneg (by omega),
                                        dneg (by omega), dneg (by omega),
                                        dneg (by omega), dneg (by omega),
                                        dneg (by omega)]
                                    · unfold pathBwd; rw [dpos (by omega)]
                                      · right; dsimp [BarbellDirAdj]; left; exact ⟨by omega, rfl⟩
                                  · by_cases h8 : i.val + 1 < L
                                    · have hnxt : nxt.val = i.val + 1 := Nat.mod_eq_of_lt h8
                                      unfold walkComm; dsimp only
                                      rw [dneg (by omega), dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega)]
                                      have hstep := pathBwd_step (a := a) (d := d) hb x y 𝟘 (i.val - (M + a + d + b)) (by omega)
                                      have heq_idx : nxt.val - (a + d + b + d + a + d + b) = (i.val - (a + d + b + d + a + d + b)) + 1 := by omega
                                      simp only [heq_idx]; exact hstep
                                    · have hnxt : nxt.val = 0 := by
                                        have hlast : i.val + 1 = L := by omega
                                        rw [show nxt.val = (i.val + 1) % L from rfl, hlast, Nat.mod_self]
                                      unfold walkComm; dsimp only
                                      rw [dneg (by omega), dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega), dneg (by omega),
                                          dneg (by omega), dpos (by omega)]
                                      · have hidx : i.val - (a + d + b + d + a + d + b) = d - 1 := by omega
                                        simpa [hidx, hnxt] using pathBwd_end ha hb hd x y 𝟘

/-! ### Main Universal Barbell Theorem & Dyadic Corollary -/

theorem abelian_voltage_barbell_has_cycle {a b d : Nat}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 1 ≤ d) (x y : G) :
    HasSimpleCycle a b d x y a ∨
    HasSimpleCycle a b d x y b ∨
    HasSimpleCycle a b d x y (a + d + b + d) ∨
    HasSimpleCycle a b d x y ((a + d + b + d) + (a + d + b + d)) := by
  by_cases hx : x = 𝟘
  · exact Or.inl (cycle_C1_of_x_zero ha x y hx)
  by_cases hy : y = 𝟘
  · exact Or.inr (Or.inl (cycle_C2_of_y_zero hb x y hy))
  by_cases hsum : x ⊞ y = 𝟘
  · exact Or.inr (Or.inr (Or.inl (cycle_sum_pos ha hb hd x y hx hsum)))
  by_cases hxy : x = y
  · exact Or.inr (Or.inr (Or.inl (cycle_sum_neg ha hb hd x y hx hxy)))
  exact Or.inr (Or.inr (Or.inr (cycle_comm ha hb hd x y hx hy hxy hsum)))

/-- Dyadic Barbell Corollary: If a = 2^r, b = 2^s (r, s >= 2) and a + b + 2d = 2^t,
    then EVERY abelian voltage cover of ANY graph containing B(a, b, d) contains
    a simple power-of-2 cycle of length in {2^r, 2^s, 2^t, 2^(t+1)}. -/
theorem abelian_voltage_dyadic_barbell_has_pow2_cycle {r s t d : Nat}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 1 ≤ d)
    (ht : 2 ^ r + d + 2 ^ s + d = 2 ^ t) (x y : G) :
    ∃ k : Nat, 2 ≤ k ∧ HasSimpleCycle (2 ^ r) (2 ^ s) d x y (2 ^ k) := by
  have ha4 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega : 0 < 2) hr
  have hb4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) hs
  have ha : 3 ≤ 2 ^ r := by omega
  have hb : 3 ≤ 2 ^ s := by omega
  have ht2 : 2 ≤ t := by
    by_cases hlt : t ≤ 1
    · have hpow : 2 ^ t ≤ 2 := Nat.pow_le_pow_right (by omega : 0 < 2) hlt
      omega
    · exact Nat.lt_of_not_le hlt
  rcases abelian_voltage_barbell_has_cycle ha hb hd x y with h1 | h2 | h3 | h4
  · exact ⟨r, hr, h1⟩
  · exact ⟨s, hs, h2⟩
  · exact ⟨t, ht2, ht ▸ h3⟩
  · refine ⟨t + 1, by omega, ?_⟩
    have h2t : (2 ^ r + d + 2 ^ s + d) + (2 ^ r + d + 2 ^ s + d) = 2 ^ (t + 1) := by
      rw [ht, Nat.pow_succ, Nat.mul_two]
    exact h2t ▸ h4

#print axioms abelian_voltage_barbell_has_cycle
#print axioms abelian_voltage_dyadic_barbell_has_pow2_cycle

end SprintAbelianVoltageDyadicBarbell
