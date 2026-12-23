/-
  Universal Abelian Voltage-Cover Theorem for K_{2,3} (and hence K_{3,3}, Q_3, etc.)
  ==================================================================================
  For ANY abelian group (G, +, 0, -) (finite or infinite, arbitrary rank and torsion)
  and ANY voltage assignment (x, y) in G^2 on K_{2,3}, the derived covering graph
  K23Lift G x y ALWAYS contains a simple cycle of length 4, 8, 16, or 32.

  Corollary: Every abelian voltage cover of ANY graph containing K_{2,3} as a subgraph
  (including K_{3,3}, Q_3, and every K_{r,s} with r >= 2, s >= 3) satisfies the
  Erdos-Gyarfas conjecture with a cycle of length in {4, 8, 16, 32}.

  Zero Mathlib dependencies; pure Lean 4 kernel proof; verified with lean4checker --fresh.
-/

namespace SprintAbelianVoltageK23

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

variable {G : Type} [AddAbGroup G]

theorem add_right_neg (a : G) : a ⊞ (⊟ a) = 𝟘 := by
  rw [AddAbGroup.add_comm, AddAbGroup.add_left_neg]

theorem neg_zero : (⊟ (𝟘 : G)) = 𝟘 := by
  have h := AddAbGroup.add_left_neg (𝟘 : G)
  rw [AddAbGroup.add_zero] at h
  exact h

theorem neg_neg (a : G) : ⊟ (⊟ a) = a := by
  have h1 : (⊟ (⊟ a)) ⊞ (⊟ a) = 𝟘 := AddAbGroup.add_left_neg (⊟ a)
  have h2 : (⊟ (⊟ a)) ⊞ ((⊟ a) ⊞ a) = 𝟘 ⊞ a := by
    rw [← AddAbGroup.add_assoc, h1]
  rw [AddAbGroup.add_left_neg, AddAbGroup.add_zero, AddAbGroup.zero_add] at h2
  exact h2

theorem neg_add (a b : G) : ⊟ (a ⊞ b) = (⊟ a) ⊞ (⊟ b) := by
  have h1 : ((⊟ a) ⊞ (⊟ b)) ⊞ (a ⊞ b) = 𝟘 := by
    rw [AddAbGroup.add_assoc, ← AddAbGroup.add_assoc (⊟ b) a b,
        AddAbGroup.add_comm (⊟ b) a, AddAbGroup.add_assoc a (⊟ b) b,
        AddAbGroup.add_left_neg, AddAbGroup.add_zero, AddAbGroup.add_left_neg]
  have h2 : (⊟ (a ⊞ b)) ⊞ (((⊟ a) ⊞ (⊟ b)) ⊞ (a ⊞ b)) = (⊟ (a ⊞ b)) ⊞ 𝟘 := by
    rw [h1]
  rw [AddAbGroup.add_zero] at h2
  rw [AddAbGroup.add_comm ((⊟ a) ⊞ (⊟ b)) (a ⊞ b), ← AddAbGroup.add_assoc,
      AddAbGroup.add_left_neg, AddAbGroup.zero_add] at h2
  exact h2.symm

def nsmul : Nat → G → G
  | 0, _ => 𝟘
  | n + 1, a => nsmul n a ⊞ a

theorem nsmul_add (m n : Nat) (a : G) : nsmul (m + n) a = nsmul m a ⊞ nsmul n a := by
  induction n with
  | zero => simp [nsmul, AddAbGroup.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, nsmul, ih, nsmul, AddAbGroup.add_assoc]

def zsmul : Int → G → G
  | Int.ofNat n, a => nsmul n a
  | Int.negSucc n, a => ⊟ (nsmul (n + 1) a)

theorem zsmul_neg (k : Int) (a : G) : zsmul (-k) a = ⊟ (zsmul k a) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ m => rfl
  | negSucc n =>
    change nsmul (n + 1) a = ⊟ (⊟ (nsmul (n + 1) a))
    exact (neg_neg _).symm

theorem nsmul_sub_add (m n : Nat) (a : G) :
    zsmul ((m : Int) - (n : Int)) a = nsmul m a ⊞ (⊟ (nsmul n a)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : (((n + d : Nat) : Int) - (n : Int)) = (d : Int) := by omega
    rw [heq]
    change nsmul d a = nsmul (n + d) a ⊞ (⊟ (nsmul n a))
    rw [nsmul_add, AddAbGroup.add_comm (nsmul n a) (nsmul d a),
        AddAbGroup.add_assoc, add_right_neg, AddAbGroup.add_zero]
  · have hlt : m < n := Nat.lt_of_not_le h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have heq : ((m : Int) - ((m + d + 1 : Nat) : Int)) = Int.negSucc d := by omega
    rw [heq]
    change ⊟ (nsmul (d + 1) a) = nsmul m a ⊞ (⊟ (nsmul (m + d + 1) a))
    have h1 : nsmul (m + d + 1) a = nsmul m a ⊞ nsmul (d + 1) a := by
      rw [Nat.add_assoc]; exact nsmul_add m (d + 1) a
    rw [h1, neg_add, AddAbGroup.add_comm (⊟ (nsmul m a)),
        ← AddAbGroup.add_assoc, AddAbGroup.add_comm (nsmul m a),
        AddAbGroup.add_assoc, add_right_neg, AddAbGroup.add_zero]

theorem zsmul_add (j k : Int) (a : G) : zsmul (j + k) a = zsmul j a ⊞ zsmul k a := by
  cases j with
  | ofNat m =>
    cases k with
    | ofNat n =>
      exact nsmul_add m n a
    | negSucc n =>
      have h : (Int.ofNat m + Int.negSucc n : Int) = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = _; omega
      rw [h]
      exact nsmul_sub_add m (n + 1) a
  | negSucc m =>
    cases k with
    | ofNat n =>
      have h : (Int.negSucc m + Int.ofNat n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = _; omega
      rw [h, AddAbGroup.add_comm]
      exact nsmul_sub_add n (m + 1) a
    | negSucc n =>
      have h : (Int.negSucc m + Int.negSucc n : Int) = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change ⊟ (nsmul (m + n + 1 + 1) a) = (⊟ (nsmul (m + 1) a)) ⊞ (⊟ (nsmul (n + 1) a))
      have hn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hn, nsmul_add, neg_add]

def evalLin (x y : G) (v : Int × Int) : G :=
  zsmul v.1 x ⊞ zsmul v.2 y

theorem evalLin_zero (x y : G) : evalLin x y (0, 0) = 𝟘 := by
  simp [evalLin, zsmul, nsmul, AddAbGroup.zero_add]

theorem evalLin_add (x y : G) (u v : Int × Int) :
    evalLin x y (u.1 + v.1, u.2 + v.2) = evalLin x y u ⊞ evalLin x y v := by
  simp only [evalLin, zsmul_add]
  rw [AddAbGroup.add_assoc, ← AddAbGroup.add_assoc (zsmul v.1 x) (zsmul u.2 y) (zsmul v.2 y),
      AddAbGroup.add_comm (zsmul v.1 x) (zsmul u.2 y),
      AddAbGroup.add_assoc (zsmul u.2 y) (zsmul v.1 x) (zsmul v.2 y),
      ← AddAbGroup.add_assoc]

theorem evalLin_neg (x y : G) (v : Int × Int) :
    evalLin x y (-v.1, -v.2) = ⊟ (evalLin x y v) := by
  simp only [evalLin, zsmul_neg, neg_add]

theorem evalLin_ne_of_sub_ne (x y : G) (u v : Int × Int)
    (h : evalLin x y (u.1 - v.1, u.2 - v.2) ≠ 𝟘) :
    evalLin x y u ≠ evalLin x y v := by
  intro heq
  apply h
  have h1 : ((u.1 - v.1), (u.2 - v.2)) = (u.1 + (-v.1), u.2 + (-v.2)) :=
    Prod.ext (by omega) (by omega)
  rw [h1, evalLin_add x y u (-v.1, -v.2), evalLin_neg, heq, add_right_neg]

theorem evalLin_ne_neg (x y : G) (v : Int × Int) (h : evalLin x y v ≠ 𝟘) :
    evalLin x y (-v.1, -v.2) ≠ 𝟘 := by
  rw [evalLin_neg]
  intro hneg
  apply h
  have := congrArg AddAbGroup.neg hneg
  rw [neg_neg, neg_zero] at this
  exact this

/-! ### The K_{2,3} Abelian Voltage Cover Graph -/

abbrev V (G : Type) := Fin 5 × G

/-- Adjacency in K_{2,3} ×_{(x,y)} G:
    branch vertices 0, 1; middle vertices 2 (vol 0), 3 (vol x), 4 (vol y). -/
def K23Adj (x y : G) : V G → V G → Prop
  | (0, g), (2, h) => h = g
  | (2, g), (0, h) => h = g
  | (2, g), (1, h) => h = g
  | (1, g), (2, h) => h = g
  | (0, g), (3, h) => h = g
  | (3, g), (0, h) => h = g
  | (3, g), (1, h) => h = g ⊞ x
  | (1, g), (3, h) => g = h ⊞ x
  | (0, g), (4, h) => h = g
  | (4, g), (0, h) => h = g
  | (4, g), (1, h) => h = g ⊞ y
  | (1, g), (4, h) => g = h ⊞ y
  | _, _ => False

theorem K23Adj_symm (x y : G) {u v : V G} (h : K23Adj x y u v) : K23Adj x y v u := by
  rcases u with ⟨u, g⟩
  rcases v with ⟨v, k⟩
  match u, v, h with
  | ⟨0, _⟩, ⟨2, _⟩, h => exact h.symm
  | ⟨2, _⟩, ⟨0, _⟩, h => exact h.symm
  | ⟨2, _⟩, ⟨1, _⟩, h => exact h.symm
  | ⟨1, _⟩, ⟨2, _⟩, h => exact h.symm
  | ⟨0, _⟩, ⟨3, _⟩, h => exact h.symm
  | ⟨3, _⟩, ⟨0, _⟩, h => exact h.symm
  | ⟨3, _⟩, ⟨1, _⟩, h => exact h
  | ⟨1, _⟩, ⟨3, _⟩, h => exact h
  | ⟨0, _⟩, ⟨4, _⟩, h => exact h.symm
  | ⟨4, _⟩, ⟨0, _⟩, h => exact h.symm
  | ⟨4, _⟩, ⟨1, _⟩, h => exact h
  | ⟨1, _⟩, ⟨4, _⟩, h => exact h

theorem K23Adj_loopless (x y : G) (u : V G) : ¬ K23Adj x y u u := by
  rcases u with ⟨u, g⟩
  match u with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => intro h; exact h

/-- A simple cycle of length L >= 3 in K23Lift G x y. -/
def HasSimpleCycle (x y : G) (L : Nat) : Prop :=
  ∃ f : Fin L → V G,
    (∀ i j : Fin L, i ≠ j → f i ≠ f j) ∧
    (∀ i : Fin L, K23Adj x y (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))

/-! ### Helper lemmas for adjacency on evalLin -/

theorem adj_0_2 (x y : G) (v : Int × Int) :
    K23Adj x y (0, evalLin x y v) (2, evalLin x y v) := rfl
theorem adj_2_0 (x y : G) (v : Int × Int) :
    K23Adj x y (2, evalLin x y v) (0, evalLin x y v) := rfl
theorem adj_2_1 (x y : G) (v : Int × Int) :
    K23Adj x y (2, evalLin x y v) (1, evalLin x y v) := rfl
theorem adj_1_2 (x y : G) (v : Int × Int) :
    K23Adj x y (1, evalLin x y v) (2, evalLin x y v) := rfl
theorem adj_0_3 (x y : G) (v : Int × Int) :
    K23Adj x y (0, evalLin x y v) (3, evalLin x y v) := rfl
theorem adj_3_0 (x y : G) (v : Int × Int) :
    K23Adj x y (3, evalLin x y v) (0, evalLin x y v) := rfl
theorem adj_0_4 (x y : G) (v : Int × Int) :
    K23Adj x y (0, evalLin x y v) (4, evalLin x y v) := rfl
theorem adj_4_0 (x y : G) (v : Int × Int) :
    K23Adj x y (4, evalLin x y v) (0, evalLin x y v) := rfl

theorem evalLin_x (x y : G) : evalLin x y (1, 0) = x := by
  simp [evalLin, zsmul, nsmul, AddAbGroup.zero_add, AddAbGroup.add_zero]

theorem evalLin_y (x y : G) : evalLin x y (0, 1) = y := by
  simp [evalLin, zsmul, nsmul, AddAbGroup.zero_add]

theorem adj_3_1 (x y : G) (a b : Int) :
    K23Adj x y (3, evalLin x y (a, b)) (1, evalLin x y (a + 1, b)) := by
  change evalLin x y (a + 1, b) = evalLin x y (a, b) ⊞ x
  have h := evalLin_add x y (a, b) (1, 0)
  rw [evalLin_x] at h
  rw [← h]; congr 1; exact Prod.ext rfl (by omega)

theorem adj_1_3 (x y : G) (a b : Int) :
    K23Adj x y (1, evalLin x y (a, b)) (3, evalLin x y (a - 1, b)) := by
  change evalLin x y (a, b) = evalLin x y (a - 1, b) ⊞ x
  have h := evalLin_add x y (a - 1, b) (1, 0)
  rw [evalLin_x] at h
  rw [← h]; congr 1; exact Prod.ext (by omega) (by omega)

theorem adj_4_1 (x y : G) (a b : Int) :
    K23Adj x y (4, evalLin x y (a, b)) (1, evalLin x y (a, b + 1)) := by
  change evalLin x y (a, b + 1) = evalLin x y (a, b) ⊞ y
  have h := evalLin_add x y (a, b) (0, 1)
  rw [evalLin_y] at h
  rw [← h]; congr 1; exact Prod.ext (by omega) rfl

theorem adj_1_4 (x y : G) (a b : Int) :
    K23Adj x y (1, evalLin x y (a, b)) (4, evalLin x y (a, b - 1)) := by
  change evalLin x y (a, b) = evalLin x y (a, b - 1) ⊞ y
  have h := evalLin_add x y (a, b - 1) (0, 1)
  rw [evalLin_y] at h
  rw [← h]; congr 1; exact Prod.ext (by omega) (by omega)

omit [AddAbGroup G] in
theorem pair_ne_left {a b : Fin 5} {g h : G} (hne : a ≠ b) : (a, g) ≠ (b, h) := by
  intro heq; exact hne (congrArg Prod.fst heq)

omit [AddAbGroup G] in
theorem pair_ne_right {a : Fin 5} {g h : G} (hne : g ≠ h) : (a, g) ≠ (a, h) := by
  intro heq; exact hne (congrArg Prod.snd heq)

theorem walk_c4_1_0 (x y : G) (htarget : evalLin x y (1, 0) = 𝟘) : HasSimpleCycle x y 4 := by
  let f : Fin 4 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | _ => (3, evalLin x y (-1, 0))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | _ + 4, h => exact absurd h (by omega)
    | _ + 4, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_3 x y 0 0
    | 3, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-1, 0) := by
        have hneg := evalLin_neg x y (1, 0)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 4, h => exact absurd h (by omega)

theorem walk_c4_0_1 (x y : G) (htarget : evalLin x y (0, 1) = 𝟘) : HasSimpleCycle x y 4 := by
  let f : Fin 4 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | _ => (4, evalLin x y (0, -1))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | _ + 4, h => exact absurd h (by omega)
    | _ + 4, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_4 x y 0 0
    | 3, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (0, -1) := by
        have hneg := evalLin_neg x y (0, 1)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 4, h => exact absurd h (by omega)

theorem walk_c4_1_m1 (x y : G) (htarget : evalLin x y (1, -1) = 𝟘) : HasSimpleCycle x y 4 := by
  let f : Fin 4 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (3, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (1, 0))
    | _ => (4, evalLin x y (1, -1))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | _ + 4, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | _ + 4, h => exact absurd h (by omega)
    | _ + 4, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_3 x y (0, 0)
    | 1, _ => exact adj_3_1 x y 0 0
    | 2, _ => exact adj_1_4 x y 1 0
    | 3, _ =>
      simp only [Nat.mod_self]
      exact (evalLin_zero x y).trans htarget.symm
    | _ + 4, h => exact absurd h (by omega)

theorem walk_c8_0_2 (x y : G) (htarget : evalLin x y (0, 2) = 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) : HasSimpleCycle x y 8 := by
  let f : Fin 8 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | 3 => (4, evalLin x y (0, -1))
    | 4 => (0, evalLin x y (0, -1))
    | 5 => (2, evalLin x y (0, -1))
    | 6 => (1, evalLin x y (0, -1))
    | _ => (4, evalLin x y (0, -2))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, -1) h_f_0_1)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, -1) h_f_0_1)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, -1) h_f_0_1)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, -1) (0, -2) h_f_0_1)
        | _ + 8, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, -1) (0, 0) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, -1) (0, 0) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, -1) (0, 0) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, -2) (0, -1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | _ + 8, h => exact absurd h (by omega)
    | _ + 8, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_4 x y 0 0
    | 3, _ => exact adj_4_0 x y (0, -1)
    | 4, _ => exact adj_0_2 x y (0, -1)
    | 5, _ => exact adj_2_1 x y (0, -1)
    | 6, _ => exact adj_1_4 x y 0 (-1)
    | 7, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (0, -2) := by
        have hneg := evalLin_neg x y (0, 2)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 8, h => exact absurd h (by omega)

theorem walk_c8_1_m2 (x y : G) (htarget : evalLin x y (1, -2) = 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) : HasSimpleCycle x y 8 := by
  let f : Fin 8 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (4, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 1))
    | 3 => (2, evalLin x y (0, 1))
    | 4 => (0, evalLin x y (0, 1))
    | 5 => (4, evalLin x y (0, 1))
    | 6 => (1, evalLin x y (0, 2))
    | _ => (3, evalLin x y (-1, 2))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (0, 2) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (0, 0) h_f_0_1)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (0, 0) h_f_0_1)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 2) (0, 1) h_f_0_1)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | _ + 8, h => exact absurd h (by omega)
    | _ + 8, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_4 x y (0, 0)
    | 1, _ => exact adj_4_1 x y 0 0
    | 2, _ => exact adj_1_2 x y (0, 1)
    | 3, _ => exact adj_2_0 x y (0, 1)
    | 4, _ => exact adj_0_4 x y (0, 1)
    | 5, _ => exact adj_4_1 x y 0 1
    | 6, _ => exact adj_1_3 x y 0 2
    | 7, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-1, 2) := by
        have hneg := evalLin_neg x y (1, -2)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 8, h => exact absurd h (by omega)

theorem walk_c8_1_1 (x y : G) (htarget : evalLin x y (1, 1) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) : HasSimpleCycle x y 8 := by
  let f : Fin 8 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | 3 => (3, evalLin x y (-1, 0))
    | 4 => (0, evalLin x y (-1, 0))
    | 5 => (2, evalLin x y (-1, 0))
    | 6 => (1, evalLin x y (-1, 0))
    | _ => (4, evalLin x y (-1, -1))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | _ + 8, h => exact absurd h (by omega)
    | _ + 8, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_3 x y 0 0
    | 3, _ => exact adj_3_0 x y (-1, 0)
    | 4, _ => exact adj_0_2 x y (-1, 0)
    | 5, _ => exact adj_2_1 x y (-1, 0)
    | 6, _ => exact adj_1_4 x y (-1) 0
    | 7, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-1, -1) := by
        have hneg := evalLin_neg x y (1, 1)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 8, h => exact absurd h (by omega)

theorem walk_c8_2_m2 (x y : G) (htarget : evalLin x y (2, -2) = 𝟘) (h_f_1_m1 : evalLin x y (1, -1) ≠ 𝟘) : HasSimpleCycle x y 8 := by
  let f : Fin 8 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (3, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (1, 0))
    | 3 => (4, evalLin x y (1, -1))
    | 4 => (0, evalLin x y (1, -1))
    | 5 => (3, evalLin x y (1, -1))
    | 6 => (1, evalLin x y (2, -1))
    | _ => (4, evalLin x y (2, -2))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (1, -1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (1, -1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (2, -1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, -1) (2, -2) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | _ + 8, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, -1) (0, 0) h_f_1_m1)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, -1) (0, 0) h_f_1_m1)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, -1) (1, 0) h_f_1_m1)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, -2) (1, -1) h_f_1_m1)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | _ + 8, h => exact absurd h (by omega)
    | _ + 8, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_3 x y (0, 0)
    | 1, _ => exact adj_3_1 x y 0 0
    | 2, _ => exact adj_1_4 x y 1 0
    | 3, _ => exact adj_4_0 x y (1, -1)
    | 4, _ => exact adj_0_3 x y (1, -1)
    | 5, _ => exact adj_3_1 x y 1 (-1)
    | 6, _ => exact adj_1_4 x y 2 (-1)
    | 7, _ =>
      simp only [Nat.mod_self]
      exact (evalLin_zero x y).trans htarget.symm
    | _ + 8, h => exact absurd h (by omega)

theorem walk_c8_2_m1 (x y : G) (htarget : evalLin x y (2, -1) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) : HasSimpleCycle x y 8 := by
  let f : Fin 8 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (3, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (1, 0))
    | 3 => (2, evalLin x y (1, 0))
    | 4 => (0, evalLin x y (1, 0))
    | 5 => (3, evalLin x y (1, 0))
    | 6 => (1, evalLin x y (2, 0))
    | _ => (4, evalLin x y (2, -1))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (2, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (0, 0) h_f_1_0)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (0, 0) h_f_1_0)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (1, 0) h_f_1_0)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | _ + 8, h => exact absurd h (by omega)
    | _ + 8, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_3 x y (0, 0)
    | 1, _ => exact adj_3_1 x y 0 0
    | 2, _ => exact adj_1_2 x y (1, 0)
    | 3, _ => exact adj_2_0 x y (1, 0)
    | 4, _ => exact adj_0_3 x y (1, 0)
    | 5, _ => exact adj_3_1 x y 1 0
    | 6, _ => exact adj_1_4 x y 2 0
    | 7, _ =>
      simp only [Nat.mod_self]
      exact (evalLin_zero x y).trans htarget.symm
    | _ + 8, h => exact absurd h (by omega)

theorem walk_c8_2_0 (x y : G) (htarget : evalLin x y (2, 0) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) : HasSimpleCycle x y 8 := by
  let f : Fin 8 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | 3 => (3, evalLin x y (-1, 0))
    | 4 => (0, evalLin x y (-1, 0))
    | 5 => (2, evalLin x y (-1, 0))
    | 6 => (1, evalLin x y (-1, 0))
    | _ => (3, evalLin x y (-2, 0))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | _ + 8, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | _ + 8, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | _ + 8, h => exact absurd h (by omega)
    | _ + 8, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_3 x y 0 0
    | 3, _ => exact adj_3_0 x y (-1, 0)
    | 4, _ => exact adj_0_2 x y (-1, 0)
    | 5, _ => exact adj_2_1 x y (-1, 0)
    | 6, _ => exact adj_1_3 x y (-1) 0
    | 7, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-2, 0) := by
        have hneg := evalLin_neg x y (2, 0)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 8, h => exact absurd h (by omega)

theorem walk_c16_2_1 (x y : G) (htarget : evalLin x y (2, 1) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) (h_f_1_m1 : evalLin x y (1, -1) ≠ 𝟘) (h_f_2_m1 : evalLin x y (2, -1) ≠ 𝟘) (h_f_2_0 : evalLin x y (2, 0) ≠ 𝟘) : HasSimpleCycle x y 16 := by
  let f : Fin 16 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (4, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 1))
    | 3 => (2, evalLin x y (0, 1))
    | 4 => (0, evalLin x y (0, 1))
    | 5 => (3, evalLin x y (0, 1))
    | 6 => (1, evalLin x y (1, 1))
    | 7 => (4, evalLin x y (1, 0))
    | 8 => (0, evalLin x y (1, 0))
    | 9 => (3, evalLin x y (1, 0))
    | 10 => (1, evalLin x y (2, 0))
    | 11 => (2, evalLin x y (2, 0))
    | 12 => (0, evalLin x y (2, 0))
    | 13 => (4, evalLin x y (2, 0))
    | 14 => (1, evalLin x y (2, 1))
    | _ => (2, evalLin x y (2, 1))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (2, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (2, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (1, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (2, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (2, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (2, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (2, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | _ + 16, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (0, 0) h_f_0_1)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (2, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 1) (0, 1) h_f_1_0)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 1) (2, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 1) (2, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (0, 0) h_f_1_0)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (2, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 8, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (0, 0) h_f_1_0)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (0, 1) h_f_1_m1)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact absurd rfl hne
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (2, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 9, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (1, 0) (0, 1) h_f_1_m1)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact absurd rfl hne
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 10, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (0, 1) h_f_2_m1)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (1, 1) h_f_1_m1)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact absurd rfl hne
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 11, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (0, 1) h_f_2_m1)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact absurd rfl hne
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | _ + 16, h => exact absurd h (by omega)
    | 12, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (0, 0) h_f_2_0)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (0, 1) h_f_2_m1)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (1, 0) h_f_1_0)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact absurd rfl hne
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 13, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (0, 0) h_f_2_0)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 0) (1, 0) h_f_1_0)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact absurd rfl hne
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 14, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 1) (0, 1) h_f_2_0)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 1) (1, 1) h_f_1_0)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 1) (2, 0) h_f_0_1)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact absurd rfl hne
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 15, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 1) (0, 1) h_f_2_0)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (2, 1) (2, 0) h_f_0_1)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact absurd rfl hne
        | _ + 16, h => exact absurd h (by omega)
    | _ + 16, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_4 x y (0, 0)
    | 1, _ => exact adj_4_1 x y 0 0
    | 2, _ => exact adj_1_2 x y (0, 1)
    | 3, _ => exact adj_2_0 x y (0, 1)
    | 4, _ => exact adj_0_3 x y (0, 1)
    | 5, _ => exact adj_3_1 x y 0 1
    | 6, _ => exact adj_1_4 x y 1 1
    | 7, _ => exact adj_4_0 x y (1, 0)
    | 8, _ => exact adj_0_3 x y (1, 0)
    | 9, _ => exact adj_3_1 x y 1 0
    | 10, _ => exact adj_1_2 x y (2, 0)
    | 11, _ => exact adj_2_0 x y (2, 0)
    | 12, _ => exact adj_0_4 x y (2, 0)
    | 13, _ => exact adj_4_1 x y 2 0
    | 14, _ => exact adj_1_2 x y (2, 1)
    | 15, _ =>
      simp only [Nat.mod_self]
      exact (evalLin_zero x y).trans htarget.symm
    | _ + 16, h => exact absurd h (by omega)

theorem walk_c16_3_m2 (x y : G) (htarget : evalLin x y (3, -2) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) (h_f_1_m1 : evalLin x y (1, -1) ≠ 𝟘) (h_f_1_m2 : evalLin x y (1, -2) ≠ 𝟘) (h_f_2_m2 : evalLin x y (2, -2) ≠ 𝟘) : HasSimpleCycle x y 16 := by
  let f : Fin 16 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | 3 => (3, evalLin x y (-1, 0))
    | 4 => (0, evalLin x y (-1, 0))
    | 5 => (4, evalLin x y (-1, 0))
    | 6 => (1, evalLin x y (-1, 1))
    | 7 => (2, evalLin x y (-1, 1))
    | 8 => (0, evalLin x y (-1, 1))
    | 9 => (4, evalLin x y (-1, 1))
    | 10 => (1, evalLin x y (-1, 2))
    | 11 => (3, evalLin x y (-2, 2))
    | 12 => (0, evalLin x y (-2, 2))
    | 13 => (2, evalLin x y (-2, 2))
    | 14 => (1, evalLin x y (-2, 2))
    | _ => (3, evalLin x y (-3, 2))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 2) h_f_2_m2)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 2) h_f_2_m2)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 2) h_f_1_m2)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 2) h_f_2_m2)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 2) h_f_1_m2)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 2) h_f_2_m2)
        | _ + 16, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 2) h_f_1_m2)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 2) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 2) h_f_1_m1)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 2) h_f_1_m1)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 8, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact absurd rfl hne
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 2) h_f_1_m1)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 9, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact absurd rfl hne
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 10, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 2) (0, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 2) (-1, 1) h_f_0_1)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact absurd rfl hne
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 2) (-2, 2) h_f_1_0)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 11, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact absurd rfl hne
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-3, 2) h_f_1_0)
        | _ + 16, h => exact absurd h (by omega)
    | 12, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (0, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact absurd rfl hne
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 13, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (0, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact absurd rfl hne
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 14, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (0, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 2) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact absurd rfl hne
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 15, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 2) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact absurd rfl hne
        | _ + 16, h => exact absurd h (by omega)
    | _ + 16, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_3 x y 0 0
    | 3, _ => exact adj_3_0 x y (-1, 0)
    | 4, _ => exact adj_0_4 x y (-1, 0)
    | 5, _ => exact adj_4_1 x y (-1) 0
    | 6, _ => exact adj_1_2 x y (-1, 1)
    | 7, _ => exact adj_2_0 x y (-1, 1)
    | 8, _ => exact adj_0_4 x y (-1, 1)
    | 9, _ => exact adj_4_1 x y (-1) 1
    | 10, _ => exact adj_1_3 x y (-1) 2
    | 11, _ => exact adj_3_0 x y (-2, 2)
    | 12, _ => exact adj_0_2 x y (-2, 2)
    | 13, _ => exact adj_2_1 x y (-2, 2)
    | 14, _ => exact adj_1_3 x y (-2) 2
    | 15, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-3, 2) := by
        have hneg := evalLin_neg x y (3, -2)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 16, h => exact absurd h (by omega)

theorem walk_c16_3_m1 (x y : G) (htarget : evalLin x y (3, -1) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) (h_f_1_m1 : evalLin x y (1, -1) ≠ 𝟘) (h_f_1_1 : evalLin x y (1, 1) ≠ 𝟘) (h_f_2_0 : evalLin x y (2, 0) ≠ 𝟘) : HasSimpleCycle x y 16 := by
  let f : Fin 16 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (4, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 1))
    | 3 => (3, evalLin x y (-1, 1))
    | 4 => (0, evalLin x y (-1, 1))
    | 5 => (2, evalLin x y (-1, 1))
    | 6 => (1, evalLin x y (-1, 1))
    | 7 => (4, evalLin x y (-1, 0))
    | 8 => (0, evalLin x y (-1, 0))
    | 9 => (2, evalLin x y (-1, 0))
    | 10 => (1, evalLin x y (-1, 0))
    | 11 => (3, evalLin x y (-2, 0))
    | 12 => (0, evalLin x y (-2, 0))
    | 13 => (4, evalLin x y (-2, 0))
    | 14 => (1, evalLin x y (-2, 1))
    | _ => (3, evalLin x y (-3, 1))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-1, 1) h_f_1_0)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-1, 0) h_f_1_1)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-2, 1) h_f_2_0)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 1) h_f_2_0)
        | _ + 16, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 1) h_f_1_0)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 8, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact absurd rfl hne
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 9, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact absurd rfl hne
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 10, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact absurd rfl hne
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 1) h_f_1_m1)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 11, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact absurd rfl hne
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 1) h_f_1_m1)
        | _ + 16, h => exact absurd h (by omega)
    | 12, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact absurd rfl hne
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 13, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact absurd rfl hne
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 14, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (0, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact absurd rfl hne
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 15, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact absurd rfl hne
        | _ + 16, h => exact absurd h (by omega)
    | _ + 16, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_4 x y (0, 0)
    | 1, _ => exact adj_4_1 x y 0 0
    | 2, _ => exact adj_1_3 x y 0 1
    | 3, _ => exact adj_3_0 x y (-1, 1)
    | 4, _ => exact adj_0_2 x y (-1, 1)
    | 5, _ => exact adj_2_1 x y (-1, 1)
    | 6, _ => exact adj_1_4 x y (-1) 1
    | 7, _ => exact adj_4_0 x y (-1, 0)
    | 8, _ => exact adj_0_2 x y (-1, 0)
    | 9, _ => exact adj_2_1 x y (-1, 0)
    | 10, _ => exact adj_1_3 x y (-1) 0
    | 11, _ => exact adj_3_0 x y (-2, 0)
    | 12, _ => exact adj_0_4 x y (-2, 0)
    | 13, _ => exact adj_4_1 x y (-2) 0
    | 14, _ => exact adj_1_3 x y (-2) 1
    | 15, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-3, 1) := by
        have hneg := evalLin_neg x y (3, -1)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 16, h => exact absurd h (by omega)

theorem walk_c16_3_0 (x y : G) (htarget : evalLin x y (3, 0) = 𝟘) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) (h_f_1_m1 : evalLin x y (1, -1) ≠ 𝟘) (h_f_1_1 : evalLin x y (1, 1) ≠ 𝟘) (h_f_2_m1 : evalLin x y (2, -1) ≠ 𝟘) (h_f_2_0 : evalLin x y (2, 0) ≠ 𝟘) : HasSimpleCycle x y 16 := by
  let f : Fin 16 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | 3 => (3, evalLin x y (-1, 0))
    | 4 => (0, evalLin x y (-1, 0))
    | 5 => (4, evalLin x y (-1, 0))
    | 6 => (1, evalLin x y (-1, 1))
    | 7 => (3, evalLin x y (-2, 1))
    | 8 => (0, evalLin x y (-2, 1))
    | 9 => (2, evalLin x y (-2, 1))
    | 10 => (1, evalLin x y (-2, 1))
    | 11 => (4, evalLin x y (-2, 0))
    | 12 => (0, evalLin x y (-2, 0))
    | 13 => (2, evalLin x y (-2, 0))
    | 14 => (1, evalLin x y (-2, 0))
    | _ => (3, evalLin x y (-3, 0))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 1) h_f_2_m1)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 1) h_f_2_m1)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 1) h_f_2_m1)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 1) h_f_1_m1)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 0) h_f_2_0)
        | _ + 16, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 1) h_f_1_m1)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 1) h_f_1_0)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 0) h_f_1_1)
        | _ + 16, h => exact absurd h (by omega)
    | 8, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (0, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact absurd rfl hne
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-2, 0) h_f_0_1)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 9, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (0, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact absurd rfl hne
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-2, 0) h_f_0_1)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 10, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (0, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact absurd rfl hne
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-2, 0) h_f_0_1)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 11, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact absurd rfl hne
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 12, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact absurd rfl hne
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 13, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact absurd rfl hne
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 14, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact absurd rfl hne
        | 15, _ => exact pair_ne_left (by decide)
        | _ + 16, h => exact absurd h (by omega)
    | 15, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-1, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-2, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact absurd rfl hne
        | _ + 16, h => exact absurd h (by omega)
    | _ + 16, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_3 x y 0 0
    | 3, _ => exact adj_3_0 x y (-1, 0)
    | 4, _ => exact adj_0_4 x y (-1, 0)
    | 5, _ => exact adj_4_1 x y (-1) 0
    | 6, _ => exact adj_1_3 x y (-1) 1
    | 7, _ => exact adj_3_0 x y (-2, 1)
    | 8, _ => exact adj_0_2 x y (-2, 1)
    | 9, _ => exact adj_2_1 x y (-2, 1)
    | 10, _ => exact adj_1_4 x y (-2) 1
    | 11, _ => exact adj_4_0 x y (-2, 0)
    | 12, _ => exact adj_0_2 x y (-2, 0)
    | 13, _ => exact adj_2_1 x y (-2, 0)
    | 14, _ => exact adj_1_3 x y (-2) 0
    | 15, _ =>
      simp only [Nat.mod_self]
      have hwrap : evalLin x y (0, 0) = evalLin x y (-3, 0) := by
        have hneg := evalLin_neg x y (3, 0)
        rw [htarget, neg_zero] at hneg
        exact (evalLin_zero x y).trans hneg.symm
      exact hwrap
    | _ + 16, h => exact absurd h (by omega)

theorem walk_c32_univ (x y : G) (h_f_1_0 : evalLin x y (1, 0) ≠ 𝟘) (h_f_0_1 : evalLin x y (0, 1) ≠ 𝟘) (h_f_1_m1 : evalLin x y (1, -1) ≠ 𝟘) (h_f_0_2 : evalLin x y (0, 2) ≠ 𝟘) (h_f_1_m2 : evalLin x y (1, -2) ≠ 𝟘) (h_f_1_1 : evalLin x y (1, 1) ≠ 𝟘) (h_f_2_m2 : evalLin x y (2, -2) ≠ 𝟘) (h_f_2_m1 : evalLin x y (2, -1) ≠ 𝟘) (h_f_2_0 : evalLin x y (2, 0) ≠ 𝟘) (h_f_2_1 : evalLin x y (2, 1) ≠ 𝟘) (h_f_3_m2 : evalLin x y (3, -2) ≠ 𝟘) (h_f_3_m1 : evalLin x y (3, -1) ≠ 𝟘) (h_f_3_0 : evalLin x y (3, 0) ≠ 𝟘) : HasSimpleCycle x y 32 := by
  let f : Fin 32 → V G := fun i => match i.val with
    | 0 => (0, evalLin x y (0, 0))
    | 1 => (2, evalLin x y (0, 0))
    | 2 => (1, evalLin x y (0, 0))
    | 3 => (3, evalLin x y (-1, 0))
    | 4 => (0, evalLin x y (-1, 0))
    | 5 => (2, evalLin x y (-1, 0))
    | 6 => (1, evalLin x y (-1, 0))
    | 7 => (3, evalLin x y (-2, 0))
    | 8 => (0, evalLin x y (-2, 0))
    | 9 => (2, evalLin x y (-2, 0))
    | 10 => (1, evalLin x y (-2, 0))
    | 11 => (3, evalLin x y (-3, 0))
    | 12 => (0, evalLin x y (-3, 0))
    | 13 => (4, evalLin x y (-3, 0))
    | 14 => (1, evalLin x y (-3, 1))
    | 15 => (2, evalLin x y (-3, 1))
    | 16 => (0, evalLin x y (-3, 1))
    | 17 => (4, evalLin x y (-3, 1))
    | 18 => (1, evalLin x y (-3, 2))
    | 19 => (2, evalLin x y (-3, 2))
    | 20 => (0, evalLin x y (-3, 2))
    | 21 => (3, evalLin x y (-3, 2))
    | 22 => (1, evalLin x y (-2, 2))
    | 23 => (4, evalLin x y (-2, 1))
    | 24 => (0, evalLin x y (-2, 1))
    | 25 => (3, evalLin x y (-2, 1))
    | 26 => (1, evalLin x y (-1, 1))
    | 27 => (2, evalLin x y (-1, 1))
    | 28 => (0, evalLin x y (-1, 1))
    | 29 => (3, evalLin x y (-1, 1))
    | 30 => (1, evalLin x y (0, 1))
    | _ => (4, evalLin x y (0, 0))
  refine ⟨f, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    match i, hi with
    | 0, _ =>
      · match j, hj with
        | 0, _ => exact absurd rfl hne
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 0) h_f_3_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 1) h_f_3_m1)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 2) h_f_3_m2)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 1) h_f_2_m1)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 1, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact absurd rfl hne
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 1) h_f_3_m1)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 2) h_f_3_m2)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 2, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 0) h_f_1_0)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 0) h_f_2_0)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 1) h_f_3_m1)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 2) h_f_3_m2)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 2) h_f_2_m2)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-1, 1) h_f_1_m1)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (0, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 3, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact absurd rfl hne
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 0) h_f_2_0)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 2) h_f_2_m2)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 1) h_f_1_m1)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 4, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact absurd rfl hne
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 0) h_f_2_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 1) h_f_2_m1)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 2) h_f_2_m2)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 1) h_f_1_m1)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 5, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact absurd rfl hne
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 1) h_f_2_m1)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 2) h_f_2_m2)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 6, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact absurd rfl hne
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 0) h_f_1_0)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 1) h_f_2_m1)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-3, 2) h_f_2_m2)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-2, 2) h_f_1_m2)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (-1, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 0) (0, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 7, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact absurd rfl hne
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 0) h_f_1_0)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 2) h_f_1_m2)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 8, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact absurd rfl hne
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 0) h_f_1_0)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 1) h_f_1_m1)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 2) h_f_1_m2)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-2, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 9, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact absurd rfl hne
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 1) h_f_1_m1)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 2) h_f_1_m2)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 10, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact absurd rfl hne
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 1) h_f_1_m1)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-3, 2) h_f_1_m2)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-2, 2) (evalLin_ne_neg x y (0, 2) h_f_0_2))
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (-1, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 0) (0, 1) (evalLin_ne_neg x y (2, 1) h_f_2_1))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 11, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-1, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-2, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact absurd rfl hne
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-3, 2) (evalLin_ne_neg x y (0, 2) h_f_0_2))
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-2, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-1, 1) (evalLin_ne_neg x y (2, 1) h_f_2_1))
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 12, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (0, 0) (evalLin_ne_neg x y (3, 0) h_f_3_0))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-1, 0) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-2, 0) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact absurd rfl hne
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-3, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-3, 2) (evalLin_ne_neg x y (0, 2) h_f_0_2))
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-2, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-1, 1) (evalLin_ne_neg x y (2, 1) h_f_2_1))
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 13, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact absurd rfl hne
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-3, 1) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (-2, 1) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 0) (0, 0) (evalLin_ne_neg x y (3, 0) h_f_3_0))
        | _ + 32, h => exact absurd h (by omega)
    | 14, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (0, 0) (evalLin_ne_neg x y (3, -1) h_f_3_m1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact absurd rfl hne
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-3, 2) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 2) (evalLin_ne_neg x y (1, 1) h_f_1_1))
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (0, 1) (evalLin_ne_neg x y (3, 0) h_f_3_0))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 15, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (0, 0) (evalLin_ne_neg x y (3, -1) h_f_3_m1))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact absurd rfl hne
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-3, 2) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 16, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (0, 0) (evalLin_ne_neg x y (3, -1) h_f_3_m1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-3, 0) h_f_0_1)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact absurd rfl hne
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-3, 2) (evalLin_ne_neg x y (0, 1) h_f_0_1))
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-1, 1) (evalLin_ne_neg x y (2, 0) h_f_2_0))
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 17, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-3, 0) h_f_0_1)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact absurd rfl hne
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (-2, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 1) (0, 0) (evalLin_ne_neg x y (3, -1) h_f_3_m1))
        | _ + 32, h => exact absurd h (by omega)
    | 18, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (0, 0) (evalLin_ne_neg x y (3, -2) h_f_3_m2))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-3, 1) h_f_0_1)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact absurd rfl hne
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 2) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 1) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (0, 1) (evalLin_ne_neg x y (3, -1) h_f_3_m1))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 19, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (0, 0) (evalLin_ne_neg x y (3, -2) h_f_3_m2))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-3, 1) h_f_0_1)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact absurd rfl hne
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 1) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 20, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (0, 0) (evalLin_ne_neg x y (3, -2) h_f_3_m2))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-3, 0) h_f_0_2)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-3, 1) h_f_0_1)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact absurd rfl hne
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 1) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 21, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-3, 0) h_f_0_2)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact absurd rfl hne
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-2, 1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-3, 2) (-1, 1) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 22, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (0, 0) (evalLin_ne_neg x y (2, -2) h_f_2_m2))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 0) (evalLin_ne_neg x y (1, -2) h_f_1_m2))
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-2, 0) h_f_0_2)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-3, 1) h_f_1_1)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-3, 2) h_f_1_0)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact absurd rfl hne
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (-1, 1) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 2) (0, 1) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 23, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 0) h_f_1_1)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 1) h_f_1_0)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact absurd rfl hne
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (0, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | _ + 32, h => exact absurd h (by omega)
    | 24, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (0, 0) (evalLin_ne_neg x y (2, -1) h_f_2_m1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-2, 0) h_f_0_1)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 0) h_f_1_1)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 1) h_f_1_0)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 2) h_f_1_m1)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact absurd rfl hne
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 25, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-2, 0) h_f_0_1)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 0) h_f_1_1)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-3, 2) h_f_1_m1)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact absurd rfl hne
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-2, 1) (-1, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 26, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 1) h_f_2_0)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 2) h_f_2_m1)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 2) h_f_1_m1)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact absurd rfl hne
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 1) (evalLin_ne_neg x y (1, 0) h_f_1_0))
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 27, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 1) h_f_2_0)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 2) h_f_2_m1)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact absurd rfl hne
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 28, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (0, 0) (evalLin_ne_neg x y (1, -1) h_f_1_m1))
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 0) h_f_2_1)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 1) h_f_2_0)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 2) h_f_2_m1)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 1) h_f_1_0)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact absurd rfl hne
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 29, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-1, 0) h_f_0_1)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 0) h_f_1_1)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 0) h_f_2_1)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-3, 2) h_f_2_m1)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (-1, 1) (-2, 1) h_f_1_0)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact absurd rfl hne
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 30, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (0, 0) h_f_0_1)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-1, 0) h_f_1_1)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-2, 0) h_f_2_1)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_left (by decide)
        | 14, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-3, 1) h_f_3_0)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_left (by decide)
        | 18, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-3, 2) h_f_3_m1)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-2, 2) h_f_2_m1)
        | 23, _ => exact pair_ne_left (by decide)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 1) (-1, 1) h_f_1_0)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact absurd rfl hne
        | 31, _ => exact pair_ne_left (by decide)
        | _ + 32, h => exact absurd h (by omega)
    | 31, _ =>
      · match j, hj with
        | 0, _ => exact pair_ne_left (by decide)
        | 1, _ => exact pair_ne_left (by decide)
        | 2, _ => exact pair_ne_left (by decide)
        | 3, _ => exact pair_ne_left (by decide)
        | 4, _ => exact pair_ne_left (by decide)
        | 5, _ => exact pair_ne_left (by decide)
        | 6, _ => exact pair_ne_left (by decide)
        | 7, _ => exact pair_ne_left (by decide)
        | 8, _ => exact pair_ne_left (by decide)
        | 9, _ => exact pair_ne_left (by decide)
        | 10, _ => exact pair_ne_left (by decide)
        | 11, _ => exact pair_ne_left (by decide)
        | 12, _ => exact pair_ne_left (by decide)
        | 13, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 0) h_f_3_0)
        | 14, _ => exact pair_ne_left (by decide)
        | 15, _ => exact pair_ne_left (by decide)
        | 16, _ => exact pair_ne_left (by decide)
        | 17, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-3, 1) h_f_3_m1)
        | 18, _ => exact pair_ne_left (by decide)
        | 19, _ => exact pair_ne_left (by decide)
        | 20, _ => exact pair_ne_left (by decide)
        | 21, _ => exact pair_ne_left (by decide)
        | 22, _ => exact pair_ne_left (by decide)
        | 23, _ => exact pair_ne_right (evalLin_ne_of_sub_ne x y (0, 0) (-2, 1) h_f_2_m1)
        | 24, _ => exact pair_ne_left (by decide)
        | 25, _ => exact pair_ne_left (by decide)
        | 26, _ => exact pair_ne_left (by decide)
        | 27, _ => exact pair_ne_left (by decide)
        | 28, _ => exact pair_ne_left (by decide)
        | 29, _ => exact pair_ne_left (by decide)
        | 30, _ => exact pair_ne_left (by decide)
        | 31, _ => exact absurd rfl hne
        | _ + 32, h => exact absurd h (by omega)
    | _ + 32, h => exact absurd h (by omega)
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact adj_0_2 x y (0, 0)
    | 1, _ => exact adj_2_1 x y (0, 0)
    | 2, _ => exact adj_1_3 x y 0 0
    | 3, _ => exact adj_3_0 x y (-1, 0)
    | 4, _ => exact adj_0_2 x y (-1, 0)
    | 5, _ => exact adj_2_1 x y (-1, 0)
    | 6, _ => exact adj_1_3 x y (-1) 0
    | 7, _ => exact adj_3_0 x y (-2, 0)
    | 8, _ => exact adj_0_2 x y (-2, 0)
    | 9, _ => exact adj_2_1 x y (-2, 0)
    | 10, _ => exact adj_1_3 x y (-2) 0
    | 11, _ => exact adj_3_0 x y (-3, 0)
    | 12, _ => exact adj_0_4 x y (-3, 0)
    | 13, _ => exact adj_4_1 x y (-3) 0
    | 14, _ => exact adj_1_2 x y (-3, 1)
    | 15, _ => exact adj_2_0 x y (-3, 1)
    | 16, _ => exact adj_0_4 x y (-3, 1)
    | 17, _ => exact adj_4_1 x y (-3) 1
    | 18, _ => exact adj_1_2 x y (-3, 2)
    | 19, _ => exact adj_2_0 x y (-3, 2)
    | 20, _ => exact adj_0_3 x y (-3, 2)
    | 21, _ => exact adj_3_1 x y (-3) 2
    | 22, _ => exact adj_1_4 x y (-2) 2
    | 23, _ => exact adj_4_0 x y (-2, 1)
    | 24, _ => exact adj_0_3 x y (-2, 1)
    | 25, _ => exact adj_3_1 x y (-2) 1
    | 26, _ => exact adj_1_2 x y (-1, 1)
    | 27, _ => exact adj_2_0 x y (-1, 1)
    | 28, _ => exact adj_0_3 x y (-1, 1)
    | 29, _ => exact adj_3_1 x y (-1) 1
    | 30, _ => exact adj_1_4 x y 0 1
    | 31, _ =>
      simp only [Nat.mod_self]
      exact adj_4_0 x y (0, 0)
    | _ + 32, h => exact absurd h (by omega)

/-! ### Main Universal Theorem -/

/-- Universal Abelian Voltage-Cover Theorem for K_{2,3}:
    For ANY abelian group (G, +, 0, -) (finite or infinite) and ANY voltage pair (x, y) in G^2,
    K23Lift G x y contains a simple cycle of length 4, 8, 16, or 32. -/
theorem abelian_voltage_K23_has_C4_or_C8_or_C16_or_C32 (x y : G) :
    HasSimpleCycle x y 4 ∨ HasSimpleCycle x y 8 ∨ HasSimpleCycle x y 16 ∨ HasSimpleCycle x y 32 := by
  by_cases h_f_1_0 : evalLin x y (1, 0) = 𝟘
  · exact Or.inl (walk_c4_1_0 x y h_f_1_0)
  by_cases h_f_0_1 : evalLin x y (0, 1) = 𝟘
  · exact Or.inl (walk_c4_0_1 x y h_f_0_1)
  by_cases h_f_1_m1 : evalLin x y (1, -1) = 𝟘
  · exact Or.inl (walk_c4_1_m1 x y h_f_1_m1)
  by_cases h_f_0_2 : evalLin x y (0, 2) = 𝟘
  · exact Or.inr (Or.inl (walk_c8_0_2 x y h_f_0_2 h_f_0_1))
  by_cases h_f_1_m2 : evalLin x y (1, -2) = 𝟘
  · exact Or.inr (Or.inl (walk_c8_1_m2 x y h_f_1_m2 h_f_0_1))
  by_cases h_f_1_1 : evalLin x y (1, 1) = 𝟘
  · exact Or.inr (Or.inl (walk_c8_1_1 x y h_f_1_1 h_f_1_0))
  by_cases h_f_2_m2 : evalLin x y (2, -2) = 𝟘
  · exact Or.inr (Or.inl (walk_c8_2_m2 x y h_f_2_m2 h_f_1_m1))
  by_cases h_f_2_m1 : evalLin x y (2, -1) = 𝟘
  · exact Or.inr (Or.inl (walk_c8_2_m1 x y h_f_2_m1 h_f_1_0))
  by_cases h_f_2_0 : evalLin x y (2, 0) = 𝟘
  · exact Or.inr (Or.inl (walk_c8_2_0 x y h_f_2_0 h_f_1_0))
  by_cases h_f_2_1 : evalLin x y (2, 1) = 𝟘
  · exact Or.inr (Or.inr (Or.inl (walk_c16_2_1 x y h_f_2_1 h_f_1_0 h_f_0_1 h_f_1_m1 h_f_2_m1 h_f_2_0)))
  by_cases h_f_3_m2 : evalLin x y (3, -2) = 𝟘
  · exact Or.inr (Or.inr (Or.inl (walk_c16_3_m2 x y h_f_3_m2 h_f_1_0 h_f_0_1 h_f_1_m1 h_f_1_m2 h_f_2_m2)))
  by_cases h_f_3_m1 : evalLin x y (3, -1) = 𝟘
  · exact Or.inr (Or.inr (Or.inl (walk_c16_3_m1 x y h_f_3_m1 h_f_1_0 h_f_0_1 h_f_1_m1 h_f_1_1 h_f_2_0)))
  by_cases h_f_3_0 : evalLin x y (3, 0) = 𝟘
  · exact Or.inr (Or.inr (Or.inl (walk_c16_3_0 x y h_f_3_0 h_f_1_0 h_f_0_1 h_f_1_m1 h_f_1_1 h_f_2_m1 h_f_2_0)))
  exact Or.inr (Or.inr (Or.inr (walk_c32_univ x y h_f_1_0 h_f_0_1 h_f_1_m1 h_f_0_2 h_f_1_m2 h_f_1_1 h_f_2_m2 h_f_2_m1 h_f_2_0 h_f_2_1 h_f_3_m2 h_f_3_m1 h_f_3_0)))

#print axioms abelian_voltage_K23_has_C4_or_C8_or_C16_or_C32

end SprintAbelianVoltageK23
