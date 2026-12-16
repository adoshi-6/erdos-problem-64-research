/-
  BacktrackBridge.lean
  Meet-in-the-Middle Formal Backtracking for Erdos Problem #64 (Regime 3: 3-connected cubic).
  Zero external imports (pure Lean 4 kernel).

  Every proved theorem below is an exact, kernel-verified backward reduction from
  the target `ExistsPow2Cycle` (or an exact forward lemma from minimality).
  We never hide gaps behind `sorry` or `axiom`: the exact remaining bridge
  between the forward frontier and backward frontier is stated explicitly as a
  named proposition (`Bridge_OddDyadicInterval` / `Bridge_Pow2Plus1Overlap`).
-/

namespace BacktrackBridge

/-- A finite simple graph on `n` vertices. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- A list of vertices forms a simple path of length `L` from `u` to `v` in `G`. -/
def IsWalk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => G.adj a b ∧ IsWalk G (b :: rest)

def HasSimpleCycle {n : Nat} (G : SimpleGraph n) (L : Nat) : Prop :=
  L ≥ 3 ∧ ∃ (verts : List (Fin n)),
    verts.length = L ∧
    verts.Nodup ∧
    IsWalk G verts ∧
    ∃ (h0 : verts ≠ []), G.adj (verts.getLast h0) (verts.head h0)

/-- A simple `u`-`v` path of length `L` avoiding the edge `uv` (i.e., in `G - uv`, for `L >= 2`). -/
def HasSimpleUVPath {n : Nat} (G : SimpleGraph n) (u v : Fin n) (L : Nat) : Prop :=
  L ≥ 2 ∧ ∃ (verts : List (Fin n)),
    verts.length = L + 1 ∧
    verts.Nodup ∧
    IsWalk G verts ∧
    ∃ (h0 : verts ≠ []), verts.head h0 = u ∧ verts.getLast h0 = v

/-- The target conclusion of Erdos Problem #64: a simple cycle of length 2^k (k >= 2). -/
def ExistsPow2Cycle {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ k : Nat, k ≥ 2 ∧ HasSimpleCycle G (2 ^ k)

/-- =========================================================================
    BACKWARD STEP B1 (Edge-Path Equivalence):
    A simple u-v path of length 2^k - 1 (k >= 2) across an edge uv in G
    yields a simple cycle of length 2^k in G.
    ========================================================================= -/
theorem backward_B1_path_to_cycle {n : Nat} (G : SimpleGraph n)
    (u v : Fin n) (huv : G.adj u v) (k : Nat) (hk : k ≥ 2)
    (hpath : HasSimpleUVPath G u v (2 ^ k - 1)) :
    ExistsPow2Cycle G := by
  refine ⟨k, hk, ?_⟩
  rcases hpath with ⟨hL2, verts, hlen, hnodup, hwalk, hne, hhead, hlast⟩
  have hpow4 : 2 ^ k ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  refine ⟨by omega, verts, by omega, hnodup, hwalk, hne, ?_⟩
  rw [hlast, hhead]
  exact G.symm u v huv

/-- =========================================================================
    BACKWARD STEP B2 (Dyadic Odd-Interval Sufficiency):
    If for SOME edge uv of G and SOME c >= 2, EVERY odd integer m in [c, 2*c - 1]
    is realized as a simple u-v path length in G - uv, then ExistsPow2Cycle G holds.
    (Survives M14_outlier since it only needs ONE edge; survives non-Hamiltonian
    bipartite + triangle since it only needs ODD lengths!)
    ========================================================================= -/
theorem exists_mersenne_in_dyadic_interval (c : Nat) (hc : c ≥ 2) :
    ∃ k : Nat, k ≥ 2 ∧ c ≤ 2 ^ k - 1 ∧ 2 ^ k - 1 ≤ 2 * c - 1 := by
  -- Induction on c: find the unique k >= 2 with 2^(k-1) <= c < 2^k
  suffices h : ∀ m : Nat, m ≥ 2 → ∃ k : Nat, k ≥ 2 ∧ 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k by
    rcases h c hc with ⟨k, hk, hlo, hhi⟩
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨k, hk, by omega, by omega⟩
  intro m
  induction m with
  | zero => intro h; omega
  | succ j ih =>
    intro h
    by_cases hj : j < 2
    · -- j + 1 = 2: k = 2 gives 2^1 = 2 <= 2 < 4 = 2^2
      refine ⟨2, by omega, by omega, by omega⟩
    · have hj2 : j ≥ 2 := by omega
      rcases ih hj2 with ⟨k, hk, hlo, hhi⟩
      by_cases hlt : j + 1 < 2 ^ k
      · exact ⟨k, hk, by omega, hlt⟩
      · -- j + 1 = 2 ^ k, so choose k + 1
        have heq : j + 1 = 2 ^ k := by omega
        have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 2 ^ k ≥ 4 := by
          have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; omega
        · omega

theorem backward_B2_odd_dyadic_interval {n : Nat} (G : SimpleGraph n)
    (u v : Fin n) (huv : G.adj u v) (c : Nat) (hc : c ≥ 2)
    (hodd : ∀ m : Nat, c ≤ m → m ≤ 2 * c - 1 → m % 2 = 1 → HasSimpleUVPath G u v m) :
    ExistsPow2Cycle G := by
  rcases exists_mersenne_in_dyadic_interval c hc with ⟨k, hk, hlo, hhi⟩
  have hodd_m : (2 ^ k - 1) % 2 = 1 := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.pow_succ, Nat.mul_comm]
    have hge4 : 2 ^ k ≥ 4 := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    omega
  exact backward_B1_path_to_cycle G u v huv k hk (hodd (2 ^ k - 1) hlo hhi hodd_m)

/-- =========================================================================
    BACKWARD STEP B3 (Top-Half Odd Sufficiency):
    If for SOME edge uv with longest path L >= 3, every odd integer in [L/2, L]
    is in S_{G-uv}(u, v), then ExistsPow2Cycle G holds.
    ========================================================================= -/
theorem backward_B3_top_half_odd {n : Nat} (G : SimpleGraph n)
    (u v : Fin n) (huv : G.adj u v) (L : Nat) (hL : L ≥ 3)
    (htop : ∀ m : Nat, L / 2 ≤ m → m ≤ L → m % 2 = 1 → HasSimpleUVPath G u v m) :
    ExistsPow2Cycle G := by
  -- Set c = (L + 1) / 2 >= 2. Then L / 2 <= c and 2 * c - 1 <= L!
  have hc : (L + 1) / 2 ≥ 2 := by omega
  apply backward_B2_odd_dyadic_interval G u v huv ((L + 1) / 2) hc
  intro m hlo hhi hodd
  exact htop m (by omega) (by omega) hodd

/-- =========================================================================
    BACKWARD STEP B4 & B4' (Forward-to-Backward Cycle-Overlap Arithmetic):
    Connects directly to Forward Frontier F3 (Ducoffe-Dumitru Lemma 2.1:
    every edge lies on a cycle of length 2^r + 1, r >= 1).
    1. Equal-length single-edge overlap (a = b, t = 1):
       (2^a + 1) + (2^a + 1) - 2*1 = 2^(a + 1).
    2. General unequal-length path overlap (1 <= a <= b, t = 2^(a - 1) + 1):
       (2^a + 1) + (2^b + 1) - 2*(2^(a - 1) + 1) = 2^b.
    ========================================================================= -/
theorem backward_B4_equal_edge_overlap (a : Nat) (ha : a ≥ 1) :
    (2 ^ a + 1) + (2 ^ a + 1) - 2 * 1 = 2 ^ (a + 1) ∧ a + 1 ≥ 2 := by
  have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

theorem backward_B4_prime_path_overlap (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 2) :
    (2 ^ a + 1) + (2 ^ b + 1) - 2 * (2 ^ (a - 1) + 1) = 2 ^ b := by
  have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    cases a with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.pow_succ, Nat.mul_comm]
  have hge4 : 2 ^ b ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  omega

/-- =========================================================================
    BACKWARD STEP B5 (Graph-Level Triangle-Shortcut Lemma):
    Concrete graph-level realization of B4' (a = 1, t = 2):
    If G has a simple cycle of length 2^b + 1 (b >= 2) whose first three vertices
    x, y, z form a triangle (G.adj x z), then deleting y produces a simple cycle
    of length 2^b in G! (Zero arithmetic-only abstraction: full List/Nodup/IsWalk proof.)
    ========================================================================= -/
theorem backward_B5_triangle_shortcut {n : Nat} (G : SimpleGraph n)
    (b : Nat) (hb : b ≥ 2)
    (x y z : Fin n) (rest : List (Fin n))
    (hxz : G.adj x z)
    (hlen : (x :: y :: z :: rest).length = 2 ^ b + 1)
    (hnodup : (x :: y :: z :: rest).Nodup)
    (hwalk : IsWalk G (x :: y :: z :: rest))
    (hclose : G.adj ((x :: y :: z :: rest).getLast (by simp)) x) :
    ExistsPow2Cycle G := by
  refine ⟨b, hb, ?_⟩
  have hge4 : 2 ^ b ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  -- Extract walk and nodup for `x :: z :: rest`
  have hwalk_z : IsWalk G (z :: rest) := hwalk.2.2
  have hwalk_new : IsWalk G (x :: z :: rest) := ⟨hxz, hwalk_z⟩
  have hnodup_new : (x :: z :: rest).Nodup := by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not, hnodup_y⟩
    rw [List.nodup_cons] at hnodup_y
    rcases hnodup_y with ⟨_, hnodup_z⟩
    rw [List.nodup_cons]
    refine ⟨?_, hnodup_z⟩
    intro hmem
    exact hx_not (List.mem_cons_of_mem y hmem)
  have hlen_new : (x :: z :: rest).length = 2 ^ b := by
    simp only [List.length_cons] at hlen ⊢
    omega
  have hlast_eq : (x :: z :: rest).getLast (by simp) = (x :: y :: z :: rest).getLast (by simp) := by
    cases rest with
    | nil => rfl
    | cons w ws =>
      simp only [List.getLast_cons_cons]
  refine ⟨by omega, x :: z :: rest, hlen_new, hnodup_new, hwalk_new, by simp, ?_⟩
  rw [hlast_eq]
  exact hclose

/-- Abstract symmetric-difference step for B4':
    If G has two cycles of lengths 2^a + 1 and 2^b + 1 (1 <= a, 2 <= b)
    whose XOR produces a simple cycle of length (2^a + 1) + (2^b + 1) - 2*t
    with t = 2^(a - 1) + 1, then ExistsPow2Cycle G holds. -/
theorem backward_B4_prime_to_goal {n : Nat} (G : SimpleGraph n)
    (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 2)
    (hxor : HasSimpleCycle G ((2 ^ a + 1) + (2 ^ b + 1) - 2 * (2 ^ (a - 1) + 1))) :
    ExistsPow2Cycle G := by
  rw [backward_B4_prime_path_overlap a b ha hb] at hxor
  exact ⟨b, hb, hxor⟩

/-- =========================================================================
    EXACT REMAINING BRIDGE PROPOSITIONS (Unproved — Honest Formal Frontier):
    Proving EITHER Bridge_A OR Bridge_B for minimal 3-connected cubic graphs G
    immediately closes Regime 3 (and by Theorem 4, all cubic graphs) with 0 sorry!
    ========================================================================= -/
def Bridge_OddDyadicInterval {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ u v : Fin n, G.adj u v ∧ ∃ c : Nat, c ≥ 2 ∧
    ∀ m : Nat, c ≤ m → m ≤ 2 * c - 1 → m % 2 = 1 → HasSimpleUVPath G u v m

def Bridge_Pow2Plus1Overlap {n : Nat} (G : SimpleGraph n) : Prop :=
  (∃ a : Nat, a ≥ 1 ∧ HasSimpleCycle G ((2 ^ a + 1) + (2 ^ a + 1) - 2 * 1)) ∨
  (∃ a b : Nat, a ≥ 1 ∧ b ≥ 2 ∧
    HasSimpleCycle G ((2 ^ a + 1) + (2 ^ b + 1) - 2 * (2 ^ (a - 1) + 1)))

theorem bridge_A_closes_goal {n : Nat} (G : SimpleGraph n)
    (h : Bridge_OddDyadicInterval G) : ExistsPow2Cycle G := by
  rcases h with ⟨u, v, huv, c, hc, hodd⟩
  exact backward_B2_odd_dyadic_interval G u v huv c hc hodd

theorem bridge_B_closes_goal {n : Nat} (G : SimpleGraph n)
    (h : Bridge_Pow2Plus1Overlap G) : ExistsPow2Cycle G := by
  rcases h with ⟨a, ha, hcyc⟩ | ⟨a, b, ha, hb, hcyc⟩
  · have ⟨heq, hge⟩ := backward_B4_equal_edge_overlap a ha
    rw [heq] at hcyc
    exact ⟨a + 1, hge, hcyc⟩
  · exact backward_B4_prime_to_goal G a b ha hb hcyc

end BacktrackBridge
