/-
  ErdosGyarfasReductions.lean
  Pure Lean 4 (zero external dependencies, zero sorrys) formalization of the core
  arithmetic and combinatorial reduction lemmas from:
  "Towards the Erdos-Gyarfas Conjecture: High-Girth Regular Graphs, Small-Cut Certificates,
   and Mixed-Degree Eliminations"
-/

namespace ErdosGyarfas

/-- Theorem 2(2): No bipartite 2-attachment cubic gadget has both terminals in the same color class.
    If X and Y are the bipartition sizes, edge counting gives 3 * |X| - 2 = 3 * |Y|, impossible mod 3. -/
theorem no_bipartite_same_side_2att (x y : Nat) (h : 3 * x = 3 * y + 2) : False := by
  have hmod : (3 * x) % 3 = (3 * y + 2) % 3 := congrArg (· % 3) h
  omega

/-- Auxiliary: Every integer interval [a, 2*a] (a >= 1) contains a power of 2. -/
theorem pow2_in_doubling_interval (a : Nat) (ha : a ≥ 1) :
    ∃ k : Nat, a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a := by
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by omega, by omega⟩
    · have hhalf_ge : n / 2 ≥ 1 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨k, hk1, hk2⟩ := ih (n / 2) hhalf_lt hhalf_ge
      by_cases hle : 2 ^ k ≥ n
      · exact ⟨k, hle, by omega⟩
      · refine ⟨k + 1, ?_, ?_⟩
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega

/-- Corollary 1(3) arithmetic core: For every r >= 1, the solid interval [3*r, 6*r]
    (realized by any Type-2 cycle of r copies of C5) contains a power of 2 >= 4. -/
theorem pow2_in_3r_6r (r : Nat) (hr : r ≥ 1) :
    ∃ k : Nat, k ≥ 2 ∧ 3 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 6 * r := by
  obtain ⟨k, hk1, hk2⟩ := pow2_in_doubling_interval (3 * r) (by omega)
  have hk_ge2 : k ≥ 2 := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    have hpow : 2 ^ k ≤ 2 := by
      match k with
      | 0 => decide
      | 1 => decide
      | _ + 2 => omega
    omega
  exact ⟨k, hk_ge2, hk1, by omega⟩

/-- Atomic Core Lemma arithmetic bridge: Any solid integer interval [c, d] with c >= 2
    and d >= 2*c - 1 contains a Mersenne number 2^r - 1 (r >= 2). -/
theorem mersenne_in_solid_interval (c d : Nat) (hc : c ≥ 2) (hd : d ≥ 2 * c - 1) :
    ∃ r : Nat, r ≥ 2 ∧ c ≤ 2 ^ r - 1 ∧ 2 ^ r - 1 ≤ d := by
  obtain ⟨r, hr1, hr2⟩ := pow2_in_doubling_interval c (by omega)
  by_cases hge : 2 ^ r - 1 ≥ c
  · have hr_ge2 : r ≥ 2 := by
      by_contra hlt
      match r with
      | 0 => omega
      | 1 => omega
      | _ + 2 => omega
    exact ⟨r, hr_ge2, hge, by omega⟩
  · -- Then 2^r = c, so 2^(r+1) - 1 = 2*c - 1 lies in [c, d]!
    have heq : 2 ^ r = c := by omega
    have hpow : 2 ^ (r + 1) = 2 * c := by
      rw [Nat.pow_succ, Nat.mul_comm, heq]
    have hr1_ge2 : r + 1 ≥ 2 := by
      by_contra hlt
      match r with
      | 0 => omega
      | _ + 1 => omega
    exact ⟨r + 1, hr1_ge2, by omega, by omega⟩

/-- Theorem 3(4) arithmetic core (Hub-Overload component-count bound):
    If a hub of degree d >= 5 overloads k components (each taking >= d - 2 edges), then k <= 1;
    if d = 4, then k <= 2. -/
theorem hub_overload_cap_ge5 (d k : Nat) (hd : d ≥ 5) (hsum : k * (d - 2) ≤ d) : k ≤ 1 := by
  by_contra hk
  have hk2 : k ≥ 2 := by omega
  have h1 : 2 * (d - 2) ≤ k * (d - 2) := Nat.mul_le_mul_right (d - 2) hk2
  omega

theorem hub_overload_cap_eq4 (k : Nat) (hsum : k * 2 ≤ 4) : k ≤ 2 := by
  omega

/-- Theorem 2(1) arithmetic core: Two solid intervals [a1, b1] and [a2, b2] with b1 >= 2*a1
    and b2 >= 2*a2 have sumset [a1 + a2, b1 + b2] containing a power of 2 >= 4. -/
theorem two_solid_intervals_hit_pow2 (a1 b1 a2 b2 : Nat)
    (ha1 : a1 ≥ 2) (ha2 : a2 ≥ 2) (hb1 : b1 ≥ 2 * a1) (hb2 : b2 ≥ 2 * a2) :
    ∃ k : Nat, k ≥ 2 ∧ a1 + a2 ≤ 2 ^ k ∧ 2 ^ k ≤ b1 + b2 := by
  obtain ⟨k, hk1, hk2⟩ := pow2_in_doubling_interval (a1 + a2) (by omega)
  have hk_ge2 : k ≥ 2 := by
    by_contra hlt
    match k with
    | 0 => omega
    | 1 => omega
    | _ + 2 => omega
  exact ⟨k, hk_ge2, hk1, by omega⟩

end ErdosGyarfas
