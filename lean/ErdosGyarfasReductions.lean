/-
  ErdosGyarfasReductions.lean
  Pure Lean 4 (zero external dependencies, zero sorrys, kernel-verified on Lean 4.37.0-rc2)
  formalization of the core arithmetic and combinatorial reduction lemmas from:
  "Towards the Erdos-Gyarfas Conjecture: High-Girth Regular Graphs, Small-Cut Certificates,
   and Mixed-Degree Eliminations"
-/

namespace ErdosGyarfas

/-- Theorem 2(2): No bipartite 2-attachment cubic gadget has both terminals in the same color class.
    If X and Y are the bipartition sizes, edge counting gives 3 * |X| - 2 = 3 * |Y|, impossible mod 3. -/
theorem no_bipartite_same_side_2att (x y : Nat) (h : 3 * x = 3 * y + 2) : False := by
  omega

/-- Auxiliary: Every integer interval [a, 2*a] (a >= 1) contains a power of 2. -/
theorem pow2_in_doubling_interval (a : Nat) (ha : a ≥ 1) :
    ∃ k : Nat, a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a := by
  induction a using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by omega, by omega⟩
    · have hhalf_ge : (n + 1) / 2 ≥ 1 := by omega
      have hhalf_lt : (n + 1) / 2 < n := by omega
      obtain ⟨k, hk1, hk2⟩ := ih ((n + 1) / 2) hhalf_lt hhalf_ge
      by_cases hle : 2 ^ k ≥ n
      · exact ⟨k, hle, by omega⟩
      · refine ⟨k + 1, ?_, ?_⟩
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega

/-- Auxiliary: If 2^k >= 3 then k >= 2. -/
theorem pow2_ge3_imp_ge2 (k : Nat) (h : 2 ^ k ≥ 3) : k ≥ 2 := by
  match k with
  | 0 => simp at h
  | 1 => simp at h
  | _ + 2 => omega

/-- Corollary 1(3) arithmetic core: For every r >= 1, the solid interval [3*r, 6*r]
    (realized by any Type-2 cycle of r copies of C5) contains a power of 2 >= 4. -/
theorem pow2_in_3r_6r (r : Nat) (hr : r ≥ 1) :
    ∃ k : Nat, k ≥ 2 ∧ 3 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 6 * r := by
  obtain ⟨k, hk1, hk2⟩ := pow2_in_doubling_interval (3 * r) (by omega)
  have hk_ge2 : k ≥ 2 := pow2_ge3_imp_ge2 k (by omega)
  exact ⟨k, hk_ge2, hk1, by omega⟩

/-- Atomic Core Lemma arithmetic bridge: Any solid integer interval [c, d] with c >= 2
    and d >= 2*c - 1 contains a Mersenne number 2^r - 1 (r >= 2). -/
theorem mersenne_in_solid_interval (c d : Nat) (hc : c ≥ 2) (hd : d ≥ 2 * c - 1) :
    ∃ r : Nat, r ≥ 2 ∧ c ≤ 2 ^ r - 1 ∧ 2 ^ r - 1 ≤ d := by
  obtain ⟨r, hr1, hr2⟩ := pow2_in_doubling_interval c (by omega)
  by_cases hge : 2 ^ r - 1 ≥ c
  · have hr_ge2 : r ≥ 2 := pow2_ge3_imp_ge2 r (by omega)
    exact ⟨r, hr_ge2, hge, by omega⟩
  · have heq : 2 ^ r = c := by omega
    have hpow : 2 ^ (r + 1) = 2 * c := by
      rw [Nat.pow_succ, Nat.mul_comm, heq]
    have hr1_ge2 : r + 1 ≥ 2 := pow2_ge3_imp_ge2 (r + 1) (by omega)
    exact ⟨r + 1, hr1_ge2, by omega, by omega⟩

/-- Theorem 3(4) arithmetic core (Hub-Overload component-count bound):
    If a hub of degree d >= 5 overloads k components (each taking >= d - 2 edges), then k <= 1;
    if d = 4, then k <= 2. -/
theorem hub_overload_cap_ge5 (d k : Nat) (hd : d ≥ 5) (hsum : k * (d - 2) ≤ d) : k ≤ 1 := by
  by_cases hk : k ≤ 1
  · exact hk
  · have hk2 : k ≥ 2 := by omega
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
  have hk_ge2 : k ≥ 2 := pow2_ge3_imp_ge2 k (by omega)
  exact ⟨k, hk_ge2, hk1, by omega⟩

/-- Theorem 3(2) arithmetic core: Tree-component bound t_tree <= |H| - 2 with
    4*|H| <= |L| + 2*t_tree forces |L| >= 2*|H| + 4. -/
theorem improved_deg3_bound (L H t_tree : Nat)
    (hH : H ≥ 2) (ht : t_tree ≤ H - 2) (hedge : 4 * H ≤ L + 2 * t_tree) :
    L ≥ 2 * H + 4 := by
  omega

/-- Theorem 3(2) K2-elimination bound: 12*|H| <= 5*|L| + 2*t2 and t2 = 0
    forces 17*|L| >= 12*(|L| + |H|), i.e., |L| >= (12/17)*n. -/
theorem t2_zero_12_17_bound (L H t2 : Nat)
    (h1 : 12 * H ≤ 5 * L + 2 * t2) (ht2 : t2 = 0) :
    17 * L ≥ 12 * (L + H) := by
  omega

/-- Proposition 2 (Zero-Constant Hashimoto-Ihara Power-of-2 Cycle Theorem) arithmetic core:
    If r >= 3, n >= 1, and 2*(n - 1) <= P (where P = (r - 1)^(2^(k-1))), then
    (r - 2)*n + P^2 + 1 > 2*(n - 1)*P, forcing tr(B^(2^k)) > 0. -/
theorem hashimoto_ihara_positive (r n P : Nat)
    (hr : r ≥ 3) (hn : n ≥ 1) (hbound : 2 * (n - 1) ≤ P) :
    (r - 2) * n + P * P + 1 > 2 * (n - 1) * P := by
  have h1 : 2 * (n - 1) * P ≤ P * P := Nat.mul_le_mul_right P hbound
  have h2 : (r - 2) * n ≥ 1 := by
    have hr1 : r - 2 ≥ 1 := by omega
    exact Nat.mul_pos hr1 hn
  omega

/-- Proposition 2 (Bipartite Hashimoto-Ihara) arithmetic core:
    If r >= 3, n >= 2, and n - 2 <= P, then (r - 2)*n + 2*P^2 + 2 > 2*(n - 2)*P. -/
theorem hashimoto_ihara_bipartite_positive (r n P : Nat)
    (_hr : r ≥ 3) (_hn : n ≥ 2) (hbound : n - 2 ≤ P) :
    (r - 2) * n + 2 * (P * P) + 2 > 2 * (n - 2) * P := by
  have h1 : (n - 2) * P ≤ P * P := Nat.mul_le_mul_right P hbound
  have hassoc : 2 * (n - 2) * P = 2 * ((n - 2) * P) := Nat.mul_assoc 2 (n - 2) P
  omega

/-- Proposition 3(2) (K2-Triangle Contraction Theorem) arithmetic core:
    Every simple cycle of length 2^m (m >= 2) in the oriented K2-quotient graph D
    with s <= 2^(m-1) Out-Out vertices lifts to the solid interval [2*2^m - s, 3*2^m - 2*s],
    which always contains 2^(m+1). -/
theorem k2_quotient_pow2_lifting (m s : Nat) (hm : m ≥ 2) (hs : s ≤ 2 ^ (m - 1)) :
    2 * 2 ^ m - s ≤ 2 ^ (m + 1) ∧ 2 ^ (m + 1) ≤ 3 * 2 ^ m - 2 * s := by
  have hhalf : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have hsucc : m - 1 + 1 = m := by omega
    calc 2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (m - 1 + 1) := (Nat.pow_succ 2 (m - 1)).symm
      _ = 2 ^ m := by rw [hsucc]
  have hnext : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Proposition 3(2) simultaneous contraction cap:
    If 2^(m+1) does not lie in [2^m + k, 2^m + 2*k] for 1 <= k <= 2^m, then k < 2^(m-1). -/
theorem k2_simultaneous_contraction_cap (m k : Nat) (hm : m ≥ 2) (_hk : k ≥ 1) (hk_le : k ≤ 2 ^ m)
    (havoid : ¬ (2 ^ m + k ≤ 2 ^ (m + 1) ∧ 2 ^ (m + 1) ≤ 2 ^ m + 2 * k)) :
    k < 2 ^ (m - 1) := by
  have hhalf : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have hsucc : m - 1 + 1 = m := by omega
    calc 2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (m - 1 + 1) := (Nat.pow_succ 2 (m - 1)).symm
      _ = 2 ^ m := by rw [hsucc]
  have hnext : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  by_cases hlt : k < 2 ^ (m - 1)
  · exact hlt
  · exfalso
    apply havoid
    constructor <;> omega

/-- Exact K2-quotient density bridge:
    If |E(D)| <= (3/2)*t2 (i.e. 2*eD <= 3*t2), 2*L_rem >= 2*t2 - eD, L = 2*t2 + L_rem,
    and 12*H <= 5*L + 2*t2, then 161*L >= 108*(L + H) (|L| >= 108/161 n > 2/3 n). -/
theorem k2_density_bridge_108_161 (L L_rem H t2 eD : Nat)
    (hL : L = 2 * t2 + L_rem)
    (hrem : 2 * L_rem + eD ≥ 2 * t2)
    (heD : 2 * eD ≤ 3 * t2)
    (hdeg : 12 * H ≤ 5 * L + 2 * t2) :
    161 * L ≥ 108 * (L + H) := by
  omega

end ErdosGyarfas
