/-
Phase 2: Pilot Calibration (3 lemmas from existing Lean files, proved from scratch
without viewing original proofs; byte-exact theorem signatures).
-/

namespace AgentPilot

-- Definitions copied verbatim from lean/ErdosGyarfasReductions.lean
def IsMersenne (x : Nat) : Prop :=
  ∃ r : Nat, r ≥ 2 ∧ x = 2 ^ r - 1

def ShiftedBy01 (S S' : Nat → Prop) : Prop :=
  ∃ δ : Nat → Nat, (∀ x, δ x ≤ 1) ∧ ∀ y, S' y ↔ ∃ x, S x ∧ y = x + δ x

-- ============================================================================
-- PILOT 1 (EASY): from lean/ErdosGyarfasReductions.lean:501
-- ============================================================================
theorem bipartite_4att_split_2_2 (x y a b : Nat)
    (hab : a + b = 4)
    (hbal : 3 * x + b = 3 * y + a) :
    a = 2 ∧ b = 2 := by
  omega

-- ============================================================================
-- PILOT 2 (MEDIUM): from lean/CyclicSylow2.lean:92
-- ============================================================================
private theorem two_dvd_of_dvd_two_pow {q m : Nat} (hdvd : q ∣ 2 ^ m) (hq : q ≥ 2) :
    2 ∣ q := by
  induction m generalizing q with
  | zero =>
    have hle : q ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  | succ m ih =>
    have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · have hcop : Nat.Coprime q 2 := by
        unfold Nat.Coprime
        have h1' : Nat.gcd q 2 = Nat.gcd 2 (q % 2) := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [h1', h1]
        decide
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hdvd
      have hdvd' : q ∣ 2 ^ m := hcop.dvd_of_dvd_mul_left hdvd
      exact ih hdvd' hq

theorem gcd_divides_two_pow_half (m k : Nat) (hm : m ≥ 3) (hk1 : k ≥ 1) (hk2 : k ≤ 2 ^ (m - 2)) :
    Nat.gcd (2 * k) (2 ^ m) ∣ 2 ^ (m - 1) := by
  have hd_dvd_2k : Nat.gcd (2 * k) (2 ^ m) ∣ 2 * k := Nat.gcd_dvd_left (2 * k) (2 ^ m)
  have hd_dvd_pow : Nat.gcd (2 * k) (2 ^ m) ∣ 2 ^ m := Nat.gcd_dvd_right (2 * k) (2 ^ m)
  have hd_le_2k : Nat.gcd (2 * k) (2 ^ m) ≤ 2 * k := Nat.le_of_dvd (by omega) hd_dvd_2k
  have hpow_half : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
    calc 2 * 2 ^ (m - 2) = 2 ^ (m - 2) * 2 := Nat.mul_comm _ _
    _ = 2 ^ ((m - 2) + 1) := (Nat.pow_succ 2 (m - 2)).symm
    _ = 2 ^ (m - 1) := by rw [show (m - 2) + 1 = m - 1 by omega]
  have hpow_full : 2 * 2 ^ (m - 1) = 2 ^ m := by
    calc 2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := Nat.mul_comm _ _
    _ = 2 ^ ((m - 1) + 1) := (Nat.pow_succ 2 (m - 1)).symm
    _ = 2 ^ m := by rw [show (m - 1) + 1 = m by omega]
  have hd_le_half : Nat.gcd (2 * k) (2 ^ m) ≤ 2 ^ (m - 1) := by omega
  rcases hd_dvd_pow with ⟨q, hq_eq⟩
  have hq_ge2 : q ≥ 2 := by
    have hpos : 2 ^ (m - 1) ≥ 1 := Nat.one_le_two_pow
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq_eq; omega
    · by_cases hq1 : q = 1
      · rw [hq1, Nat.mul_one] at hq_eq; omega
      · omega
  have hq_dvd : q ∣ 2 ^ m := ⟨Nat.gcd (2 * k) (2 ^ m), by rw [Nat.mul_comm]; exact hq_eq⟩
  have h2_dvd_q : 2 ∣ q := two_dvd_of_dvd_two_pow hq_dvd hq_ge2
  rcases h2_dvd_q with ⟨q', rfl⟩
  refine ⟨q', ?_⟩
  have hmul : 2 * 2 ^ (m - 1) = 2 * (Nat.gcd (2 * k) (2 ^ m) * q') := by
    calc 2 * 2 ^ (m - 1) = 2 ^ m := hpow_full
    _ = Nat.gcd (2 * k) (2 ^ m) * (2 * q') := hq_eq
    _ = 2 * (Nat.gcd (2 * k) (2 ^ m) * q') := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Nat.gcd (2 * k) (2 ^ m)) 2, Nat.mul_assoc]
  omega

-- ============================================================================
-- PILOT 3 (HARD): from lean/ErdosGyarfasReductions.lean:718
-- ============================================================================
private theorem mersenne_odd {x : Nat} (hx : IsMersenne x) : x % 2 = 1 := by
  rcases hx with ⟨r, hr, rfl⟩
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    calc 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [show (r - 1) + 1 = r by omega]
    _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
    _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
  have hge : 2 ^ (r - 1) ≥ 1 := Nat.one_le_two_pow
  omega

theorem shift_closed_cannot_imply_mersenne
    (Phi : (Nat → Prop) → Prop)
    (hnonempty : ∃ S0, Phi S0)
    (hclosed : ∀ S S', Phi S → ShiftedBy01 S S' → Phi S') :
    ¬ (∀ S, Phi S → ∃ x, S x ∧ IsMersenne x) := by
  intro hall
  rcases hnonempty with ⟨S0, hS0⟩
  let δ : Nat → Nat := fun x => @ite _ (IsMersenne x) (Classical.propDecidable _) 1 0
  let S1 : Nat → Prop := fun y => ∃ x, S0 x ∧ y = x + δ x
  have hshift : ShiftedBy01 S0 S1 := by
    refine ⟨δ, ?_, ?_⟩
    · intro x
      dsimp [δ]
      split <;> omega
    · intro y; rfl
  have hS1 : Phi S1 := hclosed S0 S1 hS0 hshift
  rcases hall S1 hS1 with ⟨y, ⟨x, _, hy⟩, hmy⟩
  by_cases hmx : IsMersenne x
  · have hdx : δ x = 1 := by simp [δ, hmx]
    rw [hdx] at hy
    have hox : x % 2 = 1 := mersenne_odd hmx
    have hoy : y % 2 = 1 := mersenne_odd hmy
    omega
  · have hdx : δ x = 0 := by simp [δ, hmx]
    rw [hdx, Nat.add_zero] at hy
    rw [← hy] at hmx
    exact hmx hmy

#print axioms bipartite_4att_split_2_2
#print axioms gcd_divides_two_pow_half
#print axioms shift_closed_cannot_imply_mersenne

end AgentPilot
