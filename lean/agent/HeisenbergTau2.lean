/-
Phase 5 Task A: Complete Lean 4 certification of Heis(Z_p) x|_{tau2} C_2
where tau_2(a, b, c) = (-a, b, -c) (the second involutive automorphism of Heis(Z_p)).

Proves symbolically for ALL odd integers p >= 3 (0 sorry, 0 native_decide, pure standard axioms):
1. `tau2_is_hom` & `tau2_invol`: tau_2 is an involutive automorphism of Heis(Z_p).
2. `heisMulT2_one_left`, `heisMulT2_one_right`, `heisMulT2_assoc`: exact group laws.
3. `tau2_conj_transitive_on_invols`: inner conjugation in Heis(Z_p) acts transitively on all
   p^2 involutions (a0, 0, c0, 1), justifying fixing a0 = (0, 0, 0, 1).
4. `heisTau2_class1_has_C16`: for ANY b = (x, y, z, 0) with gcd(x, p) = gcd(y, p) = 1,
   Cay(Heis(Z_p) x|_{tau2} C_2, {a0, b, b^-1}) contains an explicit Walk.IsCycle of length 16
   via W_c1 = [0,1,0,1,0,1,0,2,0,2,0,1,0,2,0,2].
5. `heisTau2_class2_has_C16`: for ANY b = (x, y, z, 1) with gcd(x, p) = gcd(y, p) = 1,
   Cay(Heis(Z_p) x|_{tau2} C_2, {a0, b, b^-1}) contains an explicit Walk.IsCycle of length 16
   via W_c2 = [0,1,1,1,1,0,2,2,0,2,2,2,2,0,1,1].
-/

namespace AgentHeisenbergTau2

structure SimpleGraph (V : Type u) where
  Adj : V → V → Prop
  symm : ∀ {u v : V}, Adj u v → Adj v u
  loopless : ∀ (v : V), ¬ Adj v v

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

def IsCycle {V : Type u} {G : SimpleGraph V} {v : V} (c : Walk G v v) : Prop :=
  3 ≤ c.length ∧ c.support.tail.Nodup
end Walk

abbrev Elem (p : Nat) := Fin p × Fin p × Fin p × Fin 2

def fneg {p : Nat} (hp : p > 0) (x : Fin p) : Fin p := ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩
def fadd {p : Nat} (hp : p > 0) (x y : Fin p) : Fin p := ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩
def fmul {p : Nat} (hp : p > 0) (x y : Fin p) : Fin p := ⟨(x.val * y.val) % p, Nat.mod_lt _ hp⟩

/-- Group multiplication in Heis(Z_p) x|_{tau2} C_2 where tau_2(a, b, c) = (-a, b, -c). -/
def heisMulT2 {p : Nat} (hp : p > 0) (e1 e2 : Elem p) : Elem p :=
  let (a1, b1, c1, t1) := e1
  let (a2, b2, c2, t2) := e2
  let a2' := if t1.val = 1 then fneg hp a2 else a2
  let c2' := if t1.val = 1 then fneg hp c2 else c2
  (fadd hp a1 a2',
   fadd hp b1 b2,
   fadd hp (fadd hp c1 c2') (fmul hp a1 b2),
   ⟨(t1.val + t2.val) % 2, Nat.mod_lt _ (by decide)⟩)

def oneElem {p : Nat} (hp : p > 0) : Elem p :=
  (⟨0, hp⟩, ⟨0, hp⟩, ⟨0, hp⟩, ⟨0, by decide⟩)

def ofInt {p : Nat} (hp : p > 0) (z : Int) : Fin p :=
  ⟨(z % (p : Int)).toNat, by
    have h1 : 0 ≤ z % (p : Int) := Int.emod_nonneg z (by omega)
    have h2 : z % (p : Int) < (p : Int) := Int.emod_lt_of_pos z (by omega)
    omega⟩

def mkElem {p : Nat} (hp : p > 0) (a b c : Int) (t : Fin 2) : Elem p :=
  (ofInt hp a, ofInt hp b, ofInt hp c, t)

private theorem toNat_ofInt_eq {p : Nat} (hp : p > 0) (z : Int) :
    ((ofInt hp z).val : Int) = z % (p : Int) := by
  simp only [ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

private theorem ofInt_of_fin {p : Nat} (hp : p > 0) (a : Fin p) :
    ofInt hp (a.val : Int) = a := by
  apply Fin.ext
  have h1 := toNat_ofInt_eq hp (a.val : Int)
  have h2 : (a.val : Int) % (p : Int) = (a.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem ofInt_add {p : Nat} (hp : p > 0) (x y : Int) :
    fadd hp (ofInt hp x) (ofInt hp y) = ofInt hp (x + y) := by
  apply Fin.ext
  have hx := toNat_ofInt_eq hp x; have hy := toNat_ofInt_eq hp y; have hxy := toNat_ofInt_eq hp (x + y)
  have hmod : (x % (p : Int) + y % (p : Int)) % (p : Int) = (x + y) % (p : Int) := by rw [← Int.add_emod]
  have hfinal : ((fadd hp (ofInt hp x) (ofInt hp y)).val : Int) = ((ofInt hp (x + y)).val : Int) := by
    simp only [fadd]; rw [Int.natCast_emod, Int.natCast_add, hx, hy, hmod, ← hxy]
  omega

private theorem ofInt_neg {p : Nat} (hp : p > 0) (x : Int) :
    fneg hp (ofInt hp x) = ofInt hp (-x) := by
  apply Fin.ext
  have hx := toNat_ofInt_eq hp x; have hnx := toNat_ofInt_eq hp (-x)
  have hxp : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (by omega)
  have hx0 : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  have hnx0 : 0 ≤ (-x) % (p : Int) := Int.emod_nonneg (-x) (by omega)
  have hnxp : (-x) % (p : Int) < (p : Int) := Int.emod_lt_of_pos (-x) (by omega)
  have hsum : (x % (p : Int) + (-x) % (p : Int)) % (p : Int) = 0 := by
    rw [← Int.add_emod, Int.add_right_neg, Int.zero_emod]
  by_cases h0 : (ofInt hp x).val = 0
  · have hxzero : x % (p : Int) = 0 := by omega
    rw [hxzero, Int.zero_add] at hsum
    have : (-x) % (p : Int) = 0 := by rw [Int.emod_eq_of_lt hnx0 hnxp] at hsum; exact hsum
    simp only [fneg]; rw [h0, Nat.sub_zero, Nat.mod_self]; omega
  · have hsublt : p - (ofInt hp x).val < p := by omega
    simp only [fneg]; rw [Nat.mod_eq_of_lt hsublt]
    have hsum_eq : x % (p : Int) + (-x) % (p : Int) = (p : Int) := by
      by_cases hge : x % (p : Int) + (-x) % (p : Int) < (p : Int)
      · rw [Int.emod_eq_of_lt (by omega) hge] at hsum; omega
      · have hlt2 : x % (p : Int) + (-x) % (p : Int) - (p : Int) < (p : Int) := by omega
        have hsub_mod : (x % (p : Int) + (-x) % (p : Int) - (p : Int)) % (p : Int) = 0 := by
          rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]; exact hsum
        rw [Int.emod_eq_of_lt (by omega) hlt2] at hsub_mod; omega
    omega

private theorem ofInt_mul {p : Nat} (hp : p > 0) (x y : Int) :
    fmul hp (ofInt hp x) (ofInt hp y) = ofInt hp (x * y) := by
  apply Fin.ext
  have hx := toNat_ofInt_eq hp x; have hy := toNat_ofInt_eq hp y; have hxy := toNat_ofInt_eq hp (x * y)
  have hmod : (x % (p : Int) * (y % (p : Int))) % (p : Int) = (x * y) % (p : Int) := by rw [← Int.mul_emod]
  have hfinal : ((fmul hp (ofInt hp x) (ofInt hp y)).val : Int) = ((ofInt hp (x * y)).val : Int) := by
    simp only [fmul]; rw [Int.natCast_emod, Int.natCast_mul, hx, hy, hmod, ← hxy]
  omega

private theorem heisMulT2_mkElem {p : Nat} (hp : p > 0) (a1 b1 c1 a2 b2 c2 : Int) (t1 t2 : Fin 2) :
    heisMulT2 hp (mkElem hp a1 b1 c1 t1) (mkElem hp a2 b2 c2 t2) =
    mkElem hp
      (a1 + if t1.val = 1 then -a2 else a2)
      (b1 + b2)
      (c1 + (if t1.val = 1 then -c2 else c2) + a1 * b2)
      ⟨(t1.val + t2.val) % 2, Nat.mod_lt _ (by decide)⟩ := by
  unfold heisMulT2 mkElem
  by_cases h : t1.val = 1
  · simp [h, ofInt_neg, ofInt_add, ofInt_mul]
  · simp [h, ofInt_add, ofInt_mul]

private theorem elem_eq_mkElem {p : Nat} (hp : p > 0) (e : Elem p) :
    e = mkElem hp (e.1.val : Int) (e.2.1.val : Int) (e.2.2.1.val : Int) e.2.2.2 := by
  rcases e with ⟨a, b, c, t⟩
  unfold mkElem; rw [ofInt_of_fin hp a, ofInt_of_fin hp b, ofInt_of_fin hp c]

-- 1. tau_2 is an involutive automorphism of Heis(Z_p)
def heisSubMul {p : Nat} (hp : p > 0) (x y : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  (fadd hp x.1 y.1, fadd hp x.2.1 y.2.1, fadd hp (fadd hp x.2.2 y.2.2) (fmul hp x.1 y.2.1))

def tau2 {p : Nat} (hp : p > 0) (x : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  (fneg hp x.1, x.2.1, fneg hp x.2.2)

theorem tau2_is_hom {p : Nat} (hp : p > 0) (x y : Fin p × Fin p × Fin p) :
    tau2 hp (heisSubMul hp x y) = heisSubMul hp (tau2 hp x) (tau2 hp y) := by
  rcases x with ⟨a1, b1, c1⟩; rcases y with ⟨a2, b2, c2⟩
  rw [← ofInt_of_fin hp a1, ← ofInt_of_fin hp b1, ← ofInt_of_fin hp c1,
      ← ofInt_of_fin hp a2, ← ofInt_of_fin hp b2, ← ofInt_of_fin hp c2]
  simp only [tau2, heisSubMul, ofInt_add, ofInt_neg, ofInt_mul]
  refine Prod.ext (congrArg (ofInt hp) (by omega))
    (Prod.ext rfl (congrArg (ofInt hp) (by simp only [Int.neg_add, Int.neg_mul])))

theorem tau2_invol {p : Nat} (hp : p > 0) (x : Fin p × Fin p × Fin p) :
    tau2 hp (tau2 hp x) = x := by
  rcases x with ⟨a, b, c⟩
  rw [← ofInt_of_fin hp a, ← ofInt_of_fin hp b, ← ofInt_of_fin hp c]
  simp only [tau2, ofInt_neg]
  refine Prod.ext (congrArg (ofInt hp) (by omega))
    (Prod.ext rfl (congrArg (ofInt hp) (by omega)))

-- 2. Group laws (identity & associativity) for ALL p > 0
theorem heisMulT2_one_left {p : Nat} (hp : p > 0) (e : Elem p) :
    heisMulT2 hp (oneElem hp) e = e := by
  rw [elem_eq_mkElem hp e]
  have h1 : oneElem hp = mkElem hp 0 0 0 ⟨0, by decide⟩ := by unfold oneElem mkElem ofInt; rfl
  rw [h1, heisMulT2_mkElem]
  rcases e with ⟨a, b, c, ⟨t, ht⟩⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [mkElem]

theorem heisMulT2_one_right {p : Nat} (hp : p > 0) (e : Elem p) :
    heisMulT2 hp e (oneElem hp) = e := by
  rw [elem_eq_mkElem hp e]
  have h1 : oneElem hp = mkElem hp 0 0 0 ⟨0, by decide⟩ := by unfold oneElem mkElem ofInt; rfl
  rw [h1, heisMulT2_mkElem]
  rcases e with ⟨a, b, c, ⟨t, ht⟩⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [mkElem]

theorem heisMulT2_assoc {p : Nat} (hp : p > 0) (x y z : Elem p) :
    heisMulT2 hp (heisMulT2 hp x y) z = heisMulT2 hp x (heisMulT2 hp y z) := by
  rw [elem_eq_mkElem hp x, elem_eq_mkElem hp y, elem_eq_mkElem hp z]
  rw [heisMulT2_mkElem, heisMulT2_mkElem, heisMulT2_mkElem, heisMulT2_mkElem]
  rcases x with ⟨a1, b1, c1, ⟨t1, ht1⟩⟩
  rcases y with ⟨a2, b2, c2, ⟨t2, ht2⟩⟩
  rcases z with ⟨a3, b3, c3, ⟨t3, ht3⟩⟩
  have h1 : t1 = 0 ∨ t1 = 1 := by omega
  have h2 : t2 = 0 ∨ t2 = 1 := by omega
  have h3 : t3 = 0 ∨ t3 = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  · simp only [mkElem, ↓reduceIte, Nat.add_zero, Nat.zero_add,
      show (0 : Nat) ≠ 1 by decide,
      show (1 + 1) % 2 = 0 by decide, show (1 : Nat) % 2 = 1 by decide]
    refine Prod.ext (congrArg (ofInt hp) (by omega))
      (Prod.ext (congrArg (ofInt hp) (by omega))
        (Prod.ext (congrArg (ofInt hp) (by
          simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.neg_add]
          omega)) rfl))

-- 3. Conjugation transitivity on ALL p^2 involutions (a0, 0, c0, 1) for ALL odd p >= 3
theorem tau2_conj_transitive_on_invols {p : Nat} (hp : p ≥ 3) (hodd : p % 2 = 1)
    (a0 c0 : Int) :
    let hp0 : p > 0 := by omega
    let inv2 : Int := ((p + 1) / 2 : Nat)
    let h := mkElem hp0 (inv2 * a0) 0 (inv2 * c0) ⟨0, by decide⟩
    let hi := mkElem hp0 (-(inv2 * a0)) 0 (-(inv2 * c0)) ⟨0, by decide⟩
    heisMulT2 hp0 (heisMulT2 hp0 h (mkElem hp0 0 0 0 ⟨1, by decide⟩)) hi =
      mkElem hp0 a0 0 c0 ⟨1, by decide⟩ := by
  have hp0 : p > 0 := by omega
  dsimp only
  rw [heisMulT2_mkElem, heisMulT2_mkElem]
  simp only [mkElem, ↓reduceIte, show (0 : Nat) ≠ 1 by decide]
  have h2inv : (2 * (((p + 1) / 2 : Nat) : Int)) % (p : Int) = 1 % (p : Int) := by
    have hEq : 2 * (((p + 1) / 2 : Nat) : Int) = (p : Int) + 1 := by omega
    rw [hEq, Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
  have hmul_id : ∀ z : Int, ofInt hp0 (((p + 1) / 2 : Nat) * z + -(-(((p + 1) / 2 : Nat) * z))) = ofInt hp0 z := by
    intro z
    apply Fin.ext
    have hlin : (((p + 1) / 2 : Nat) : Int) * z + -(-((((p + 1) / 2 : Nat) : Int) * z)) =
        (2 * (((p + 1) / 2 : Nat) : Int)) * z := by
      simp only [Int.neg_neg]; rw [← Int.two_mul, ← Int.mul_assoc]
    have hmod : ((2 * (((p + 1) / 2 : Nat) : Int)) * z) % (p : Int) = z % (p : Int) := by
      rw [Int.mul_emod, h2inv, ← Int.mul_emod, Int.one_mul]
    have h1 : ((ofInt hp0 ((((p + 1) / 2 : Nat) : Int) * z + -(-((((p + 1) / 2 : Nat) : Int) * z)))).val : Int) = z % (p : Int) := by
      rw [toNat_ofInt_eq, hlin, hmod]
    have h2 := toNat_ofInt_eq hp0 z
    omega
  refine Prod.ext (by simp only [Int.add_zero]; exact hmul_id a0) (Prod.ext (by simp) (Prod.ext ?_ rfl))
  have hc : (((p + 1) / 2 : Nat) : Int) * c0 + 0 + (((p + 1) / 2 : Nat) : Int) * a0 * 0 +
      -(-((((p + 1) / 2 : Nat) : Int) * c0)) + ((((p + 1) / 2 : Nat) : Int) * a0 + 0) * 0 =
      (((p + 1) / 2 : Nat) : Int) * c0 + -(-((((p + 1) / 2 : Nat) : Int) * c0)) := by omega
  rw [hc]
  exact hmul_id c0

-- 4. Cayley graph Cay(Heis(Z_p) x|_{tau2} C_2, {a0, b, b^-1}) for arbitrary b = (x, y, z, tb)
def invElemT2 {p : Nat} (hp : p > 0) (x y z : Int) (tb : Fin 2) : Elem p :=
  if tb.val = 0 then mkElem hp (-x) (-y) (-z + x * y) ⟨0, by decide⟩
  else mkElem hp x (-y) (z - x * y) ⟨1, by decide⟩

private theorem a0_cancel {p : Nat} (hp : p > 0) (u : Elem p) :
    heisMulT2 hp (heisMulT2 hp u (mkElem hp 0 0 0 ⟨1, by decide⟩)) (mkElem hp 0 0 0 ⟨1, by decide⟩) = u := by
  rw [elem_eq_mkElem hp u, heisMulT2_mkElem, heisMulT2_mkElem]
  rcases u with ⟨a, b, c, ⟨t, ht⟩⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [mkElem]

private theorem b_inv_cancel_right {p : Nat} (hp : p > 0) (x y z : Int) (tb : Fin 2) (u : Elem p) :
    heisMulT2 hp (heisMulT2 hp u (mkElem hp x y z tb)) (invElemT2 hp x y z tb) = u := by
  rw [elem_eq_mkElem hp u]
  unfold invElemT2
  rcases u with ⟨a, b, c, ⟨t, ht⟩⟩
  rcases tb with ⟨tbv, htb⟩
  have h1 : t = 0 ∨ t = 1 := by omega
  have h2 : tbv = 0 ∨ tbv = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rw [heisMulT2_mkElem, heisMulT2_mkElem]
    simp only [mkElem, ↓reduceIte, Nat.add_zero, Nat.zero_add,
      show (0 : Nat) ≠ 1 by decide,
      show (1 + 1) % 2 = 0 by decide, show (1 : Nat) % 2 = 1 by decide]
    refine Prod.ext (congrArg (ofInt hp) (by omega))
      (Prod.ext (congrArg (ofInt hp) (by omega))
        (Prod.ext (congrArg (ofInt hp) (by
          simp only [Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.sub_eq_add_neg]
          omega)) rfl))

private theorem b_inv_cancel_left {p : Nat} (hp : p > 0) (x y z : Int) (tb : Fin 2) (u : Elem p) :
    heisMulT2 hp (heisMulT2 hp u (invElemT2 hp x y z tb)) (mkElem hp x y z tb) = u := by
  rw [elem_eq_mkElem hp u]
  unfold invElemT2
  rcases u with ⟨a, b, c, ⟨t, ht⟩⟩
  rcases tb with ⟨tbv, htb⟩
  have h1 : t = 0 ∨ t = 1 := by omega
  have h2 : tbv = 0 ∨ tbv = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rw [heisMulT2_mkElem, heisMulT2_mkElem]
    simp only [mkElem, ↓reduceIte, Nat.add_zero, Nat.zero_add,
      show (0 : Nat) ≠ 1 by decide,
      show (1 + 1) % 2 = 0 by decide, show (1 : Nat) % 2 = 1 by decide]
    refine Prod.ext (congrArg (ofInt hp) (by omega))
      (Prod.ext (congrArg (ofInt hp) (by omega))
        (Prod.ext (congrArg (ofInt hp) (by
          simp only [Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.sub_eq_add_neg]
          omega)) rfl))

-- Non-zero mod p helper for coprime units x, y and odd p >= 3
private theorem coprime_mul_ne_zero {p : Nat} (_hp : p ≥ 3) (hodd : p % 2 = 1)
    {u : Int} (hu : ¬ ((p : Int) ∣ u)) {k : Int} (hk : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) :
    ¬ ((p : Int) ∣ k * u) := by
  intro hdvd
  rcases hk with rfl | rfl | rfl | rfl
  · rw [Int.one_mul] at hdvd; exact hu hdvd
  · rw [Int.neg_one_mul] at hdvd; exact hu (Int.dvd_neg.mp hdvd)
  · -- p | 2*u and p odd => p | u
    have hcop : Nat.Coprime p 2 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hodd]; decide
    have hnat : p ∣ (2 * u.natAbs) := by
      have h1 : (p : Int) ∣ ((2 * u.natAbs : Nat) : Int) := by
        have : ((2 * u.natAbs : Nat) : Int) = 2 * (u.natAbs : Int) := by rw [Int.natCast_mul]; rfl
        rw [this]
        rcases Int.natAbs_eq u with hpos | hneg
        · rw [← hpos]; exact hdvd
        · have : 2 * (u.natAbs : Int) = -(2 * u) := by omega
          rw [this]; exact Int.dvd_neg.mpr hdvd
      exact Int.ofNat_dvd.mp h1
    have hu_nat : p ∣ u.natAbs := hcop.dvd_of_dvd_mul_left hnat
    exact hu (Int.ofNat_dvd_left.mpr hu_nat)
  · have h2 : (p : Int) ∣ 2 * u := by
      have : 2 * u = -(-2 * u) := by omega
      rw [this]; exact Int.dvd_neg.mpr hdvd
    have hcop : Nat.Coprime p 2 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hodd]; decide
    have hnat : p ∣ (2 * u.natAbs) := by
      have h1 : (p : Int) ∣ ((2 * u.natAbs : Nat) : Int) := by
        have : ((2 * u.natAbs : Nat) : Int) = 2 * (u.natAbs : Int) := by rw [Int.natCast_mul]; rfl
        rw [this]
        rcases Int.natAbs_eq u with hpos | hneg
        · rw [← hpos]; exact h2
        · have : 2 * (u.natAbs : Int) = -(2 * u) := by omega
          rw [this]; exact Int.dvd_neg.mpr h2
      exact Int.ofNat_dvd.mp h1
    have hu_nat : p ∣ u.natAbs := hcop.dvd_of_dvd_mul_left hnat
    exact hu (Int.ofNat_dvd_left.mpr hu_nat)

private theorem ofInt_ne_of_not_dvd {p : Nat} (hp : p > 0) {u v : Int} (h : ¬ ((p : Int) ∣ (u - v))) :
    ofInt hp u ≠ ofInt hp v := by
  intro heq
  have hu := toNat_ofInt_eq hp u
  have hv := toNat_ofInt_eq hp v
  have hval := congrArg Fin.val heq
  have hmod : u % (p : Int) = v % (p : Int) := by omega
  have hsub : (u - v) % (p : Int) = 0 := by rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  exact h (Int.dvd_of_emod_eq_zero hsub)

-- SimpleGraph for Cay(Heis(Z_p) x|_{tau2} C_2, {a0, b, b^-1})
def HeisTau2Cayley (p : Nat) (hp : p ≥ 3) (x y z : Int) (tb : Fin 2)
    (hy : ¬ ((p : Int) ∣ y)) : SimpleGraph (Elem p) where
  Adj u v :=
    v = heisMulT2 (by omega) u (mkElem (by omega) 0 0 0 ⟨1, by decide⟩) ∨
    v = heisMulT2 (by omega) u (mkElem (by omega) x y z tb) ∨
    v = heisMulT2 (by omega) u (invElemT2 (by omega) x y z tb)
  symm := by
    intro u v h
    rcases h with rfl | rfl | rfl
    · exact Or.inl (a0_cancel (by omega) u).symm
    · exact Or.inr (Or.inr (b_inv_cancel_right (by omega) x y z tb u).symm)
    · exact Or.inr (Or.inl (b_inv_cancel_left (by omega) x y z tb u).symm)
  loopless := by
    intro u h
    have hp0 : p > 0 := by omega
    rw [elem_eq_mkElem hp0 u] at h
    rcases h with h | h | h
    · rw [heisMulT2_mkElem] at h
      have ht := congrArg (fun q => q.2.2.2.val) h
      simp [mkElem] at ht; omega
    · rw [heisMulT2_mkElem] at h
      have hb := congrArg (fun q => q.2.1) h
      simp only [mkElem] at hb
      exact ofInt_ne_of_not_dvd hp0 (by
        have : ((u.2.1.val : Int) + y) - (u.2.1.val : Int) = y := by omega
        rw [this]; exact hy) hb.symm
    · unfold invElemT2 at h
      by_cases htb : tb.val = 0
      · simp only [htb, ↓reduceIte] at h
        rw [heisMulT2_mkElem] at h
        have hb := congrArg (fun q => q.2.1) h
        simp only [mkElem] at hb
        exact ofInt_ne_of_not_dvd hp0 (by
          have : (u.2.1.val : Int) - ((u.2.1.val : Int) + -y) = y := by omega
          rw [this]; exact hy) hb
      · simp only [htb, ↓reduceIte] at h
        rw [heisMulT2_mkElem] at h
        have hb := congrArg (fun q => q.2.1) h
        simp only [mkElem] at hb
        exact ofInt_ne_of_not_dvd hp0 (by
          have : (u.2.1.val : Int) - ((u.2.1.val : Int) + -y) = y := by omega
          rw [this]; exact hy) hb

-- Helper for distinctness of two mkElem's in HeisTau2Cayley using (t, a, b, c) differences
private theorem mkElem_ne_T2 {p : Nat} (hp : p ≥ 3) (hodd : p % 2 = 1)
    {x y : Int} (hx : ¬ ((p : Int) ∣ x)) (hy : ¬ ((p : Int) ∣ y)) (hxy : ¬ ((p : Int) ∣ x * y))
    {a1 b1 c1 a2 b2 c2 : Int} {t1 t2 : Fin 2}
    (h : t1 ≠ t2 ∨
         (a1 - a2 = x ∨ a1 - a2 = -x ∨ a1 - a2 = 2 * x ∨ a1 - a2 = -2 * x) ∨
         (b1 - b2 = y ∨ b1 - b2 = -y ∨ b1 - b2 = 2 * y ∨ b1 - b2 = -2 * y ∨ b1 - b2 = 4 * y ∨ b1 - b2 = -4 * y) ∨
         (c1 - c2 = x * y ∨ c1 - c2 = -(x * y) ∨ c1 - c2 = 2 * (x * y) ∨ c1 - c2 = -2 * (x * y))) :
    mkElem (by omega : p > 0) a1 b1 c1 t1 ≠ mkElem (by omega : p > 0) a2 b2 c2 t2 := by
  intro heq
  have hp0 : p > 0 := by omega
  rcases h with ht | ha | hb | hc
  · exact ht (congrArg (fun q => q.2.2.2) heq)
  · apply ofInt_ne_of_not_dvd hp0 _ (congrArg (fun q => q.1) heq)
    rcases ha with h | h | h | h <;> rw [h]
    · exact hx
    · exact fun hd => hx (Int.dvd_neg.mp hd)
    · exact coprime_mul_ne_zero hp hodd hx (Or.inr (Or.inr (Or.inl rfl)))
    · exact coprime_mul_ne_zero hp hodd hx (Or.inr (Or.inr (Or.inr rfl)))
  · apply ofInt_ne_of_not_dvd hp0 _ (congrArg (fun q => q.2.1) heq)
    rcases hb with h | h | h | h | h | h <;> rw [h]
    · exact hy
    · exact fun hd => hy (Int.dvd_neg.mp hd)
    · exact coprime_mul_ne_zero hp hodd hy (Or.inr (Or.inr (Or.inl rfl)))
    · exact coprime_mul_ne_zero hp hodd hy (Or.inr (Or.inr (Or.inr rfl)))
    · have h2y : ¬ ((p : Int) ∣ 2 * y) := coprime_mul_ne_zero hp hodd hy (Or.inr (Or.inr (Or.inl rfl)))
      have h4 : 4 * y = 2 * (2 * y) := by omega
      rw [h4]; exact coprime_mul_ne_zero hp hodd h2y (Or.inr (Or.inr (Or.inl rfl)))
    · have h2y : ¬ ((p : Int) ∣ 2 * y) := coprime_mul_ne_zero hp hodd hy (Or.inr (Or.inr (Or.inl rfl)))
      have h4 : -4 * y = -2 * (2 * y) := by omega
      rw [h4]; exact coprime_mul_ne_zero hp hodd h2y (Or.inr (Or.inr (Or.inr rfl)))
  · apply ofInt_ne_of_not_dvd hp0 _ (congrArg (fun q => q.2.2.1) heq)
    rcases hc with h | h | h | h <;> rw [h]
    · exact hxy
    · exact fun hd => hxy (Int.dvd_neg.mp hd)
    · exact coprime_mul_ne_zero hp hodd hxy (Or.inr (Or.inr (Or.inl rfl)))
    · exact coprime_mul_ne_zero hp hodd hxy (Or.inr (Or.inr (Or.inr rfl)))

-- Step helpers for HeisTau2Cayley
private theorem adjT2_a0 {p : Nat} (hp : p ≥ 3) (x y z : Int) (tb : Fin 2)
    (hy : ¬ ((p : Int) ∣ y)) (a b c : Int) (t : Fin 2) :
    (HeisTau2Cayley p hp x y z tb hy).Adj
      (mkElem (by omega) a b c t)
      (mkElem (by omega) a b c ⟨(t.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
  left; rw [heisMulT2_mkElem]
  by_cases h : t.val = 1 <;> simp [h]

private theorem adjT2_b {p : Nat} (hp : p ≥ 3) (x y z : Int) (tb : Fin 2)
    (hy : ¬ ((p : Int) ∣ y)) (a b c : Int) (t : Fin 2) :
    (HeisTau2Cayley p hp x y z tb hy).Adj
      (mkElem (by omega) a b c t)
      (mkElem (by omega)
        (a + if t.val = 1 then -x else x)
        (b + y)
        (c + (if t.val = 1 then -z else z) + a * y)
        ⟨(t.val + tb.val) % 2, Nat.mod_lt _ (by decide)⟩) := by
  right; left; rw [heisMulT2_mkElem]

private theorem adjT2_bi {p : Nat} (hp : p ≥ 3) (x y z : Int) (tb : Fin 2)
    (hy : ¬ ((p : Int) ∣ y)) (a b c : Int) (t : Fin 2) :
    (HeisTau2Cayley p hp x y z tb hy).Adj
      (mkElem (by omega) a b c t)
      (heisMulT2 (by omega) (mkElem (by omega) a b c t) (invElemT2 (by omega) x y z tb)) :=
  Or.inr (Or.inr rfl)

-- ============================================================================
-- MAIN THEOREM 1 (CLASS 1: b = (x, y, z, 0) in Heis(Z_p))
-- W_c1 = [0,1,0,1,0,1,0,2,0,2,0,1,0,2,0,2]
-- ============================================================================
theorem heisTau2_class1_has_C16 (p : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1)
    (x y z : Int)
    (hx : ¬ ((p : Int) ∣ x)) (hy : ¬ ((p : Int) ∣ y)) (hxy : ¬ ((p : Int) ∣ x * y)) :
    ∃ (v : Elem p) (c : Walk (HeisTau2Cayley p hp x y z ⟨0, by decide⟩ hy) v v),
      c.IsCycle ∧ c.length = 16 := by
  have hp0 : p > 0 := by omega
  let e := mkElem hp0
  let t0 : Fin 2 := ⟨0, by decide⟩
  let t1 : Fin 2 := ⟨1, by decide⟩
  let G := HeisTau2Cayley p hp x y z t0 hy
  let v0  := e 0 0 0 t0
  let v1  := e 0 0 0 t1
  let v2  := e (-x) y (-z) t1
  let v3  := e (-x) y (-z) t0
  let v4  := e 0 (2*y) (-x*y) t0
  let v5  := e 0 (2*y) (-x*y) t1
  let v6  := e (-x) (3*y) (-z - x*y) t1
  let v7  := e (-x) (3*y) (-z - x*y) t0
  let v8  := e (-2*x) (2*y) (-2*z + x*y) t0
  let v9  := e (-2*x) (2*y) (-2*z + x*y) t1
  let v10 := e (-x) y (-z + 2*x*y) t1
  let v11 := e (-x) y (-z + 2*x*y) t0
  let v12 := e 0 (2*y) (x*y) t0
  let v13 := e 0 (2*y) (x*y) t1
  let v14 := e x y z t1
  let v15 := e x y z t0
  have mk_bi : ∀ (a b c : Int) (t : Fin 2) (a' b' c' : Int),
      a' = (a + if t.val = 1 then -(-x) else -x) →
      b' = b + (-y) →
      c' = c + (if t.val = 1 then -(-z + x * y) else (-z + x * y)) + a * (-y) →
      G.Adj (e a b c t) (e a' b' c' t) := by
    intro a b c t a' b' c' ha hb hc
    have hstep := adjT2_bi hp x y z t0 hy a b c t
    unfold invElemT2 at hstep
    simp only [t0, ↓reduceIte] at hstep
    rw [heisMulT2_mkElem] at hstep
    have ht_eq : (⟨(t.val + 0) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = t := by
      apply Fin.ext; rcases t with ⟨tv, htv⟩; simp; omega
    rw [ht_eq] at hstep
    rw [ha, hb, hc]; exact hstep
  have mk_b : ∀ (a b c : Int) (t : Fin 2) (a' b' c' : Int),
      a' = (a + if t.val = 1 then -x else x) →
      b' = b + y →
      c' = c + (if t.val = 1 then -z else z) + a * y →
      G.Adj (e a b c t) (e a' b' c' t) := by
    intro a b c t a' b' c' ha hb hc
    have hstep := adjT2_b hp x y z t0 hy a b c t
    have ht_eq : (⟨(t.val + 0) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = t := by
      apply Fin.ext; rcases t with ⟨tv, htv⟩; simp; omega
    rw [ht_eq] at hstep
    rw [ha, hb, hc]; exact hstep
  have h01   : G.Adj v0  v1  := by simpa [G, v0, v1, e, t0, t1] using adjT2_a0 hp x y z t0 hy 0 0 0 t0
  have h12   : G.Adj v1  v2  := mk_b 0 0 0 t1 (-x) y (-z) (by simp [t1]) (by omega) (by simp [t1])
  have h23   : G.Adj v2  v3  := by simpa [G, v2, v3, e, t0, t1] using adjT2_a0 hp x y z t0 hy (-x) y (-z) t1
  have h34   : G.Adj v3  v4  := mk_b (-x) y (-z) t0 0 (2*y) (-x*y) (by simp [t0]; omega) (by omega) (by simp [t0, Int.neg_mul]; omega)
  have h45   : G.Adj v4  v5  := by simpa [G, v4, v5, e, t0, t1] using adjT2_a0 hp x y z t0 hy 0 (2*y) (-x*y) t0
  have h56   : G.Adj v5  v6  := mk_b 0 (2*y) (-x*y) t1 (-x) (3*y) (-z - x*y) (by simp [t1]) (by omega) (by simp [t1, Int.neg_mul]; omega)
  have h67   : G.Adj v6  v7  := by simpa [G, v6, v7, e, t0, t1] using adjT2_a0 hp x y z t0 hy (-x) (3*y) (-z - x*y) t1
  have h78   : G.Adj v7  v8  := mk_bi (-x) (3*y) (-z - x*y) t0 (-2*x) (2*y) (-2*z + x*y) (by simp [t0]; omega) (by omega) (by simp [t0]; rw [Int.neg_mul_neg]; omega)
  have h89   : G.Adj v8  v9  := by simpa [G, v8, v9, e, t0, t1] using adjT2_a0 hp x y z t0 hy (-2*x) (2*y) (-2*z + x*y) t0
  have h910  : G.Adj v9  v10 := mk_bi (-2*x) (2*y) (-2*z + x*y) t1 (-x) y (-z + 2*x*y) (by simp [t1]; omega) (by omega) (by simp [t1, Int.neg_add, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega)
  have h1011 : G.Adj v10 v11 := by simpa [G, v10, v11, e, t0, t1] using adjT2_a0 hp x y z t0 hy (-x) y (-z + 2*x*y) t1
  have h1112 : G.Adj v11 v12 := mk_b (-x) y (-z + 2*x*y) t0 0 (2*y) (x*y) (by simp [t0]; omega) (by omega) (by simp [t0, Int.neg_mul, Int.mul_assoc]; omega)
  have h1213 : G.Adj v12 v13 := by simpa [G, v12, v13, e, t0, t1] using adjT2_a0 hp x y z t0 hy 0 (2*y) (x*y) t0
  have h1314 : G.Adj v13 v14 := mk_bi 0 (2*y) (x*y) t1 x y z (by simp [t1]) (by omega) (by simp [t1, Int.neg_add]; omega)
  have h1415 : G.Adj v14 v15 := by simpa [G, v14, v15, e, t0, t1] using adjT2_a0 hp x y z t0 hy x y z t1
  have h150  : G.Adj v15 v0  := mk_bi x y z t0 0 0 0 (by simp [t0]; omega) (by omega) (by simp [t0, Int.mul_neg]; omega)
  let w : Walk G v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56
      (.cons h67 (.cons h78 (.cons h89 (.cons h910 (.cons h1011
        (.cons h1112 (.cons h1213 (.cons h1314 (.cons h1415 (.cons h150 .nil)))))))))))))))
  refine ⟨v0, w, ?_, rfl⟩
  refine ⟨by change 3 ≤ 16; decide, ?_⟩
  simp only [w, Walk.support, List.tail_cons, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, List.nodup_nil⟩⟩
  all_goals
    repeat (first
      | constructor
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; left; decide)
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; right; left; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; omega))
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; right; right; left; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; left; omega) | (right; right; right; right; left; omega) | (right; right; right; right; right; omega))
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; right; right; right; first | (left; simp only [Int.neg_mul, Int.mul_assoc]; omega) | (right; left; simp only [Int.neg_mul, Int.mul_assoc]; omega) | (right; right; left; simp only [Int.neg_mul, Int.mul_assoc]; omega) | (right; right; right; simp only [Int.neg_mul, Int.mul_assoc]; omega)))

-- ============================================================================
-- MAIN THEOREM 2 (CLASS 2: b = (x, y, z, 1) in nontrivial coset)
-- W_c2 = [0,1,1,1,1,0,2,2,0,2,2,2,2,0,1,1]
-- ============================================================================
theorem heisTau2_class2_has_C16 (p : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1)
    (x y z : Int)
    (hx : ¬ ((p : Int) ∣ x)) (hy : ¬ ((p : Int) ∣ y)) (hxy : ¬ ((p : Int) ∣ x * y)) :
    ∃ (v : Elem p) (c : Walk (HeisTau2Cayley p hp x y z ⟨1, by decide⟩ hy) v v),
      c.IsCycle ∧ c.length = 16 := by
  have hp0 : p > 0 := by omega
  let e := mkElem hp0
  let t0 : Fin 2 := ⟨0, by decide⟩
  let t1 : Fin 2 := ⟨1, by decide⟩
  let G := HeisTau2Cayley p hp x y z t1 hy
  let v0  := e 0 0 0 t0
  let v1  := e 0 0 0 t1
  let v2  := e (-x) y (-z) t0
  let v3  := e 0 (2*y) (-x*y) t1
  let v4  := e (-x) (3*y) (-z - x*y) t0
  let v5  := e 0 (4*y) (-2*x*y) t1
  let v6  := e 0 (4*y) (-2*x*y) t0
  let v7  := e x (3*y) (z - 3*x*y) t1
  let v8  := e 0 (2*y) (-3*x*y) t0
  let v9  := e 0 (2*y) (-3*x*y) t1
  let v10 := e (-x) y (-z - 2*x*y) t0
  let v11 := e 0 0 (-2*x*y) t1
  let v12 := e (-x) (-y) (-z - x*y) t0
  let v13 := e 0 (-2*y) (-x*y) t1
  let v14 := e 0 (-2*y) (-x*y) t0
  let v15 := e x (-y) (z - x*y) t1
  have mk_b : ∀ (a b c : Int) (t t' : Fin 2) (a' b' c' : Int),
      t' = ⟨(t.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ →
      a' = (a + if t.val = 1 then -x else x) →
      b' = b + y →
      c' = c + (if t.val = 1 then -z else z) + a * y →
      G.Adj (e a b c t) (e a' b' c' t') := by
    intro a b c t t' a' b' c' ht ha hb hc
    have hstep := adjT2_b hp x y z t1 hy a b c t
    rw [ht, ha, hb, hc]; exact hstep
  have mk_bi : ∀ (a b c : Int) (t t' : Fin 2) (a' b' c' : Int),
      t' = ⟨(t.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ →
      a' = (a + if t.val = 1 then -x else x) →
      b' = b + (-y) →
      c' = c + (if t.val = 1 then -(z - x * y) else (z - x * y)) + a * (-y) →
      G.Adj (e a b c t) (e a' b' c' t') := by
    intro a b c t t' a' b' c' ht ha hb hc
    have hstep := adjT2_bi hp x y z t1 hy a b c t
    unfold invElemT2 at hstep
    simp only [t1, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hstep
    rw [heisMulT2_mkElem] at hstep
    rw [ht, ha, hb, hc]; exact hstep
  have h01   : G.Adj v0  v1  := by simpa [G, v0, v1, e, t0, t1] using adjT2_a0 hp x y z t1 hy 0 0 0 t0
  have h12   : G.Adj v1  v2  := mk_b 0 0 0 t1 t0 (-x) y (-z) (by decide) (by simp [t1]) (by omega) (by simp [t1])
  have h23   : G.Adj v2  v3  := mk_b (-x) y (-z) t0 t1 0 (2*y) (-x*y) (by decide) (by simp [t0]; omega) (by omega) (by simp [t0, Int.neg_mul]; omega)
  have h34   : G.Adj v3  v4  := mk_b 0 (2*y) (-x*y) t1 t0 (-x) (3*y) (-z - x*y) (by decide) (by simp [t1]) (by omega) (by simp [t1, Int.neg_mul]; omega)
  have h45   : G.Adj v4  v5  := mk_b (-x) (3*y) (-z - x*y) t0 t1 0 (4*y) (-2*x*y) (by decide) (by simp [t0]; omega) (by omega) (by simp [t0, Int.neg_mul, Int.mul_assoc]; omega)
  have h56   : G.Adj v5  v6  := by simpa [G, v5, v6, e, t0, t1] using adjT2_a0 hp x y z t1 hy 0 (4*y) (-2*x*y) t1
  have h67   : G.Adj v6  v7  := mk_bi 0 (4*y) (-2*x*y) t0 t1 x (3*y) (z - 3*x*y) (by decide) (by simp [t0]) (by omega) (by simp [t0, Int.neg_mul, Int.mul_assoc]; omega)
  have h78   : G.Adj v7  v8  := mk_bi x (3*y) (z - 3*x*y) t1 t0 0 (2*y) (-3*x*y) (by decide) (by simp [t1]; omega) (by omega) (by simp [t1, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega)
  have h89   : G.Adj v8  v9  := by simpa [G, v8, v9, e, t0, t1] using adjT2_a0 hp x y z t1 hy 0 (2*y) (-3*x*y) t0
  have h910  : G.Adj v9  v10 := mk_bi 0 (2*y) (-3*x*y) t1 t0 (-x) y (-z - 2*x*y) (by decide) (by simp [t1]) (by omega) (by simp [t1, Int.neg_mul, Int.mul_assoc]; omega)
  have h1011 : G.Adj v10 v11 := mk_bi (-x) y (-z - 2*x*y) t0 t1 0 0 (-2*x*y) (by decide) (by simp [t0]; omega) (by omega) (by simp [t0, Int.neg_mul, Int.mul_neg, Int.mul_assoc]; omega)
  have h1112 : G.Adj v11 v12 := mk_bi 0 0 (-2*x*y) t1 t0 (-x) (-y) (-z - x*y) (by decide) (by simp [t1]) (by omega) (by simp [t1, Int.neg_mul, Int.mul_assoc]; omega)
  have h1213 : G.Adj v12 v13 := mk_bi (-x) (-y) (-z - x*y) t0 t1 0 (-2*y) (-x*y) (by decide) (by simp [t0]; omega) (by omega) (by simp [t0, Int.neg_mul, Int.mul_neg]; omega)
  have h1314 : G.Adj v13 v14 := by simpa [G, v13, v14, e, t0, t1] using adjT2_a0 hp x y z t1 hy 0 (-2*y) (-x*y) t1
  have h1415 : G.Adj v14 v15 := mk_b 0 (-2*y) (-x*y) t0 t1 x (-y) (z - x*y) (by decide) (by simp [t0]) (by omega) (by simp [t0, Int.neg_mul]; omega)
  have h150  : G.Adj v15 v0  := mk_b x (-y) (z - x*y) t1 t0 0 0 0 (by decide) (by simp [t1]; omega) (by omega) (by simp [t1]; omega)
  let w : Walk G v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56
      (.cons h67 (.cons h78 (.cons h89 (.cons h910 (.cons h1011
        (.cons h1112 (.cons h1213 (.cons h1314 (.cons h1415 (.cons h150 .nil)))))))))))))))
  refine ⟨v0, w, ?_, rfl⟩
  refine ⟨by change 3 ≤ 16; decide, ?_⟩
  simp only [w, Walk.support, List.tail_cons, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, List.nodup_nil⟩⟩
  all_goals
    repeat (first
      | constructor
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; left; decide)
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; right; left; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; omega))
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; right; right; left; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; left; omega) | (right; right; right; right; left; omega) | (right; right; right; right; right; omega))
      | (apply mkElem_ne_T2 hp hodd hx hy hxy; right; right; right; first | (left; simp only [Int.neg_mul, Int.mul_assoc]; omega) | (right; left; simp only [Int.neg_mul, Int.mul_assoc]; omega) | (right; right; left; simp only [Int.neg_mul, Int.mul_assoc]; omega) | (right; right; right; simp only [Int.neg_mul, Int.mul_assoc]; omega)))

#print axioms tau2_is_hom
#print axioms tau2_invol
#print axioms heisMulT2_one_left
#print axioms heisMulT2_one_right
#print axioms heisMulT2_assoc
#print axioms tau2_conj_transitive_on_invols
#print axioms heisTau2_class1_has_C16
#print axioms heisTau2_class2_has_C16

end AgentHeisenbergTau2
