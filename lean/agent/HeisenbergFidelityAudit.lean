/-
Phase 4 Task A.4: Fidelity Audit in Lean 4 for Gamma_p = Heis(Z_p) x|_{tau1} C_2.
New file, new namespace `AgentHeisenbergAudit`. Never edits existing files.

Proves symbolically for ALL p >= 3 (0 sorry, 0 native_decide, pure standard axioms):
1. `tau1_is_hom` & `tau1_invol`: tau_1(a,b,c) = (-a,-b,c) is an involutive automorphism of Heis(Z_p).
2. `heisMul_one_left`, `heisMul_one_right`, `heisMul_assoc`: exact group laws of Gamma_p.
3. `g0_sq`, `g1_sq`, `g2_sq`: each generator g_0, g_1, g_2 is an involution.
4. `heisCayley_three_regular`: for every vertex u in Gamma_p, the 3 neighbors u*g0, u*g1, u*g2
   are pairwise distinct and distinct from u.
5. `w16_product_eq_one`: the 16-fold product along W16 equals the identity (0,0,0,0).
-/

namespace AgentHeisenbergAudit

abbrev Elem (p : Nat) := Fin p × Fin p × Fin p × Fin 2

def fneg {p : Nat} (hp : p > 0) (x : Fin p) : Fin p :=
  ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩

def fadd {p : Nat} (hp : p > 0) (x y : Fin p) : Fin p :=
  ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩

def fmul {p : Nat} (hp : p > 0) (x y : Fin p) : Fin p :=
  ⟨(x.val * y.val) % p, Nat.mod_lt _ hp⟩

def heisMul {p : Nat} (hp : p > 0) (e1 e2 : Elem p) : Elem p :=
  let (a1, b1, c1, t1) := e1
  let (a2, b2, c2, t2) := e2
  let a2' := if t1.val = 1 then fneg hp a2 else a2
  let b2' := if t1.val = 1 then fneg hp b2 else b2
  (fadd hp a1 a2',
   fadd hp b1 b2',
   fadd hp (fadd hp c1 c2) (fmul hp a1 b2'),
   ⟨(t1.val + t2.val) % 2, Nat.mod_lt _ (by decide)⟩)

def oneElem {p : Nat} (hp : p > 0) : Elem p :=
  (⟨0, hp⟩, ⟨0, hp⟩, ⟨0, hp⟩, ⟨0, by decide⟩)

def g0 {p : Nat} (hp : p ≥ 3) : Elem p :=
  (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by decide⟩)

def g1 {p : Nat} (hp : p ≥ 3) : Elem p :=
  (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by decide⟩)

def g2 {p : Nat} (hp : p ≥ 3) : Elem p :=
  (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by decide⟩)

def ofInt {p : Nat} (hp : p > 0) (z : Int) : Fin p :=
  ⟨(z % (p : Int)).toNat, by
    have h1 : 0 ≤ z % (p : Int) := Int.emod_nonneg z (by omega)
    have h2 : z % (p : Int) < (p : Int) := Int.emod_lt_of_pos z (by omega)
    omega⟩

def mkElem {p : Nat} (hp : p > 0) (a b c : Int) (t : Fin 2) : Elem p :=
  (ofInt hp a, ofInt hp b, ofInt hp c, t)

private theorem toNat_ofInt_eq {p : Nat} (hp : p > 0) (z : Int) :
    ((ofInt hp z).val : Int) = z % (p : Int) := by
  simp only [ofInt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

private theorem ofInt_of_fin {p : Nat} (hp : p > 0) (a : Fin p) :
    ofInt hp (a.val : Int) = a := by
  apply Fin.ext
  have h1 := toNat_ofInt_eq hp (a.val : Int)
  have h2 : (a.val : Int) % (p : Int) = (a.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem ofInt_add {p : Nat} (hp : p > 0) (x y : Int) :
    fadd hp (ofInt hp x) (ofInt hp y) = ofInt hp (x + y) := by
  apply Fin.ext
  have hx := toNat_ofInt_eq hp x
  have hy := toNat_ofInt_eq hp y
  have hxy := toNat_ofInt_eq hp (x + y)
  have hmod : (x % (p : Int) + y % (p : Int)) % (p : Int) = (x + y) % (p : Int) := by
    rw [← Int.add_emod]
  have hfinal : ((fadd hp (ofInt hp x) (ofInt hp y)).val : Int) = ((ofInt hp (x + y)).val : Int) := by
    simp only [fadd]
    rw [Int.natCast_emod, Int.natCast_add, hx, hy, hmod, ← hxy]
  omega

private theorem ofInt_neg {p : Nat} (hp : p > 0) (x : Int) :
    fneg hp (ofInt hp x) = ofInt hp (-x) := by
  apply Fin.ext
  have hx := toNat_ofInt_eq hp x
  have hnx := toNat_ofInt_eq hp (-x)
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
  have hx := toNat_ofInt_eq hp x
  have hy := toNat_ofInt_eq hp y
  have hxy := toNat_ofInt_eq hp (x * y)
  have hmod : (x % (p : Int) * (y % (p : Int))) % (p : Int) = (x * y) % (p : Int) := by
    rw [← Int.mul_emod]
  have hfinal : ((fmul hp (ofInt hp x) (ofInt hp y)).val : Int) = ((ofInt hp (x * y)).val : Int) := by
    simp only [fmul]
    rw [Int.natCast_emod, Int.natCast_mul, hx, hy, hmod, ← hxy]
  omega

private theorem heisMul_mkElem {p : Nat} (hp : p > 0) (a1 b1 c1 a2 b2 c2 : Int) (t1 t2 : Fin 2) :
    heisMul hp (mkElem hp a1 b1 c1 t1) (mkElem hp a2 b2 c2 t2) =
    mkElem hp
      (a1 + if t1.val = 1 then -a2 else a2)
      (b1 + if t1.val = 1 then -b2 else b2)
      (c1 + c2 + a1 * (if t1.val = 1 then -b2 else b2))
      ⟨(t1.val + t2.val) % 2, Nat.mod_lt _ (by decide)⟩ := by
  unfold heisMul mkElem
  by_cases h : t1.val = 1
  · simp [h, ofInt_neg, ofInt_add, ofInt_mul]
  · simp [h, ofInt_add, ofInt_mul]

private theorem elem_eq_mkElem {p : Nat} (hp : p > 0) (e : Elem p) :
    e = mkElem hp (e.1.val : Int) (e.2.1.val : Int) (e.2.2.1.val : Int) e.2.2.2 := by
  rcases e with ⟨a, b, c, t⟩
  unfold mkElem
  rw [ofInt_of_fin hp a, ofInt_of_fin hp b, ofInt_of_fin hp c]

-- 1. tau_1 is an involutive automorphism of Heis(Z_p) for ALL p > 0
def heisSubMul {p : Nat} (hp : p > 0) (x y : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  (fadd hp x.1 y.1, fadd hp x.2.1 y.2.1, fadd hp (fadd hp x.2.2 y.2.2) (fmul hp x.1 y.2.1))

def tau1 {p : Nat} (hp : p > 0) (x : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  (fneg hp x.1, fneg hp x.2.1, x.2.2)

theorem tau1_is_hom {p : Nat} (hp : p > 0) (x y : Fin p × Fin p × Fin p) :
    tau1 hp (heisSubMul hp x y) = heisSubMul hp (tau1 hp x) (tau1 hp y) := by
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  rw [← ofInt_of_fin hp a1, ← ofInt_of_fin hp b1, ← ofInt_of_fin hp c1,
      ← ofInt_of_fin hp a2, ← ofInt_of_fin hp b2, ← ofInt_of_fin hp c2]
  simp only [tau1, heisSubMul, ofInt_add, ofInt_neg, ofInt_mul]
  refine Prod.ext (congrArg (ofInt hp) (by omega))
    (Prod.ext (congrArg (ofInt hp) (by omega))
      (congrArg (ofInt hp) (by rw [Int.neg_mul_neg])))

theorem tau1_invol {p : Nat} (hp : p > 0) (x : Fin p × Fin p × Fin p) :
    tau1 hp (tau1 hp x) = x := by
  rcases x with ⟨a, b, c⟩
  rw [← ofInt_of_fin hp a, ← ofInt_of_fin hp b, ← ofInt_of_fin hp c]
  simp only [tau1, ofInt_neg]
  refine Prod.ext (congrArg (ofInt hp) (by omega))
    (Prod.ext (congrArg (ofInt hp) (by omega)) rfl)

-- 2. Group laws (identity & full associativity) for ALL p > 0
theorem heisMul_one_left {p : Nat} (hp : p > 0) (e : Elem p) :
    heisMul hp (oneElem hp) e = e := by
  rw [elem_eq_mkElem hp e]
  have h1 : oneElem hp = mkElem hp 0 0 0 ⟨0, by decide⟩ := by unfold oneElem mkElem ofInt; rfl
  rw [h1, heisMul_mkElem]
  rcases e with ⟨a, b, c, ⟨t, ht⟩⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [mkElem]

theorem heisMul_one_right {p : Nat} (hp : p > 0) (e : Elem p) :
    heisMul hp e (oneElem hp) = e := by
  rw [elem_eq_mkElem hp e]
  have h1 : oneElem hp = mkElem hp 0 0 0 ⟨0, by decide⟩ := by unfold oneElem mkElem ofInt; rfl
  rw [h1, heisMul_mkElem]
  rcases e with ⟨a, b, c, ⟨t, ht⟩⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [mkElem]

theorem heisMul_assoc {p : Nat} (hp : p > 0) (x y z : Elem p) :
    heisMul hp (heisMul hp x y) z = heisMul hp x (heisMul hp y z) := by
  rw [elem_eq_mkElem hp x, elem_eq_mkElem hp y, elem_eq_mkElem hp z]
  rw [heisMul_mkElem, heisMul_mkElem, heisMul_mkElem, heisMul_mkElem]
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
          simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
          omega)) rfl))

-- 3. Each generator g_0, g_1, g_2 is an involution for ALL p >= 3
private theorem g0_eq {p : Nat} (hp : p ≥ 3) :
    g0 hp = mkElem (by omega) 0 0 0 ⟨1, by decide⟩ := by unfold g0 mkElem ofInt; rfl

private theorem g1_eq {p : Nat} (hp : p ≥ 3) :
    g1 hp = mkElem (by omega) 1 0 0 ⟨1, by decide⟩ := by
  have hp0 : p > 0 := by omega
  have h1 : (⟨1, by omega⟩ : Fin p) = ofInt hp0 1 := (ofInt_of_fin hp0 ⟨1, by omega⟩).symm
  unfold g1 mkElem; rw [h1]; rfl

private theorem g2_eq {p : Nat} (hp : p ≥ 3) :
    g2 hp = mkElem (by omega) 0 1 0 ⟨1, by decide⟩ := by
  have hp0 : p > 0 := by omega
  have h1 : (⟨1, by omega⟩ : Fin p) = ofInt hp0 1 := (ofInt_of_fin hp0 ⟨1, by omega⟩).symm
  unfold g2 mkElem; rw [h1]; rfl

theorem g0_sq {p : Nat} (hp : p ≥ 3) : heisMul (by omega) (g0 hp) (g0 hp) = oneElem (by omega) := by
  rw [g0_eq hp, heisMul_mkElem]; unfold oneElem mkElem ofInt; simp

theorem g1_sq {p : Nat} (hp : p ≥ 3) : heisMul (by omega) (g1 hp) (g1 hp) = oneElem (by omega) := by
  rw [g1_eq hp, heisMul_mkElem]; unfold oneElem mkElem ofInt; simp

theorem g2_sq {p : Nat} (hp : p ≥ 3) : heisMul (by omega) (g2 hp) (g2 hp) = oneElem (by omega) := by
  rw [g2_eq hp, heisMul_mkElem]; unfold oneElem mkElem ofInt; simp

-- 4. 3-regularity: for every u in Gamma_p, u*g0, u*g1, u*g2 are pairwise distinct and distinct from u
private theorem ofInt_ne_one {p : Nat} (hp : p ≥ 3) {x y : Int} (h : x - y = 1 ∨ x - y = -1) :
    ofInt (by omega : p > 0) x ≠ ofInt (by omega : p > 0) y := by
  intro heq
  have hp0 : p > 0 := by omega
  have hx := toNat_ofInt_eq hp0 x
  have hy := toNat_ofInt_eq hp0 y
  have hval := congrArg Fin.val heq
  have hmod : x % (p : Int) = y % (p : Int) := by omega
  have hsub : (x - y) % (p : Int) = 0 := by rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  rcases h with h | h <;> rw [h] at hsub
  · have : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega); omega
  · have : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
      have : (-1 : Int) = -1 * (p : Int) + ((p : Int) - 1) := by omega
      rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem heisCayley_three_regular {p : Nat} (hp : p ≥ 3) (u : Elem p) :
    let hp0 : p > 0 := by omega
    let n0 := heisMul hp0 u (g0 hp)
    let n1 := heisMul hp0 u (g1 hp)
    let n2 := heisMul hp0 u (g2 hp)
    n0 ≠ u ∧ n1 ≠ u ∧ n2 ≠ u ∧ n0 ≠ n1 ∧ n0 ≠ n2 ∧ n1 ≠ n2 := by
  have hp0 : p > 0 := by omega
  dsimp only
  rw [elem_eq_mkElem hp0 u, g0_eq hp, g1_eq hp, g2_eq hp]
  rw [heisMul_mkElem, heisMul_mkElem, heisMul_mkElem]
  rcases u with ⟨a, b, c, ⟨t, ht⟩⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl <;>
  · simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have ht' := congrArg (fun x => x.2.2.2.val) h; simp [mkElem] at ht'
    · intro h; have ht' := congrArg (fun x => x.2.2.2.val) h; simp [mkElem] at ht'
    · intro h; have ht' := congrArg (fun x => x.2.2.2.val) h; simp [mkElem] at ht'
    · intro h; exact ofInt_ne_one hp (by omega) (congrArg (fun x => x.1) h)
    · intro h; exact ofInt_ne_one hp (by omega) (congrArg (fun x => x.2.1) h)
    · intro h; exact ofInt_ne_one hp (by omega) (congrArg (fun x => x.1) h)

-- 5. W16 multiplies to the identity for ALL p >= 3
def evalWord {p : Nat} (hp : p ≥ 3) (w : List Nat) : Elem p :=
  w.foldl (fun acc ch =>
    heisMul (by omega) acc (match ch with | 0 => g0 hp | 1 => g1 hp | _ => g2 hp))
    (oneElem (by omega))

def W16 : List Nat := [0, 1, 2, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 2, 1]

theorem w16_product_eq_one {p : Nat} (hp : p ≥ 3) :
    evalWord hp W16 = oneElem (by omega) := by
  have hp0 : p > 0 := by omega
  have h1 : oneElem hp0 = mkElem hp0 0 0 0 ⟨0, by decide⟩ := by unfold oneElem mkElem ofInt; rfl
  simp only [evalWord, W16, List.foldl, h1, g0_eq hp, g1_eq hp, g2_eq hp]
  repeat rw [heisMul_mkElem]
  simp [mkElem]

#print axioms tau1_is_hom
#print axioms tau1_invol
#print axioms heisMul_one_left
#print axioms heisMul_one_right
#print axioms heisMul_assoc
#print axioms g0_sq
#print axioms g1_sq
#print axioms g2_sq
#print axioms heisCayley_three_regular
#print axioms w16_product_eq_one

end AgentHeisenbergAudit
