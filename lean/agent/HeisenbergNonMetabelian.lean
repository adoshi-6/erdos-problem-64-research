/-
Phase 3 (Infinite Non-Metabelian Theorem):
Universal simple 16-cycle in EVERY Heisenberg semidirect product
  Gamma_p = Heis(Z_p) x|_{tau1} C_2  (order 2 p^3, derived length 3, non-metabelian)
for EVERY integer p >= 3 (in particular every odd prime p >= 3).

Verified on Lean 4.37.0-rc2 with 0 sorry, 0 native_decide, pure standard axioms.
-/

namespace AgentHeisenbergNonMetabelian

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

/-- Elements of Heis(Z_p) x|_{tau1} C_2 represented as (a, b, c, t) in (Z/pZ)^3 x Z/2Z. -/
abbrev Elem (p : Nat) := Fin p × Fin p × Fin p × Fin 2

def fneg {p : Nat} (hp : p > 0) (x : Fin p) : Fin p :=
  ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩

def fadd {p : Nat} (hp : p > 0) (x y : Fin p) : Fin p :=
  ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩

def fmul {p : Nat} (hp : p > 0) (x y : Fin p) : Fin p :=
  ⟨(x.val * y.val) % p, Nat.mod_lt _ hp⟩

/-- Group multiplication in Heis(Z_p) x|_{tau1} C_2 where tau1(a, b, c) = (-a, -b, c). -/
def heisMul {p : Nat} (hp : p > 0) (e1 e2 : Elem p) : Elem p :=
  let (a1, b1, c1, t1) := e1
  let (a2, b2, c2, t2) := e2
  let a2' := if t1.val = 1 then fneg hp a2 else a2
  let b2' := if t1.val = 1 then fneg hp b2 else b2
  (fadd hp a1 a2',
   fadd hp b1 b2',
   fadd hp (fadd hp c1 c2) (fmul hp a1 b2'),
   ⟨(t1.val + t2.val) % 2, Nat.mod_lt _ (by decide)⟩)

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
  have h1 : ((ofInt hp (a.val : Int)).val : Int) = (a.val : Int) % (p : Int) := toNat_ofInt_eq hp _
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
  have hval : (p - (ofInt hp x).val) % p = (ofInt hp (-x)).val := by
    by_cases h0 : (ofInt hp x).val = 0
    · have hxzero : x % (p : Int) = 0 := by omega
      rw [hxzero, Int.zero_add] at hsum
      have : (-x) % (p : Int) = 0 := by
        rw [Int.emod_eq_of_lt hnx0 hnxp] at hsum
        exact hsum
      rw [h0, Nat.sub_zero, Nat.mod_self]
      omega
    · have hxpos : 0 < x % (p : Int) := by omega
      have hsublt : p - (ofInt hp x).val < p := by omega
      rw [Nat.mod_eq_of_lt hsublt]
      have hsum_eq : x % (p : Int) + (-x) % (p : Int) = (p : Int) := by
        by_cases hge : x % (p : Int) + (-x) % (p : Int) < (p : Int)
        · rw [Int.emod_eq_of_lt (by omega) hge] at hsum; omega
        · have hlt2 : x % (p : Int) + (-x) % (p : Int) - (p : Int) < (p : Int) := by omega
          have hsub_mod : (x % (p : Int) + (-x) % (p : Int) - (p : Int)) % (p : Int) = 0 := by
            rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
            exact hsum
          rw [Int.emod_eq_of_lt (by omega) hlt2] at hsub_mod
          omega
      omega
  exact hval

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

private theorem g0_eq {p : Nat} (hp : p ≥ 3) :
    g0 hp = mkElem (by omega) 0 0 0 ⟨1, by decide⟩ := by
  unfold g0 mkElem ofInt; rfl

private theorem g1_eq {p : Nat} (hp : p ≥ 3) :
    g1 hp = mkElem (by omega) 1 0 0 ⟨1, by decide⟩ := by
  have hp0 : p > 0 := by omega
  have h1 : (⟨1, by omega⟩ : Fin p) = ofInt hp0 1 := (ofInt_of_fin hp0 ⟨1, by omega⟩).symm
  unfold g1 mkElem
  rw [h1]
  rfl

private theorem g2_eq {p : Nat} (hp : p ≥ 3) :
    g2 hp = mkElem (by omega) 0 1 0 ⟨1, by decide⟩ := by
  have hp0 : p > 0 := by omega
  have h1 : (⟨1, by omega⟩ : Fin p) = ofInt hp0 1 := (ofInt_of_fin hp0 ⟨1, by omega⟩).symm
  unfold g2 mkElem
  rw [h1]
  rfl

theorem heisMul_g0_invol {p : Nat} (hp : p ≥ 3) (e : Elem p) :
    heisMul (by omega) (heisMul (by omega) e (g0 hp)) (g0 hp) = e := by
  rcases e with ⟨a, b, c, t⟩
  have hp0 : p > 0 := by omega
  rw [← ofInt_of_fin hp0 a, ← ofInt_of_fin hp0 b, ← ofInt_of_fin hp0 c, g0_eq hp]
  change heisMul hp0 (heisMul hp0 (mkElem hp0 a.val b.val c.val t) (mkElem hp0 0 0 0 ⟨1, by decide⟩))
    (mkElem hp0 0 0 0 ⟨1, by decide⟩) = mkElem hp0 a.val b.val c.val t
  rw [heisMul_mkElem, heisMul_mkElem]
  rcases t with ⟨tv, htv⟩
  have hcases : tv = 0 ∨ tv = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [mkElem]

theorem heisMul_g1_invol {p : Nat} (hp : p ≥ 3) (e : Elem p) :
    heisMul (by omega) (heisMul (by omega) e (g1 hp)) (g1 hp) = e := by
  rcases e with ⟨a, b, c, t⟩
  have hp0 : p > 0 := by omega
  rw [← ofInt_of_fin hp0 a, ← ofInt_of_fin hp0 b, ← ofInt_of_fin hp0 c, g1_eq hp]
  change heisMul hp0 (heisMul hp0 (mkElem hp0 a.val b.val c.val t) (mkElem hp0 1 0 0 ⟨1, by decide⟩))
    (mkElem hp0 1 0 0 ⟨1, by decide⟩) = mkElem hp0 a.val b.val c.val t
  rw [heisMul_mkElem, heisMul_mkElem]
  rcases t with ⟨tv, htv⟩
  have hcases : tv = 0 ∨ tv = 1 := by omega
  rcases hcases with rfl | rfl <;>
  · simp [mkElem]; exact congrArg (ofInt hp0) (by omega)

theorem heisMul_g2_invol {p : Nat} (hp : p ≥ 3) (e : Elem p) :
    heisMul (by omega) (heisMul (by omega) e (g2 hp)) (g2 hp) = e := by
  rcases e with ⟨a, b, c, t⟩
  have hp0 : p > 0 := by omega
  rw [← ofInt_of_fin hp0 a, ← ofInt_of_fin hp0 b, ← ofInt_of_fin hp0 c, g2_eq hp]
  change heisMul hp0 (heisMul hp0 (mkElem hp0 a.val b.val c.val t) (mkElem hp0 0 1 0 ⟨1, by decide⟩))
    (mkElem hp0 0 1 0 ⟨1, by decide⟩) = mkElem hp0 a.val b.val c.val t
  rw [heisMul_mkElem, heisMul_mkElem]
  rcases t with ⟨tv, htv⟩
  have hcases : tv = 0 ∨ tv = 1 := by omega
  rcases hcases with rfl | rfl <;>
  · simp [mkElem]
    exact ⟨congrArg (ofInt hp0) (by omega), congrArg (ofInt hp0) (by omega)⟩

/-- The actual SimpleGraph Cay(Heis(Z_p) x|_{tau1} C_2, {g0, g1, g2}) for ALL p >= 3. -/
def HeisCayley (p : Nat) (hp : p ≥ 3) : SimpleGraph (Elem p) where
  Adj u v :=
    v = heisMul (by omega) u (g0 hp) ∨
    v = heisMul (by omega) u (g1 hp) ∨
    v = heisMul (by omega) u (g2 hp)
  symm := by
    intro u v h
    rcases h with rfl | rfl | rfl
    · exact Or.inl (heisMul_g0_invol hp u).symm
    · exact Or.inr (Or.inl (heisMul_g1_invol hp u).symm)
    · exact Or.inr (Or.inr (heisMul_g2_invol hp u).symm)
  loopless := by
    intro v h
    rcases v with ⟨a, b, c, t⟩
    rcases h with h | h | h
    · have ht := congrArg (fun x => x.2.2.2.val) h; simp [heisMul, g0] at ht; omega
    · have ht := congrArg (fun x => x.2.2.2.val) h; simp [heisMul, g1] at ht; omega
    · have ht := congrArg (fun x => x.2.2.2.val) h; simp [heisMul, g2] at ht; omega

private theorem ofInt_ne_of_diff {p : Nat} (hp : p ≥ 3) {x y : Int}
    (h1 : x - y = 1 ∨ x - y = -1 ∨ x - y = 2 ∨ x - y = -2) :
    ofInt (by omega : p > 0) x ≠ ofInt (by omega : p > 0) y := by
  intro heq
  have hp0 : p > 0 := by omega
  have hx := toNat_ofInt_eq hp0 x
  have hy := toNat_ofInt_eq hp0 y
  have hval := congrArg Fin.val heq
  have hmod : x % (p : Int) = y % (p : Int) := by omega
  have hsub : (x - y) % (p : Int) = 0 := by
    rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  rcases h1 with h | h | h | h <;> rw [h] at hsub
  · have : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega); omega
  · have : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
      have hlt : (p : Int) - 1 < (p : Int) := by omega
      have hge : (0 : Int) ≤ (p : Int) - 1 := by omega
      have : (-1 : Int) = -1 * (p : Int) + ((p : Int) - 1) := by omega
      rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt hge hlt]
    omega
  · have : (2 : Int) % (p : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega); omega
  · have : (-2 : Int) % (p : Int) = (p : Int) - 2 := by
      have hlt : (p : Int) - 2 < (p : Int) := by omega
      have hge : (0 : Int) ≤ (p : Int) - 2 := by omega
      have : (-2 : Int) = -1 * (p : Int) + ((p : Int) - 2) := by omega
      rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt hge hlt]
    omega

private theorem mkElem_ne {p : Nat} (hp : p ≥ 3)
    {a1 b1 c1 a2 b2 c2 : Int} {t1 t2 : Fin 2}
    (h : t1 ≠ t2 ∨
         (a1 - a2 = 1 ∨ a1 - a2 = -1 ∨ a1 - a2 = 2 ∨ a1 - a2 = -2) ∨
         (b1 - b2 = 1 ∨ b1 - b2 = -1 ∨ b1 - b2 = 2 ∨ b1 - b2 = -2) ∨
         (c1 - c2 = 1 ∨ c1 - c2 = -1 ∨ c1 - c2 = 2 ∨ c1 - c2 = -2)) :
    mkElem (by omega : p > 0) a1 b1 c1 t1 ≠ mkElem (by omega : p > 0) a2 b2 c2 t2 := by
  intro heq
  rcases h with ht | ha | hb | hc
  · exact ht (congrArg (fun x => x.2.2.2) heq)
  · exact ofInt_ne_of_diff hp ha (congrArg (fun x => x.1) heq)
  · exact ofInt_ne_of_diff hp hb (congrArg (fun x => x.2.1) heq)
  · exact ofInt_ne_of_diff hp hc (congrArg (fun x => x.2.2.1) heq)

private theorem adj_g0 {p : Nat} (hp : p ≥ 3) (a b c : Int) (t : Fin 2) :
    (HeisCayley p hp).Adj
      (mkElem (by omega) a b c t)
      (mkElem (by omega) a b c ⟨(t.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
  left
  rw [g0_eq hp, heisMul_mkElem]
  by_cases h : t.val = 1 <;> simp [h]

private theorem adj_g1 {p : Nat} (hp : p ≥ 3) (a b c : Int) (t : Fin 2) :
    (HeisCayley p hp).Adj
      (mkElem (by omega) a b c t)
      (mkElem (by omega) (a + if t.val = 1 then -1 else 1) b c ⟨(t.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
  right; left
  rw [g1_eq hp, heisMul_mkElem]
  by_cases h : t.val = 1 <;> simp [h]

private theorem adj_g2 {p : Nat} (hp : p ≥ 3) (a b c : Int) (t : Fin 2) :
    (HeisCayley p hp).Adj
      (mkElem (by omega) a b c t)
      (mkElem (by omega) a (b + if t.val = 1 then -1 else 1) (c + a * (if t.val = 1 then -1 else 1)) ⟨(t.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
  right; right
  rw [g2_eq hp, heisMul_mkElem]
  by_cases h : t.val = 1 <;> simp [h]

/--
MAIN INFINITE NON-METABELIAN THEOREM:
For EVERY integer p >= 3 (in particular, every odd prime p >= 3),
the non-metabelian (derived length 3) cubic Cayley graph
  Cay(Heis(Z_p) x|_{tau1} C_2, {g0, g1, g2})
contains an explicit simple 16-cycle (Walk.IsCycle of length 16 = 2^4)
via the universal word W16_Heis = [0,1,2,1,2,0,1,2,0,2,1,2,1,0,2,1].
-/
theorem heisenberg_semidirect_has_C16 (p : Nat) (hp : p ≥ 3) :
    ∃ (v : Elem p) (c : Walk (HeisCayley p hp) v v),
      c.IsCycle ∧ c.length = 16 := by
  have hp0 : p > 0 := by omega
  let e := mkElem hp0
  let t0 : Fin 2 := ⟨0, by decide⟩
  let t1 : Fin 2 := ⟨1, by decide⟩
  let v0  := e   0   0   0 t0
  let v1  := e   0   0   0 t1
  let v2  := e (-1)  0   0 t0
  let v3  := e (-1)  1 (-1) t1
  let v4  := e (-2)  1 (-1) t0
  let v5  := e (-2)  2 (-3) t1
  let v6  := e (-2)  2 (-3) t0
  let v7  := e (-1)  2 (-3) t1
  let v8  := e (-1)  1 (-2) t0
  let v9  := e (-1)  1 (-2) t1
  let v10 := e (-1)  0 (-1) t0
  let v11 := e   0   0 (-1) t1
  let v12 := e   0 (-1) (-1) t0
  let v13 := e   1 (-1) (-1) t1
  let v14 := e   1 (-1) (-1) t0
  let v15 := e   1   0   0 t1
  have h01   : (HeisCayley p hp).Adj v0  v1  := by simpa [v0, v1, e, t0, t1] using adj_g0 hp 0 0 0 t0
  have h12   : (HeisCayley p hp).Adj v1  v2  := by simpa [v1, v2, e, t0, t1] using adj_g1 hp 0 0 0 t1
  have h23   : (HeisCayley p hp).Adj v2  v3  := by simpa [v2, v3, e, t0, t1] using adj_g2 hp (-1) 0 0 t0
  have h34   : (HeisCayley p hp).Adj v3  v4  := by simpa [v3, v4, e, t0, t1] using adj_g1 hp (-1) 1 (-1) t1
  have h45   : (HeisCayley p hp).Adj v4  v5  := by simpa [v4, v5, e, t0, t1] using adj_g2 hp (-2) 1 (-1) t0
  have h56   : (HeisCayley p hp).Adj v5  v6  := by simpa [v5, v6, e, t0, t1] using adj_g0 hp (-2) 2 (-3) t1
  have h67   : (HeisCayley p hp).Adj v6  v7  := by simpa [v6, v7, e, t0, t1] using adj_g1 hp (-2) 2 (-3) t0
  have h78   : (HeisCayley p hp).Adj v7  v8  := by simpa [v7, v8, e, t0, t1] using adj_g2 hp (-1) 2 (-3) t1
  have h89   : (HeisCayley p hp).Adj v8  v9  := by simpa [v8, v9, e, t0, t1] using adj_g0 hp (-1) 1 (-2) t0
  have h910  : (HeisCayley p hp).Adj v9  v10 := by simpa [v9, v10, e, t0, t1] using adj_g2 hp (-1) 1 (-2) t1
  have h1011 : (HeisCayley p hp).Adj v10 v11 := by simpa [v10, v11, e, t0, t1] using adj_g1 hp (-1) 0 (-1) t0
  have h1112 : (HeisCayley p hp).Adj v11 v12 := by simpa [v11, v12, e, t0, t1] using adj_g2 hp 0 0 (-1) t1
  have h1213 : (HeisCayley p hp).Adj v12 v13 := by simpa [v12, v13, e, t0, t1] using adj_g1 hp 0 (-1) (-1) t0
  have h1314 : (HeisCayley p hp).Adj v13 v14 := by simpa [v13, v14, e, t0, t1] using adj_g0 hp 1 (-1) (-1) t1
  have h1415 : (HeisCayley p hp).Adj v14 v15 := by simpa [v14, v15, e, t0, t1] using adj_g2 hp 1 (-1) (-1) t0
  have h150  : (HeisCayley p hp).Adj v15 v0  := by simpa [v15, v0, e, t0, t1] using adj_g1 hp 1 0 0 t1
  let w : Walk (HeisCayley p hp) v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56
      (.cons h67 (.cons h78 (.cons h89 (.cons h910 (.cons h1011
        (.cons h1112 (.cons h1213 (.cons h1314 (.cons h1415 (.cons h150 .nil)))))))))))))))
  refine ⟨v0, w, ?_, rfl⟩
  refine ⟨by change 3 ≤ 16; decide, ?_⟩
  simp only [w, Walk.support, List.tail_cons, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, List.nodup_nil⟩⟩
  all_goals
    repeat (first | constructor | (apply mkElem_ne hp; decide))

#print axioms heisenberg_semidirect_has_C16

end AgentHeisenbergNonMetabelian
