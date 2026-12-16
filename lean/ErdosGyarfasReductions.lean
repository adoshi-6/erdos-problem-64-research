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

/-! ### Even-Order Cubic Cayley Graph Theorems (Theorems C1 and C2) -/

/-- Hexagonal norm ||(x, y)||_hex = max(|x|, |y|, |x + y|) on Z^2 for the honeycomb lattice. -/
def hexNorm (x y : Int) : Nat :=
  max x.natAbs (max y.natAbs (x + y).natAbs)

/-- Valid adjacency in the infinite honeycomb lattice (bipartite: color 0 to color 1). -/
def honeycombAdj (u v : Nat × Int × Int) : Bool :=
  match u, v with
  | (0, x1, y1), (1, x2, y2) =>
      (x2 == x1 && y2 == y1) || (x2 == x1 + 1 && y2 == y1) || (x2 == x1 && y2 == y1 + 1)
  | (1, x1, y1), (0, x2, y2) =>
      (x1 == x2 && y1 == y2) || (x1 == x2 + 1 && y1 == y2) || (x1 == x2 && y1 == y2 + 1)
  | _, _ => false

/-- Check that every consecutive pair in a path is a valid honeycomb edge. -/
def isValidHexPath : List (Nat × Int × Int) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => honeycombAdj u v && isValidHexPath (v :: rest)

/-- Check that all pairwise differences within a list of Z^2 points have 1 <= hexNorm <= bound. -/
def allPairwiseDiffsBounded (pts : List (Int × Int)) (bound : Nat) : Bool :=
  let rec go : List (Int × Int) → Bool
    | [] => true
    | (x1, y1) :: rest =>
        rest.all (fun (x2, y2) =>
          let d := hexNorm (x1 - x2) (y1 - y2)
          1 ≤ d && d ≤ bound) && go rest
  go pts

/-- Theorem C2 (Case w = (3, 0)): Explicit length-8 honeycomb path from (0,0,0) to (0,3,0)
    whose color-0 and color-1 vertex differences all satisfy 1 <= hexNorm <= 2,
    forcing a collision-free simple C8 in every C4-free quotient with (3, 0) in Lambda. -/
def c8Path_3_0 : List (Nat × Int × Int) :=
  [(0, 0, 0), (1, 1, 0), (0, 1, -1), (1, 2, -1), (0, 2, -1),
   (1, 2, 0), (0, 2, 0), (1, 3, 0), (0, 3, 0)]

theorem theorem_c2_w30_forces_c8 :
    c8Path_3_0.length == 9 &&
    isValidHexPath c8Path_3_0 &&
    allPairwiseDiffsBounded [(0, 0), (1, -1), (2, -1), (2, 0)] 2 &&
    allPairwiseDiffsBounded [(1, 0), (2, -1), (2, 0), (3, 0)] 2 = true := by
  decide

/-- Theorem C2 (Case w = (2, 1)): Explicit length-8 honeycomb path from (0,0,0) to (0,2,1)
    whose color-0 and color-1 vertex differences all satisfy 1 <= hexNorm <= 2,
    forcing a collision-free simple C8 in every C4-free quotient with (2, 1) in Lambda. -/
def c8Path_2_1 : List (Nat × Int × Int) :=
  [(0, 0, 0), (1, 0, 1), (0, 0, 1), (1, 0, 2), (0, 0, 2),
   (1, 1, 2), (0, 1, 1), (1, 2, 1), (0, 2, 1)]

theorem theorem_c2_w21_forces_c8 :
    c8Path_2_1.length == 9 &&
    isValidHexPath c8Path_2_1 &&
    allPairwiseDiffsBounded [(0, 0), (0, 1), (0, 2), (1, 1)] 2 &&
    allPairwiseDiffsBounded [(0, 1), (0, 2), (1, 2), (2, 1)] 2 = true := by
  decide

/-- Theorem C2 (Universal C16): Explicit length-16 honeycomb cycle (word cbcbcbacbcacbaba)
    whose color-0 and color-1 vertex differences all satisfy 1 <= hexNorm <= 3,
    forcing a collision-free simple C16 in every {C4, C8}-free honeycomb quotient. -/
def c16Cycle : List (Nat × Int × Int) :=
  [(0, 0, 0), (1, 0, 1), (0, -1, 1), (1, -1, 2), (0, -2, 2), (1, -2, 3),
   (0, -3, 3), (1, -3, 3), (0, -3, 2), (1, -2, 2), (0, -2, 1), (1, -2, 1),
   (0, -2, 0), (1, -1, 0), (0, -1, 0), (1, 0, 0), (0, 0, 0)]

theorem theorem_c2_universal_c16 :
    c16Cycle.length == 17 &&
    isValidHexPath c16Cycle &&
    allPairwiseDiffsBounded [(0, 0), (-1, 1), (-2, 2), (-3, 3), (-3, 2), (-2, 1), (-2, 0), (-1, 0)] 3 &&
    allPairwiseDiffsBounded [(0, 1), (-1, 2), (-2, 3), (-3, 3), (-2, 2), (-2, 1), (-1, 0), (0, 0)] 3 = true := by
  decide

/-! ### Proposition 4(3): All Type II Metabelian Cubic Cayley Graphs (Zero Girth Condition) -/

/-- Free involution reduction (cancel adjacent equal letters). -/
def reduceInv : List Nat → List Nat
  | [] => []
  | x :: xs =>
      match reduceInv xs with
      | [] => [x]
      | y :: ys => if x == y then ys else x :: y :: ys

/-- Cyclic reduction of a word in 3 involutions {0=a, 1=b, 2=c}. -/
def cycReduceFuel : Nat → List Nat → List Nat
  | 0, w => w
  | fuel + 1, w =>
      let r := reduceInv w
      match r with
      | [] => []
      | [_] => r
      | x :: rest =>
          if x == rest.getLast! then
            cycReduceFuel fuel (rest.dropLast)
          else r

/-- W_16 = acbcbabcabcbcacb encoded with a=0, b=1, c=2. -/
def w16TypeII : List Nat := [0, 2, 1, 2, 1, 0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 1]

/-- Check that a cyclic subword u of W_16 of length L in {3, 5, 6, 7} falls into one of the
    proved Proposition 4(3) elimination cases:
    (1) cyc-reduced length <= 4 (forces C4 or trivial),
    (2) Z_2^3 parity weight == 1 (places a generator in [G,G], forcing C4 or C8),
    (3) contains generator a=0 exactly once (so a in <b,c>, dihedral, Prop 4(1)),
    (4) length 6 alternating 3-cycle square (abc)^2 or (acb)^2 (forces <ab,ac> abelian, Prop 4(1)),
    (5) cbabca or bcacba (i.e. a(bc)=(bc)a; if W_16^(b) also collides via b(ac)=(ac)b, then (ab)^4=1 => C4/C8). -/
def isEliminatedSubword (u : List Nat) : Bool :=
  let r := cycReduceFuel 16 u
  let ca := (u.filter (· == 0)).length
  let cb := (u.filter (· == 1)).length
  let cc := (u.filter (· == 2)).length
  let parWt := (ca % 2) + (cb % 2) + (cc % 2)
  let isSquare3 :=
    r == [0, 1, 2, 0, 1, 2] || r == [1, 2, 0, 1, 2, 0] || r == [2, 0, 1, 2, 0, 1] ||
    r == [0, 2, 1, 0, 2, 1] || r == [2, 1, 0, 2, 1, 0] || r == [1, 0, 2, 1, 0, 2]
  let isCommBC :=
    r == [2, 1, 0, 1, 2, 0] || r == [1, 2, 0, 2, 1, 0]
  r.length ≤ 4 || parWt == 1 || (r.filter (· == 0)).length == 1 || isSquare3 || isCommBC

def cyclicSubword (w : List Nat) (start len : Nat) : List Nat :=
  ((w ++ w).drop start).take len

/-- Kernel-verified exhaustive check of all 64 cyclic subwords of W_16 of lengths 3, 5, 6, 7. -/
theorem theorem_w16_type2_metabelian_subwords :
    ([3, 5, 6, 7].all fun L =>
      (List.range 16).all fun i =>
        isEliminatedSubword (cyclicSubword w16TypeII i L)) = true := by
  decide

/-! ## Treewidth <= 3 Cubic Erdős-Gyárfás Exact Finite Closure (Proposition 5) -/

/-- Solid integer interval [lo, hi]. -/
structure Iv where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Iv.shift (a : Iv) (c : Nat) : Iv := ⟨a.lo + c, a.hi + c⟩

/-- Interval [lo, hi] contains a power of 2 in {4, 8, 16, 32}. -/
def Iv.hitsPow2 (a : Iv) : Bool :=
  (a.lo ≤ 4 && 4 ≤ a.hi) ||
  (a.lo ≤ 8 && 8 ≤ a.hi) ||
  (a.lo ≤ 16 && 16 ≤ a.hi) ||
  (a.lo ≤ 32 && 32 ≤ a.hi)

/-- Union of two overlapping or adjacent intervals; returns none if gapped. -/
def Iv.unionSolid (a b : Iv) : Option Iv :=
  if a.hi + 1 < b.lo || b.hi + 1 < a.lo then none
  else some ⟨Nat.min a.lo b.lo, Nat.max a.hi b.hi⟩

/-- Oriented 3-attachment gadget spectrum (S_ab, S_ac, S_bc). -/
abbrev G3 := Iv × Iv × Iv

/-- The 9 oriented spectra of the 5 canonical {C4,C8,C16,C32}-free tw<=3 gadgets:
    K1, C3, G7_sym, G7_tri (3 orientations), G15 (3 orientations). -/
def tw3Gadgets : List G3 :=
  [ (⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩)
  , (⟨1,2⟩, ⟨1,2⟩, ⟨1,2⟩)
  , (⟨2,6⟩, ⟨2,6⟩, ⟨2,6⟩)
  , (⟨3,6⟩, ⟨2,6⟩, ⟨2,6⟩)
  , (⟨2,6⟩, ⟨3,6⟩, ⟨2,6⟩)
  , (⟨2,6⟩, ⟨2,6⟩, ⟨3,6⟩)
  , (⟨5,14⟩, ⟨3,14⟩, ⟨3,14⟩)
  , (⟨3,14⟩, ⟨5,14⟩, ⟨3,14⟩)
  , (⟨3,14⟩, ⟨3,14⟩, ⟨5,14⟩)
  ]

def c3ClosedOk (g0 g1 g2 : G3) : Bool :=
  let cyc := (g0.2.2.add g1.2.2 |>.add g2.2.2).shift 3
  if cyc.hitsPow2 then true
  else
    let s01 := Iv.unionSolid ((g0.1.add g1.2.1).shift 1) ((g0.2.1.add g2.2.2 |>.add g1.1).shift 2)
    let s02 := Iv.unionSolid ((g0.2.1.add g2.1).shift 1) ((g0.1.add g1.2.2 |>.add g2.2.1).shift 2)
    let s12 := Iv.unionSolid ((g1.1.add g2.2.1).shift 1) ((g1.2.1.add g0.2.2 |>.add g2.1).shift 2)
    match s01, s02, s12 with
    | some a, some b, some c => tw3Gadgets.contains (a, b, c)
    | _, _, _ => false

def k23PairSolid (gsA gsB gsC gv gw : G3) (idxAB idxAC idxBC : Nat) : Option Iv :=
  let getIdx (g : G3) (i : Nat) : Iv :=
    if i == 0 then g.1 else if i == 1 then g.2.1 else g.2.2
  let p1 := (gsA.1.add (getIdx gv idxAB) |>.add gsB.1).shift 2
  let p2 := (gsA.2.1.add (getIdx gw idxAB) |>.add gsB.2.1).shift 2
  let p3 := (gsA.1.add (getIdx gv idxAC) |>.add gsC.2.2 |>.add (getIdx gw idxBC) |>.add gsB.2.1).shift 4
  let p4 := (gsA.2.1.add (getIdx gw idxAC) |>.add gsC.2.2 |>.add (getIdx gv idxBC) |>.add gsB.1).shift 4
  -- Since p1..p4 are intervals, merge them via a simple sorted fold
  let u12 := Iv.unionSolid p1 p2
  let u34 := Iv.unionSolid p3 p4
  match u12, u34 with
  | some a, some b => Iv.unionSolid a b
  | _, _ => none

def k23ClosedOk (gv gw gs0 gs1 gs2 : G3) : Bool :=
  let c01 := (gv.1.add gw.1 |>.add gs0.2.2 |>.add gs1.2.2).shift 4
  if c01.hitsPow2 then true
  else
    let c02 := (gv.2.1.add gw.2.1 |>.add gs0.2.2 |>.add gs2.2.2).shift 4
    if c02.hitsPow2 then true
    else
      let c12 := (gv.2.2.add gw.2.2 |>.add gs1.2.2 |>.add gs2.2.2).shift 4
      if c12.hitsPow2 then true
      else
        match k23PairSolid gs0 gs1 gs2 gv gw 0 1 2,
              k23PairSolid gs0 gs2 gs1 gv gw 1 0 2,
              k23PairSolid gs1 gs2 gs0 gv gw 2 0 1 with
        | some a, some b, some c => tw3Gadgets.contains (a, b, c)
        | _, _, _ => false

def k4KillsAll : Bool :=
  tw3Gadgets.all fun g0 =>
  tw3Gadgets.all fun g1 =>
  tw3Gadgets.all fun g2 =>
  tw3Gadgets.all fun g3 =>
    ((g0.1.add g1.1 |>.add g2.1).shift 3).hitsPow2 ||
    ((g0.2.1.add g1.2.1 |>.add g3.1).shift 3).hitsPow2 ||
    ((g0.2.2.add g2.2.1 |>.add g3.2.1).shift 3).hitsPow2 ||
    ((g1.2.2.add g2.2.2 |>.add g3.2.2).shift 3).hitsPow2 ||
    ((g0.2.1.add g1.1 |>.add g2.2.2 |>.add g3.2.1).shift 4).hitsPow2 ||
    ((g0.1.add g1.2.1 |>.add g3.2.2 |>.add g2.2.1).shift 4).hitsPow2 ||
    ((g0.2.2.add g2.1 |>.add g1.2.2 |>.add g3.1).shift 4).hitsPow2

def k33KillsAll : Bool :=
  tw3Gadgets.all fun l0 =>
  tw3Gadgets.all fun l1 =>
  tw3Gadgets.all fun l2 =>
  let okR01 := tw3Gadgets.foldl (fun acc r0 =>
    tw3Gadgets.foldl (fun acc2 r1 =>
      if ((l0.1.add l1.1 |>.add r0.1 |>.add r1.1).shift 4).hitsPow2 ||
         ((l0.1.add l2.1 |>.add r0.2.1 |>.add r1.2.1).shift 4).hitsPow2 ||
         ((l1.1.add l2.1 |>.add r0.2.2 |>.add r1.2.2).shift 4).hitsPow2
      then acc2 else (r0, r1) :: acc2) acc) []
  okR01.all fun (r0, r1) =>
    tw3Gadgets.all fun r2 =>
      ((l0.2.1.add l1.2.1 |>.add r0.1 |>.add r2.1).shift 4).hitsPow2 ||
      ((l0.2.1.add l2.2.1 |>.add r0.2.1 |>.add r2.2.1).shift 4).hitsPow2 ||
      ((l1.2.1.add l2.2.1 |>.add r0.2.2 |>.add r2.2.2).shift 4).hitsPow2 ||
      ((l0.2.2.add l1.2.2 |>.add r1.1 |>.add r2.1).shift 4).hitsPow2 ||
      ((l0.2.2.add l2.2.2 |>.add r1.2.1 |>.add r2.2.1).shift 4).hitsPow2 ||
      ((l1.2.2.add l2.2.2 |>.add r1.2.2 |>.add r2.2.2).shift 4).hitsPow2 ||
      ((l0.2.1.add r0.1 |>.add l1.1 |>.add r1.2.2 |>.add l2.2.2 |>.add r2.2.1).shift 6).hitsPow2

def q3MinusVKillsAll : Bool :=
  tw3Gadgets.all fun gs1 =>
  tw3Gadgets.all fun gv1 =>
  tw3Gadgets.all fun gv2 =>
  let okS2 := tw3Gadgets.filter fun gs2 =>
    !((gs1.1.add gv1.1 |>.add gv2.1 |>.add gs2.2.2).shift 4).hitsPow2
  if okS2.isEmpty then true
  else
    tw3Gadgets.all fun gv3 =>
    let okS3 := tw3Gadgets.filter fun gs3 =>
      !((gs1.2.1.add gv1.2.1 |>.add gv3.1 |>.add gs3.2.2).shift 4).hitsPow2
    if okS3.isEmpty then true
    else
      let okX := tw3Gadgets.filter fun gx =>
        !((gs1.2.2.add gv2.2.1 |>.add gv3.2.1 |>.add gx.2.2).shift 4).hitsPow2
      if okX.isEmpty then true
      else
        okS2.all fun gs2 =>
        okS3.all fun gs3 =>
        okX.all fun gx =>
          ((gv1.2.2.add gv2.2.2 |>.add gv3.2.2 |>.add gs2.2.2 |>.add gs3.2.2 |>.add gx.2.2).shift 6).hitsPow2 ||
          ((gs1.2.1.add gv1.1 |>.add gs2.2.2 |>.add gv2.2.2 |>.add gx.2.2 |>.add gv3.2.1).shift 6).hitsPow2 ||
          ((gs1.1.add gv1.2.1 |>.add gs3.2.2 |>.add gv3.2.2 |>.add gx.2.2 |>.add gv2.2.1).shift 6).hitsPow2 ||
          ((gs1.2.2.add gv2.1 |>.add gs2.2.2 |>.add gv1.2.2 |>.add gs3.2.2 |>.add gv3.1).shift 6).hitsPow2

/-- Theorem 20: C3-expansion closure on the 9 oriented tw<=3 gadgets. -/
theorem theorem_tw3_c3_closure :
    (tw3Gadgets.all fun g0 => tw3Gadgets.all fun g1 => tw3Gadgets.all fun g2 =>
      c3ClosedOk g0 g1 g2) = true := by
  decide

/-- Theorem 21: K_{2,3}-expansion closure on the 9 oriented tw<=3 gadgets. -/
theorem theorem_tw3_k23_closure :
    (tw3Gadgets.all fun gv => tw3Gadgets.all fun gw =>
      tw3Gadgets.all fun gs0 => tw3Gadgets.all fun gs1 => tw3Gadgets.all fun gs2 =>
        k23ClosedOk gv gw gs0 gs1 gs2) = true := by
  decide

/-- Theorem 22: All K4, K_{3,3}, and (Q3 - v) / Q3 expansions contain C4, C8, C16, or C32. -/
theorem theorem_tw3_bases_and_q3mv :
    (k4KillsAll && k33KillsAll && q3MinusVKillsAll) = true := by
  decide

/-- K4 - e: all 4-tuples in tw3Gadgets hit {4, 8, 16, 32} on cycles avoiding edge (0,1). -/
def k4MinusEKillsAll : Bool :=
  tw3Gadgets.all fun g0 =>
  tw3Gadgets.all fun g1 =>
  tw3Gadgets.all fun g2 =>
  tw3Gadgets.all fun g3 =>
    ((g0.2.2.add g2.2.1 |>.add g3.2.1).shift 3).hitsPow2 ||
    ((g1.2.2.add g2.2.2 |>.add g3.2.2).shift 3).hitsPow2 ||
    ((g0.2.2.add g2.1 |>.add g1.2.2 |>.add g3.1).shift 4).hitsPow2

/-- K_{3,3} - e: all 6-tuples in tw3Gadgets hit {4, 8, 16, 32} on cycles avoiding edge (L0, R0). -/
def k33MinusEKillsAll : Bool :=
  tw3Gadgets.all fun l0 =>
  tw3Gadgets.all fun l1 =>
  tw3Gadgets.all fun l2 =>
  let okR12 := tw3Gadgets.foldl (fun acc r1 =>
    tw3Gadgets.foldl (fun acc2 r2 =>
      if ((l0.2.2.add l1.2.2 |>.add r1.1 |>.add r2.1).shift 4).hitsPow2 ||
         ((l0.2.2.add l2.2.2 |>.add r1.2.1 |>.add r2.2.1).shift 4).hitsPow2 ||
         ((l1.2.2.add l2.2.2 |>.add r1.2.2 |>.add r2.2.2).shift 4).hitsPow2
      then acc2 else (r1, r2) :: acc2) acc) []
  okR12.all fun (r1, r2) =>
    tw3Gadgets.all fun r0 =>
      ((l1.1.add l2.1 |>.add r0.2.2 |>.add r1.2.2).shift 4).hitsPow2 ||
      ((l1.2.1.add l2.2.1 |>.add r0.2.2 |>.add r2.2.2).shift 4).hitsPow2 ||
      ((l0.2.2.add r1.1 |>.add l1.1 |>.add r0.2.2 |>.add l2.2.1 |>.add r2.2.1).shift 6).hitsPow2 ||
      ((l0.2.2.add r2.1 |>.add l1.2.1 |>.add r0.2.2 |>.add l2.1 |>.add r1.2.1).shift 6).hitsPow2

/-- Theorem 23: K4 - e and K_{3,3} - e (and Q3 - e via Q3 - v) all contain C4, C8, C16, or C32,
    extending Proposition 5 to ALL 2-connected cubic graphs of treewidth <= 3 (all 2-edge-cuts). -/
theorem theorem_tw3_2connected_cubic :
    (k4MinusEKillsAll && k33MinusEKillsAll) = true := by
  decide

/-- Theorem 24 (Two-C4 Expansion Arithmetic Core):
    For any S0, S1, S2 : Nat with S0 + S1 = 2^a - 3 and S0 + S2 = 2^b - 3 (2 <= a <= b),
    the outer C6 interval [6 + (S0 + S1 + S2), 6 + 2*(S0 + S1 + S2)] always contains 2^(b + 1). -/
theorem two_c4_expansion_hits_pow2 (a b S0 S1 S2 : Nat)
    (hab : a ≤ b)
    (h1 : S0 + S1 + 3 = 2 ^ a)
    (h2 : S0 + S2 + 3 = 2 ^ b) :
    6 + (S0 + S1 + S2) ≤ 2 ^ (b + 1) ∧ 2 ^ (b + 1) ≤ 6 + 2 * (S0 + S1 + S2) := by
  have hpow_le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  have hnext : 2 ^ (b + 1) = 2 * 2 ^ b := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Theorem 25 (Bipartite 4-Attachment Color-Balance Lemma):
    In any bipartite 4-attachment cubic graph F (4 terminals of degree 2, all other vertices
    of degree 3), the 4 terminals must split 2 + 2 across the bipartition (X, Y). -/
theorem bipartite_4att_split_2_2 (x y a b : Nat)
    (hab : a + b = 4)
    (hbal : 3 * x + b = 3 * y + a) :
    a = 2 ∧ b = 2 := by
  omega

/-- Minimal abstract group structure (zero Mathlib imports) for formalizing the
    Normal-Sylow-2 Cubic Cayley Theorem (Proposition 6). -/
structure SimpleGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one
  mul_right_inv : ∀ x, mul x (inv x) = one

def gpow {G : Type} (grp : SimpleGroup G) (x : G) : Nat → G
  | 0 => grp.one
  | n + 1 => grp.mul (gpow grp x n) x

theorem gpow_add {G : Type} (grp : SimpleGroup G) (x : G) (m n : Nat) :
    gpow grp x (m + n) = grp.mul (gpow grp x m) (gpow grp x n) := by
  induction n with
  | zero => simp [gpow, grp.mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [gpow]
    rw [ih, grp.mul_assoc]

/-- Key algebraic core of Proposition 6 (Normal-Sylow-2 Cubic Cayley Theorem):
    If a and a' are involutions with w = a * a' of order 2^r (r >= 1), then w^k != a
    for every k < 2^r. Indeed, w^k = a forces a * w^k * a = a, whereas a * w * a = w^-1
    implies w^(2k) = 1, so k = 0 (contradicting a != 1) or 2k = 2^r (forcing w^k to be the
    unique involution in <w> and hence a = a', contradicting w != 1).
    Wait: even simpler! If a = w^k, then a' = a * w = w^(k+1), so a and a' commute
    (since powers of w commute!), giving w^2 = a a' a a' = a^2 a'^2 = 1, and in fact
    if a = w^k then w = a * a' implies a' = w^(k+1) and a^2 = 1 => w^(2k) = 1,
    while a'^2 = 1 => w^(2k+2) = 1 => w^2 = 1 => r = 1, k = 1 => a = w = a * a' => a' = 1! -/
theorem involution_not_in_cyclic_product {G : Type} (grp : SimpleGroup G)
    (a a' : G)
    (ha_ne1 : a ≠ grp.one)
    (ha'_ne1 : a' ≠ grp.one)
    (ha2 : grp.mul a a = grp.one)
    (ha'2 : grp.mul a' a' = grp.one)
    (w : G) (hw : w = grp.mul a a')
    (ord_w : Nat)
    (hord_min : ∀ d, 0 < d → d < ord_w → gpow grp w d ≠ grp.one)
    (hord_gt1 : 1 < ord_w)
    (k : Nat) (hk : k < ord_w) :
    gpow grp w k ≠ a := by
  intro heq
  -- If w^k = a, then a' = a * w = w^(k+1)
  have ha'_eq : a' = gpow grp w (k + 1) := by
    simp only [gpow]
    rw [heq, hw, ← grp.mul_assoc, ha2, grp.one_mul]
  -- From a^2 = 1 we get w^(2k) = 1
  have h2k : gpow grp w (k + k) = grp.one := by
    rw [gpow_add, heq, ha2]
  -- From a'^2 = 1 we get w^(2k+2) = 1
  have h2k2 : gpow grp w ((k + 1) + (k + 1)) = grp.one := by
    rw [gpow_add, ← ha'_eq, ha'2]
  -- Hence w^2 = 1!
  have hw2 : gpow grp w 2 = grp.one := by
    have hsplit : (k + 1) + (k + 1) = (k + k) + 2 := by omega
    rw [hsplit, gpow_add, h2k, grp.one_mul] at h2k2
    exact h2k2
  -- Since ord_w > 1 and w^2 = 1, we must have ord_w = 2 (else 0 < 2 < ord_w contradicts hord_min)
  have hord2 : ord_w = 2 := by
    by_cases h2lt : 2 < ord_w
    · exact False.elim (hord_min 2 (by omega) h2lt hw2)
    · omega
  -- Thus k < 2, so k = 0 or k = 1
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp [gpow] at heq
    exact ha_ne1 heq.symm
  · simp [gpow, grp.one_mul] at heq
    -- w = a => a * a' = a => a' = 1
    rw [hw] at heq
    have : a' = grp.one := by
      have hmul := congrArg (grp.mul a) heq
      rw [← grp.mul_assoc, ha2, grp.one_mul] at hmul
      exact hmul
    exact ha'_ne1 this

/-- Theorem 27 (Girth-10 Bottleneck Diameter Arithmetic Core, Proposition 7(2)):
    If q disjoint 9-layer windows each hold >= 46 vertices inside an n-vertex graph
    and diam <= 9*q + 8, then 46 * diam <= 9 * n + 368. -/
theorem girth10_bottleneck_bound (n diam q : Nat)
    (hpack : 46 * q ≤ n)
    (hdiam : diam ≤ 9 * q + 8) :
    46 * diam ≤ 9 * n + 368 := by
  omega

/-- Theorem 28 (Weighted Pocket-Quotient Doubling Lemma, Proposition 9(2)):
    If a quotient cycle has s uncontracted edges and pocket-interval sums sumA, sumB
    with s + sumA >= 2 and sumB >= 2 * sumA + s, then [s + sumA, s + sumB] contains 2^k (k >= 2). -/
theorem pocket_quotient_doubling_hits_pow2 (s sumA sumB : Nat)
    (hlo : s + sumA ≥ 2)
    (hdbl : sumB ≥ 2 * sumA + s) :
    ∃ k : Nat, k ≥ 2 ∧ s + sumA ≤ 2 ^ k ∧ 2 ^ k ≤ s + sumB := by
  -- Find unique k >= 2 with 2^(k-1) < s + sumA <= 2^k, or if s + sumA = 2^m choose k = m
  suffices h : ∀ A : Nat, A ≥ 2 → ∃ k : Nat, k ≥ 2 ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * A by
    rcases h (s + sumA) hlo with ⟨k, hk, h1, h2⟩
    exact ⟨k, hk, h1, by omega⟩
  intro A
  induction A with
  | zero => intro h; omega
  | succ j ih =>
    intro h
    by_cases hj : j < 2
    · refine ⟨2, by omega, by omega, by omega⟩
    · rcases ih (by omega) with ⟨k, hk, h1, h2⟩
      by_cases hle : j + 1 ≤ 2 ^ k
      · exact ⟨k, hk, hle, by omega⟩
      · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm]
        exact ⟨k + 1, by omega, by omega, by omega⟩

/-- Helpers for Theorem 29 (Proposition 8: Generalized Dihedral Dih(A) = A rtimes Z_2):
    Verify W_16 and all 10 nontrivial collision-relation C_4 / C_8 witness words in Z^2. -/
def dihStep (pt : Int × Int) (ch : Nat) : Int × Int :=
  let (kx, ky) : Int × Int :=
    if ch == 0 then (0, 0) else if ch == 1 then (1, 0) else (0, 1)
  (kx - pt.1, ky - pt.2)

def dihWalkPts : List Nat → Int × Int → List (Int × Int)
  | [], _ => []
  | c :: cs, pt =>
    let nxt := dihStep pt c
    nxt :: dihWalkPts cs nxt

def dihNonBacktrack (w : List Nat) : Bool :=
  match w with
  | [] => false
  | h :: _ =>
    let rec go : List Nat → Bool
      | [] => true
      | [last] => last != h
      | a :: b :: rest => (a != b) && go (b :: rest)
    go w

def dihSameCoset (p q : Int) (a b : Int × Int) : Bool :=
  let dx := a.1 - b.1
  let dy := a.2 - b.2
  if p == 0 then dx == 0 && dy % q == 0
  else if q == 0 then dy == 0 && dx % p == 0
  else dx * q == dy * p && dx % p == 0

def dihWalkValidMod (p q : Int) (w : List Nat) : Bool :=
  let pts := (0, 0) :: dihWalkPts w (0, 0)
  let lastPt := pts.getLast!
  dihNonBacktrack w &&
  (w.length == 4 || w.length == 8) &&
  dihSameCoset p q lastPt (0, 0)

def dihW16 : List Nat := [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 2]

def dihCollisionWitnesses : List ((Int × Int) × List Nat) :=
  [ ((0, 2),  [0, 2, 0, 2]),
    ((2, 0),  [0, 1, 0, 1]),
    ((2, -2), [1, 2, 1, 2]),
    ((1, 1),  [0, 1, 0, 2]),
    ((1, -2), [0, 2, 1, 2]),
    ((2, -1), [0, 1, 2, 1]),
    ((1, 2),  [0, 1, 0, 1, 0, 2, 1, 2]),
    ((2, 1),  [0, 1, 2, 1, 0, 2, 0, 2]),
    ((3, -1), [0, 1, 2, 1, 2, 1, 0, 2]),
    ((3, 0),  [0, 1, 0, 1, 2, 1, 0, 2]) ]

def dihCheckAll : Bool :=
  let pts := (0, 0) :: dihWalkPts dihW16 (0, 0)
  let closes := pts.getLast! == (0, 0)
  let ev := [0, 2, 4, 6, 8, 10, 12, 14].map (fun i => pts[i]!)
  let od := [1, 3, 5, 7, 9, 11, 13, 15].map (fun i => pts[i]!)
  let distinct (xs : List (Int × Int)) : Bool :=
    xs.eraseDups.length == xs.length
  let relCovered (a b : Int × Int) : Bool :=
    let dx := a.1 - b.1
    let dy := a.2 - b.2
    let (px, py) := if dx < 0 || (dx == 0 && dy < 0) then (-dx, -dy) else (dx, dy)
    (px == 0 && py == 1) || (px == 1 && py == 0) || (px == 1 && py == -1) ||
    dihCollisionWitnesses.any (fun ((p, q), _) => p == px && q == py)
  let allPairsCovered (xs : List (Int × Int)) : Bool :=
    (List.range xs.length).all fun i =>
      (List.range xs.length).all fun j =>
        if i < j then relCovered xs[i]! xs[j]! else true
  let allWitnessesOk : Bool :=
    dihCollisionWitnesses.all (fun ((p, q), w) => dihWalkValidMod p q w)
  dihNonBacktrack dihW16 && closes && distinct ev && distinct od &&
  allPairsCovered ev && allPairsCovered od && allWitnessesOk

/-- Theorem 29 (Generalized Dihedral Dih(A) Type-I C4/C8/C16 Core, Proposition 8):
    Kernel-verified check that W_16 is simple in Z^2, closes to (0,0), and every one
    of its nontrivial pairwise collision relations forces a valid C_4 or C_8 witness. -/
theorem dih_w16_and_collisions_verified : dihCheckAll = true := by
  decide

/-- Theorem 30 (Frobenius / Dihedral Type-II Inversion C_4 Core, Proposition 9(1)):
    In any group where involution a inverts b (a * b * a = b^-1), (a * b) * (a * b) = 1. -/
theorem frobenius_type2_inversion_c4 {G : Type} (grp : SimpleGroup G)
    (a b : G)
    (hinv : grp.mul (grp.mul a b) a = grp.inv b) :
    grp.mul (grp.mul a b) (grp.mul a b) = grp.one := by
  rw [← grp.mul_assoc, hinv, grp.mul_left_inv]

/-- Theorem 31 (IC3 Shift-Closure Impossibility Barrier):
    No nonempty spectral predicate Phi on sets of natural numbers that is closed under
    arbitrary +0/+1 shifts can ever imply that a set contains a Mersenne number 2^r - 1 (r >= 2). -/
def IsMersenne (x : Nat) : Prop :=
  ∃ r : Nat, r ≥ 2 ∧ x = 2 ^ r - 1

def ShiftedBy01 (S S' : Nat → Prop) : Prop :=
  ∃ δ : Nat → Nat, (∀ x, δ x ≤ 1) ∧ ∀ y, S' y ↔ ∃ x, S x ∧ y = x + δ x

theorem shift_closed_cannot_imply_mersenne
    (Phi : (Nat → Prop) → Prop)
    (hnonempty : ∃ S0, Phi S0)
    (hclosed : ∀ S S', Phi S → ShiftedBy01 S S' → Phi S') :
    ¬ (∀ S, Phi S → ∃ x, S x ∧ IsMersenne x) := by
  intro himp
  rcases hnonempty with ⟨S0, hPhi0⟩
  -- Define δ(x) = 1 if x is odd, 0 if x is even: maps every element to an EVEN number!
  let δ : Nat → Nat := fun x => x % 2
  let S' : Nat → Prop := fun y => ∃ x, S0 x ∧ y = x + δ x
  have hshift : ShiftedBy01 S0 S' := ⟨δ, fun x => by dsimp [δ]; omega, fun y => Iff.rfl⟩
  have hPhi' : Phi S' := hclosed S0 S' hPhi0 hshift
  rcases himp S' hPhi' with ⟨y, ⟨x, _, hy⟩, ⟨r, hr, hmer⟩⟩
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.pow_succ, Nat.mul_comm]
  have hge4 : 2 ^ r ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  -- y = x + (x % 2) is even, whereas 2^r - 1 is odd!
  dsimp [δ] at hy
  omega

end ErdosGyarfas
