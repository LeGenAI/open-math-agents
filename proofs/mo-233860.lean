import OMAStatements.S_mo_233860
import Mathlib

namespace Sol

open OMA.S_mo_233860

noncomputable section

-- The base ring as a Mathlib commutative ring

section KRing

variable (k : OMA.S_mo_233860.CommRing)

theorem k_add_zero (a : k.carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

theorem k_mul_one (a : k.carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

theorem k_right_distrib (a b c : k.carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

theorem k_mul_zero (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h1 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
  exact h1

theorem k_zero_mul (a : k.carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, k_mul_zero]

end KRing

instance instCR (k : OMA.S_mo_233860.CommRing) : _root_.CommRing k.carrier where
  add := k.add
  zero := k.zero
  neg := k.neg
  mul := k.mul
  one := k.one
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_zero := k_add_zero k
  add_comm := k.add_comm
  neg_add_cancel := k.add_left_neg
  nsmul := fun n x => @nsmulRec k.carrier ⟨k.zero⟩ ⟨k.add⟩ n x
  zsmul := fun n x =>
    @zsmulRec k.carrier ⟨k.zero⟩ ⟨k.add⟩ ⟨k.neg⟩ (@nsmulRec k.carrier ⟨k.zero⟩ ⟨k.add⟩) n x
  mul_assoc := k.mul_assoc
  one_mul := k.one_mul
  mul_one := k_mul_one k
  zero_mul := k_zero_mul k
  mul_zero := k_mul_zero k
  left_distrib := k.left_distrib
  right_distrib := k_right_distrib k
  mul_comm := k.mul_comm
  natCast := OMA.S_mo_233860.natCast k
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := OMA.S_mo_233860.intCast k
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl

theorem kadd (k : OMA.S_mo_233860.CommRing) (a b : k.carrier) : k.add a b = a + b := rfl
theorem kmul (k : OMA.S_mo_233860.CommRing) (a b : k.carrier) : k.mul a b = a * b := rfl
theorem kneg (k : OMA.S_mo_233860.CommRing) (a : k.carrier) : k.neg a = -a := rfl
theorem kzero (k : OMA.S_mo_233860.CommRing) : k.zero = (0 : k.carrier) := rfl
theorem kone (k : OMA.S_mo_233860.CommRing) : k.one = (1 : k.carrier) := rfl
theorem kint (k : OMA.S_mo_233860.CommRing) (n : ℤ) :
    OMA.S_mo_233860.intCast k n = (n : k.carrier) := rfl

-- Lie algebras: additive group, linear forms, cocycles

section LieSec

variable {k : OMA.S_mo_233860.CommRing}

theorem g_add_zero (g : LieAlg k) (a : g.carrier) : g.add a g.zero = a := by
  rw [g.add_comm, g.zero_add]

instance instLG (g : LieAlg k) : AddCommGroup g.carrier where
  add := g.add
  zero := g.zero
  neg := g.neg
  add_assoc := g.add_assoc
  zero_add := g.zero_add
  add_zero := g_add_zero g
  add_comm := g.add_comm
  neg_add_cancel := g.add_left_neg
  nsmul := fun n x => @nsmulRec g.carrier ⟨g.zero⟩ ⟨g.add⟩ n x
  zsmul := fun n x =>
    @zsmulRec g.carrier ⟨g.zero⟩ ⟨g.add⟩ ⟨g.neg⟩ (@nsmulRec g.carrier ⟨g.zero⟩ ⟨g.add⟩) n x

theorem gadd (g : LieAlg k) (a b : g.carrier) : g.add a b = a + b := rfl
theorem gneg (g : LieAlg k) (a : g.carrier) : g.neg a = -a := rfl
theorem gzero (g : LieAlg k) : g.zero = (0 : g.carrier) := rfl

theorem br_skew (g : LieAlg k) (a b : g.carrier) : g.bracket a b = -g.bracket b a := by
  have h := g.bracket_self (g.add a b)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right, g.bracket_self a,
    g.bracket_self b] at h
  simp only [gadd, gzero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

def lamHom {g : LieAlg k} (lam : LieLinearForm g) : g.carrier →+ k.carrier :=
  AddMonoidHom.mk' lam.toFun lam.map_add

theorem lam_neg {g : LieAlg k} (lam : LieLinearForm g) (x : g.carrier) :
    lam.toFun (g.neg x) = k.neg (lam.toFun x) :=
  map_neg (lamHom lam) x

theorem lam_neg' {g : LieAlg k} (lam : LieLinearForm g) (x : g.carrier) :
    lam.toFun (-x) = k.neg (lam.toFun x) :=
  map_neg (lamHom lam) x

theorem lam_zero {g : LieAlg k} (lam : LieLinearForm g) : lam.toFun g.zero = k.zero :=
  map_zero (lamHom lam)

def cobCocycle (g : LieAlg k) (lam : LieLinearForm g) : CE2Cocycle g where
  toFun := fun x y => lam.toFun (g.bracket x y)
  map_add_left := fun x y z => by
    show lam.toFun (g.bracket (g.add x y) z) =
      k.add (lam.toFun (g.bracket x z)) (lam.toFun (g.bracket y z))
    rw [g.bracket_add_left, lam.map_add]
  map_add_right := fun x y z => by
    show lam.toFun (g.bracket x (g.add y z)) =
      k.add (lam.toFun (g.bracket x y)) (lam.toFun (g.bracket x z))
    rw [g.bracket_add_right, lam.map_add]
  map_smul_left := fun r x y => by
    show lam.toFun (g.bracket (g.smul r x) y) = k.mul r (lam.toFun (g.bracket x y))
    rw [g.bracket_smul_left, lam.map_smul]
  map_smul_right := fun r x y => by
    show lam.toFun (g.bracket x (g.smul r y)) = k.mul r (lam.toFun (g.bracket x y))
    rw [g.bracket_smul_right, lam.map_smul]
  alt := fun x => by
    show lam.toFun (g.bracket x x) = k.zero
    rw [g.bracket_self, lam_zero]
  cocycle := fun x y z => by
    show k.add (k.add (lam.toFun (g.bracket (g.bracket x y) z))
        (lam.toFun (g.bracket (g.bracket y z) x))) (lam.toFun (g.bracket (g.bracket z x) y)) =
      k.zero
    have hj := congrArg lam.toFun (g.jacobi x y z)
    rw [lam.map_add, lam.map_add, lam_zero] at hj
    rw [br_skew g (g.bracket x y) z, br_skew g (g.bracket y z) x, br_skew g (g.bracket z x) y,
      lam_neg', lam_neg', lam_neg']
    simp only [kadd, kzero] at hj
    simp only [kadd, kneg, kzero]
    linear_combination -hj

theorem om_skew {g : LieAlg k} (ω : CE2Cocycle g) (u v : g.carrier) :
    ω.toFun u v = -ω.toFun v u := by
  have h := ω.alt (g.add u v)
  rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt u, ω.alt v] at h
  simp only [kadd, kzero] at h
  linear_combination h

theorem ext_jacobi {g : LieAlg k} (ω : CE2Cocycle g) (x y z : g.carrier) :
    k.add (k.add (ω.toFun x (g.bracket y z)) (ω.toFun y (g.bracket z x)))
      (ω.toFun z (g.bracket x y)) = k.zero := by
  have hc := ω.cocycle x y z
  simp only [kadd, kzero] at hc
  simp only [kadd, kzero]
  rw [om_skew ω x (g.bracket y z), om_skew ω y (g.bracket z x), om_skew ω z (g.bracket x y)]
  linear_combination -hc

def centralExt (g : LieAlg k) (ω : CE2Cocycle g) : LieAlg k where
  carrier := g.carrier × k.carrier
  zero := (g.zero, k.zero)
  add := fun p q => (g.add p.1 q.1, k.add p.2 q.2)
  neg := fun p => (g.neg p.1, k.neg p.2)
  smul := fun r p => (g.smul r p.1, k.mul r p.2)
  bracket := fun p q => (g.bracket p.1 q.1, ω.toFun p.1 q.1)
  add_assoc := fun a b c => Prod.ext (g.add_assoc a.1 b.1 c.1) (k.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (g.zero_add a.1) (k.zero_add a.2)
  add_comm := fun a b => Prod.ext (g.add_comm a.1 b.1) (k.add_comm a.2 b.2)
  add_left_neg := fun a => Prod.ext (g.add_left_neg a.1) (k.add_left_neg a.2)
  one_smul := fun a => Prod.ext (g.one_smul a.1) (k.one_mul a.2)
  mul_smul := fun r s a => Prod.ext (g.mul_smul r s a.1) (k.mul_assoc r s a.2)
  smul_add := fun r a b => Prod.ext (g.smul_add r a.1 b.1) (k.left_distrib r a.2 b.2)
  add_smul := fun r s a => Prod.ext (g.add_smul r s a.1) (k_right_distrib k r s a.2)
  bracket_add_left := fun a b c =>
    Prod.ext (g.bracket_add_left a.1 b.1 c.1) (ω.map_add_left a.1 b.1 c.1)
  bracket_add_right := fun a b c =>
    Prod.ext (g.bracket_add_right a.1 b.1 c.1) (ω.map_add_right a.1 b.1 c.1)
  bracket_smul_left := fun r a b =>
    Prod.ext (g.bracket_smul_left r a.1 b.1) (ω.map_smul_left r a.1 b.1)
  bracket_smul_right := fun r a b =>
    Prod.ext (g.bracket_smul_right r a.1 b.1) (ω.map_smul_right r a.1 b.1)
  bracket_self := fun a => Prod.ext (g.bracket_self a.1) (ω.alt a.1)
  jacobi := fun a b c => Prod.ext (g.jacobi a.1 b.1 c.1) (ext_jacobi ω a.1 b.1 c.1)

theorem part1a (A : AssocAlg k) (φ : LieLinearForm (commutatorLie A)) :
    IsCE1Cocycle (commutatorLie A) φ ↔
      ∀ a b : A.carrier, φ.toFun (A.mul a b) = φ.toFun (A.mul b a) := by
  have key : ∀ a b : A.carrier, φ.toFun ((commutatorLie A).bracket a b) =
      φ.toFun (A.mul a b) - φ.toFun (A.mul b a) := by
    intro a b
    have e : φ.toFun ((commutatorLie A).bracket a b) =
        k.add (φ.toFun (A.mul a b)) (k.neg (φ.toFun (A.mul b a))) :=
      (φ.map_add (A.mul a b) ((commutatorLie A).neg (A.mul b a))).trans
        (congrArg (k.add (φ.toFun (A.mul a b))) (lam_neg φ (A.mul b a)))
    rw [e, kadd, kneg, sub_eq_add_neg]
  constructor
  · intro h a b
    have h1 := h a b
    rw [key, kzero] at h1
    exact sub_eq_zero.mp h1
  · intro h a b
    exact (key a b).trans
      ((congrArg (fun z => z - φ.toFun (A.mul b a)) (h a b)).trans (sub_self _))

end LieSec

-- Associative algebras and the Weyl relation

section AlgSec

variable {k : OMA.S_mo_233860.CommRing}

theorem a_add_zero (A : AssocAlg k) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem a_mul_zero (A : AssocAlg k) (a : A.carrier) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul a A.zero)) z) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

theorem a_zero_mul (A : AssocAlg k) (a : A.carrier) : A.mul A.zero a = A.zero := by
  have h : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul A.zero a)) z) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

instance instAR (A : AssocAlg k) : _root_.Ring A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  mul := A.mul
  one := A.one
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := a_add_zero A
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := fun n x => @nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩ n x
  zsmul := fun n x =>
    @zsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩) n x
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one
  zero_mul := a_zero_mul A
  mul_zero := a_mul_zero A
  left_distrib := A.left_distrib
  right_distrib := A.right_distrib
  npow := fun n a => algPow A a n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

theorem a_smul_zero (A : AssocAlg k) (a : A.carrier) : A.smul k.zero a = 0 := by
  have h := A.add_smul k.zero k.zero a
  rw [k.zero_add] at h
  have h' : A.smul k.zero a = A.smul k.zero a + A.smul k.zero a := h
  calc A.smul k.zero a = (A.smul k.zero a + A.smul k.zero a) - A.smul k.zero a := by abel
    _ = A.smul k.zero a - A.smul k.zero a := by rw [← h']
    _ = 0 := sub_self _

theorem a_smul_nat (A : AssocAlg k) (n : ℕ) (a : A.carrier) :
    A.smul (OMA.S_mo_233860.natCast k n) a = n • a := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact a_smul_zero A a
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    show A.smul (k.add (OMA.S_mo_233860.natCast k n) k.one) a =
      A.add (A.smul (OMA.S_mo_233860.natCast k n) a) a
    rw [A.add_smul, A.one_smul]

theorem weyl_comm (A : AssocAlg k) (x d : A.carrier) (h : d * x - x * d = 1) (m : ℕ) :
    d * x ^ (m + 1) - x ^ (m + 1) * d = (m + 1) • x ^ m := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_nsmul]
    exact h
  | succ m ih =>
    have key : d * x ^ (m + 1 + 1) - x ^ (m + 1 + 1) * d =
        (d * x ^ (m + 1) - x ^ (m + 1) * d) * x + x ^ (m + 1) * (d * x - x * d) := by
      rw [pow_succ x (m + 1)]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    rw [key, ih, h, mul_one, smul_mul_assoc, ← pow_succ, succ_nsmul (x ^ (m + 1)) (m + 1)]

theorem part2a (A : AssocAlg k) (x d : A.carrier)
    (h : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) (m n : ℕ) :
    A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
        (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
      A.smul (OMA.S_mo_233860.natCast k (m + 1)) (A.mul (algPow A x m) (algPow A d n)) := by
  have h' : d * x - x * d = 1 := h
  have hc := weyl_comm A x d h' m
  rw [a_smul_nat]
  show d * (x ^ (m + 1) * d ^ n) - x ^ (m + 1) * d ^ n * d = (m + 1) • (x ^ m * d ^ n)
  have hdn : d ^ n * d = d * d ^ n := (pow_succ d n).symm.trans (pow_succ' d n)
  rw [mul_assoc (x ^ (m + 1)) (d ^ n) d, hdn, ← mul_assoc, ← mul_assoc, ← sub_mul, hc,
    smul_mul_assoc]

end AlgSec

theorem part2b (k : CharZeroBase) (A : AssocAlg k.toCommRing) (x d : A.carrier)
    (h : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one)
    (φ : LieLinearForm (commutatorLie A)) (hφ : IsCE1Cocycle (commutatorLie A) φ)
    (a : A.carrier) (ha : WeylSubalg A x d a) : φ.toFun a = k.zero := by
  induction ha with
  | mono m n =>
    have h1 := hφ d (A.mul (algPow A x (m + 1)) (algPow A d n))
    have h2 : (commutatorLie A).bracket d (A.mul (algPow A x (m + 1)) (algPow A d n)) =
        (commutatorLie A).smul (OMA.S_mo_233860.natCast k.toCommRing (m + 1))
          (A.mul (algPow A x m) (algPow A d n)) :=
      part2a A x d h m n
    have h3 : φ.toFun ((commutatorLie A).smul (OMA.S_mo_233860.natCast k.toCommRing (m + 1))
        (A.mul (algPow A x m) (algPow A d n))) =
        k.mul (OMA.S_mo_233860.natCast k.toCommRing (m + 1))
          (φ.toFun (A.mul (algPow A x m) (algPow A d n))) :=
      φ.map_smul _ _
    rw [h2, h3] at h1
    obtain ⟨u, hu⟩ := k.invNat (m + 1) (by omega)
    simp only [kmul, kzero] at h1
    simp only [kmul, kone] at hu
    rw [kzero]
    linear_combination u * h1 - φ.toFun (A.mul (algPow A x m) (algPow A d n)) * hu
  | @add a b _ _ iha ihb =>
    have e : φ.toFun (A.add a b) = k.add (φ.toFun a) (φ.toFun b) := φ.map_add a b
    rw [e, iha, ihb, k.zero_add]
  | @smul r a _ ih =>
    have e : φ.toFun (A.smul r a) = k.mul r (φ.toFun a) := φ.map_smul r a
    rw [e, ih, k_mul_zero]

-- Finite matrices: the truncated cocycle is a coboundary

section Fin

variable {ι K : Type} [Fintype ι] [_root_.CommRing K]

def Lf (p : ι → Prop) [DecidablePred p] (P : Matrix ι ι K) : K :=
  ∑ i, if p i then P i i else 0

def Phi (p : ι → Prop) [DecidablePred p] (P Q : Matrix ι ι K) : K :=
  ∑ i, ∑ j, if p i ∧ ¬ p j then P i j * Q j i - Q i j * P j i else 0

theorem Lf_add (p : ι → Prop) [DecidablePred p] (P Q : Matrix ι ι K) :
    Lf p (P + Q) = Lf p P + Lf p Q := by
  unfold Lf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : p i
  · rw [if_pos hi, if_pos hi, if_pos hi, Matrix.add_apply]
  · rw [if_neg hi, if_neg hi, if_neg hi, add_zero]

theorem Lf_zero (p : ι → Prop) [DecidablePred p] : Lf p (0 : Matrix ι ι K) = 0 := by
  unfold Lf
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hi : p i
  · rw [if_pos hi, Matrix.zero_apply]
  · rw [if_neg hi]

theorem Phi_eq (p : ι → Prop) [DecidablePred p] (P Q : Matrix ι ι K) :
    Phi p P Q = Lf p (P * Q - Q * P) := by
  have hsym : (∑ i, ∑ j, if p i ∧ p j then Q i j * P j i else 0) =
      ∑ i, ∑ j, if p i ∧ p j then P i j * Q j i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hi : p i
    · by_cases hj : p j
      · rw [if_pos (And.intro hj hi), if_pos (And.intro hi hj), mul_comm]
      · rw [if_neg (fun h : p j ∧ p i => hj h.1), if_neg (fun h : p i ∧ p j => hj h.2)]
    · rw [if_neg (fun h : p j ∧ p i => hi h.2), if_neg (fun h : p i ∧ p j => hi h.1)]
  have hz : (∑ i, ∑ j, if p i ∧ p j then P i j * Q j i - Q i j * P j i else 0) = 0 := by
    have e : ∀ i j, (if p i ∧ p j then P i j * Q j i - Q i j * P j i else (0 : K)) =
        (if p i ∧ p j then P i j * Q j i else 0) - (if p i ∧ p j then Q i j * P j i else 0) := by
      intro i j
      by_cases h : p i ∧ p j
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h, sub_zero]
    simp only [e, Finset.sum_sub_distrib, hsym, sub_self]
  unfold Phi Lf
  have e2 : ∀ i, (if p i then (P * Q - Q * P) i i else 0) =
      (∑ j, if p i ∧ ¬ p j then P i j * Q j i - Q i j * P j i else 0) +
      ∑ j, if p i ∧ p j then P i j * Q j i - Q i j * P j i else 0 := by
    intro i
    rw [← Finset.sum_add_distrib]
    by_cases hi : p i
    · rw [if_pos hi, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : p j
      · rw [if_neg (fun h : p i ∧ ¬ p j => h.2 hj), if_pos (And.intro hi hj), zero_add]
      · rw [if_pos (And.intro hi hj), if_neg (fun h : p i ∧ p j => hj h.2), add_zero]
    · rw [if_neg hi]
      symm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg (fun h : p i ∧ ¬ p j => hi h.1), if_neg (fun h : p i ∧ p j => hi h.1),
        add_zero]
  simp only [e2, Finset.sum_add_distrib, hz, add_zero]

set_option maxHeartbeats 800000 in
theorem Phi_cocycle [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (P Q R : Matrix ι ι K) :
    Phi p (P * Q - Q * P) R + Phi p (Q * R - R * Q) P + Phi p (R * P - P * R) Q = 0 := by
  rw [Phi_eq, Phi_eq, Phi_eq, ← Lf_add, ← Lf_add]
  have h0 : (P * Q - Q * P) * R - R * (P * Q - Q * P) +
      ((Q * R - R * Q) * P - P * (Q * R - R * Q)) +
      ((R * P - P * R) * Q - Q * (R * P - P * R)) = 0 := by
    noncomm_ring
  rw [h0, Lf_zero]

theorem Phi_self (p : ι → Prop) [DecidablePred p] (P : Matrix ι ι K) : Phi p P P = 0 := by
  unfold Phi
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  rw [sub_self, ite_self]

theorem Phi_skew (p : ι → Prop) [DecidablePred p] (P Q : Matrix ι ι K) :
    Phi p P Q = -Phi p Q P := by
  unfold Phi
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : p i ∧ ¬ p j
  · rw [if_pos h, if_pos h, neg_sub]
  · rw [if_neg h, if_neg h, neg_zero]

end Fin

-- Band operators

section Band

variable {k : OMA.S_mo_233860.CommRing}

theorem intSum_eq (lo : ℤ) (n : ℕ) (f : ℤ → k.carrier) :
    intSum k lo n f = ∑ j ∈ Finset.Ico lo (lo + n), f j := by
  induction n with
  | zero =>
    show intSum k lo 0 f = ∑ j ∈ Finset.Ico lo (lo + ((0 : ℕ) : ℤ)), f j
    rw [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty]
    rfl
  | succ n ih =>
    show intSum k lo (n + 1) f = ∑ j ∈ Finset.Ico lo (lo + ((n + 1 : ℕ) : ℤ)), f j
    have hs : Finset.Ico lo (lo + ((n + 1 : ℕ) : ℤ)) =
        insert (lo + (n : ℤ)) (Finset.Ico lo (lo + (n : ℤ))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hn : lo + (n : ℤ) ∉ Finset.Ico lo (lo + (n : ℤ)) := by
      simp only [Finset.mem_Ico]
      omega
    calc intSum k lo (n + 1) f = intSum k lo n f + f (lo + (n : ℤ)) := rfl
      _ = (∑ j ∈ Finset.Ico lo (lo + (n : ℤ)), f j) + f (lo + (n : ℤ)) := by rw [ih]
      _ = ∑ j ∈ Finset.Ico lo (lo + ((n + 1 : ℕ) : ℤ)), f j := by
        rw [hs, Finset.sum_insert hn, add_comm (∑ j ∈ Finset.Ico lo (lo + (n : ℤ)), f j)]

def Bx (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) M

abbrev posP (M : ℕ) (i : Bx M) : Prop := (0 : ℤ) ≤ (i : ℤ)

def toM (M : ℕ) (X : BandOp k) : Matrix (Bx M) (Bx M) k.carrier :=
  Matrix.of fun (i j : Bx M) => X.val (i : ℤ) (j : ℤ)

def Gf (X Y : BandOp k) (r s : ℤ) : k.carrier :=
  if 0 ≤ r ∧ ¬ 0 ≤ s then X.val r s * Y.val s r - Y.val r s * X.val s r else 0

theorem kp_window (X Y : BandOp k) :
    kacPetersonCocycle X Y = ∑ r ∈ Finset.Ico (0 : ℤ) ((X.width + Y.width : ℕ) : ℤ),
      ∑ s ∈ Finset.Ico (-((X.width + Y.width : ℕ) : ℤ)) 0, Gf X Y r s := by
  simp only [kacPetersonCocycle, intSum_eq, zero_add, neg_add_cancel]
  refine Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun s hs => ?_))
  rw [Finset.mem_Ico] at hr hs
  have hc : 0 ≤ r ∧ ¬ 0 ≤ s := ⟨hr.1, by omega⟩
  simp only [Gf, if_pos hc, kadd, kmul, kneg, sub_eq_add_neg]

theorem window_box (X Y : BandOp k) (W M : ℕ) (hW : X.width ≤ W) (hM : W ≤ M) :
    ∑ r ∈ Finset.Ico (0 : ℤ) (W : ℤ), ∑ s ∈ Finset.Ico (-(W : ℤ)) 0, Gf X Y r s =
      ∑ r ∈ Bx M, ∑ s ∈ Bx M, Gf X Y r s := by
  have hG : ∀ r s : ℤ, ¬ (0 ≤ r ∧ r < (W : ℤ) ∧ -(W : ℤ) ≤ s ∧ s < 0) → Gf X Y r s = 0 := by
    intro r s hrs
    unfold Gf
    by_cases h : 0 ≤ r ∧ ¬ 0 ≤ s
    · rw [if_pos h]
      have e1 : X.val r s = 0 := X.vanish r s (Or.inl (by omega))
      have e2 : X.val s r = 0 := X.vanish s r (Or.inr (by omega))
      rw [e1, e2, zero_mul, mul_zero, sub_zero]
    · rw [if_neg h]
  have hsub1 : Finset.Ico (0 : ℤ) (W : ℤ) ⊆ Bx M := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Bx, Finset.mem_Icc]
    omega
  have hsub2 : Finset.Ico (-(W : ℤ)) 0 ⊆ Bx M := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Bx, Finset.mem_Icc]
    omega
  calc ∑ r ∈ Finset.Ico (0 : ℤ) (W : ℤ), ∑ s ∈ Finset.Ico (-(W : ℤ)) 0, Gf X Y r s
      = ∑ r ∈ Finset.Ico (0 : ℤ) (W : ℤ), ∑ s ∈ Bx M, Gf X Y r s := by
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_subset hsub2 (fun s _ hs => hG r s ?_))
        rw [Finset.mem_Ico] at hs
        omega
    _ = ∑ r ∈ Bx M, ∑ s ∈ Bx M, Gf X Y r s := by
        refine Finset.sum_subset hsub1 (fun r _ hr => Finset.sum_eq_zero (fun s _ => hG r s ?_))
        rw [Finset.mem_Ico] at hr
        omega

theorem box_Phi (X Y : BandOp k) (M : ℕ) :
    ∑ r ∈ Bx M, ∑ s ∈ Bx M, Gf X Y r s = Phi (posP M) (toM M X) (toM M Y) := by
  unfold Phi
  refine (Finset.sum_coe_sort (Bx M) (fun r => ∑ s ∈ Bx M, Gf X Y r s)).symm.trans ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (Finset.sum_coe_sort (Bx M) (fun s => Gf X Y (i : ℤ) s)).symm

theorem kp_eq_box (X Y : BandOp k) (M : ℕ) (hM : X.width + Y.width ≤ M) :
    kacPetersonCocycle X Y = Phi (posP M) (toM M X) (toM M Y) := by
  rw [kp_window, window_box X Y (X.width + Y.width) M (by omega) hM, box_Phi]

theorem bandMul_box (X Y : BandOp k) (M : ℕ) (i j : ℤ)
    (h1 : -(M : ℤ) ≤ j - Y.width) (h2 : j + Y.width ≤ M) :
    (bandMul X Y).val i j = ∑ t ∈ Bx M, X.val i t * Y.val t j := by
  show intSum k (j - (Y.width : ℤ)) (2 * Y.width + 1) (fun s => X.val i s * Y.val s j) = _
  rw [intSum_eq]
  apply Finset.sum_subset
  · intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Bx, Finset.mem_Icc]
    omega
  · intro t _ ht
    rw [Finset.mem_Ico] at ht
    have hv : Y.val t j = 0 := Y.vanish t j (by omega)
    rw [hv, mul_zero]

theorem bracket_val (A B : BandOp k) (r c : ℤ) :
    (bandBracket A B).val r c = (bandMul A B).val r c - (bandMul B A).val r c := by
  show k.add ((bandMul A B).val r c) (k.neg ((bandMul B A).val r c)) = _
  rw [kadd, kneg, sub_eq_add_neg]

theorem bracket_box (A B : BandOp k) (M : ℕ) (i j : ℤ)
    (h1 : -(M : ℤ) ≤ j - A.width - B.width) (h2 : j + A.width + B.width ≤ M) :
    (bandBracket A B).val i j =
      ∑ t ∈ Bx M, A.val i t * B.val t j - ∑ t ∈ Bx M, B.val i t * A.val t j := by
  rw [bracket_val, bandMul_box A B M i j (by omega) (by omega),
    bandMul_box B A M i j (by omega) (by omega)]

theorem toM_bracket (A B : BandOp k) (M : ℕ) (i j : Bx M)
    (h1 : -(M : ℤ) ≤ (j : ℤ) - A.width - B.width) (h2 : (j : ℤ) + A.width + B.width ≤ M) :
    toM M (bandBracket A B) i j = (toM M A * toM M B - toM M B * toM M A) i j := by
  have e1 : ∑ t ∈ Bx M, A.val i t * B.val t j = ∑ t : Bx M, toM M A i t * toM M B t j :=
    (Finset.sum_coe_sort (Bx M) (fun t => A.val i t * B.val t j)).symm
  have e2 : ∑ t ∈ Bx M, B.val i t * A.val t j = ∑ t : Bx M, toM M B i t * toM M A t j :=
    (Finset.sum_coe_sort (Bx M) (fun t => B.val i t * A.val t j)).symm
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← e1, ← e2]
  exact bracket_box A B M i j h1 h2

theorem Phi_local (C : BandOp k) (M : ℕ) (P P' : Matrix (Bx M) (Bx M) k.carrier)
    (h : ∀ i j : Bx M, -(C.width : ℤ) ≤ (i : ℤ) → (i : ℤ) ≤ C.width →
      -(C.width : ℤ) ≤ (j : ℤ) → (j : ℤ) ≤ C.width → P i j = P' i j) :
    Phi (posP M) P (toM M C) = Phi (posP M) P' (toM M C) := by
  unfold Phi
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : posP M i ∧ ¬ posP M j
  · rw [if_pos hij, if_pos hij]
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := hij.1
    have hj0 : ¬ (0 : ℤ) ≤ (j : ℤ) := hij.2
    by_cases hc : (i : ℤ) - (j : ℤ) ≤ C.width
    · rw [h i j (by omega) (by omega) (by omega) (by omega),
        h j i (by omega) (by omega) (by omega) (by omega)]
    · have e1 : toM M C j i = 0 := C.vanish (j : ℤ) (i : ℤ) (Or.inr (by omega))
      have e2 : toM M C i j = 0 := C.vanish (i : ℤ) (j : ℤ) (Or.inl (by omega))
      simp only [e1, e2, mul_zero, zero_mul]
  · rw [if_neg hij, if_neg hij]

theorem kp_bracket (A B C : BandOp k) (M : ℕ) (hM : 2 * (A.width + B.width) + C.width ≤ M) :
    kacPetersonCocycle (bandBracket A B) C =
      Phi (posP M) (toM M A * toM M B - toM M B * toM M A) (toM M C) := by
  have hw : (bandBracket A B).width = (A.width + B.width) + (B.width + A.width) := rfl
  rw [kp_eq_box (bandBracket A B) C M (by rw [hw]; omega)]
  apply Phi_local C M
  intro i j _ _ hj1 hj2
  exact toM_bracket A B M i j (by omega) (by omega)

theorem kp_cocycle (A B C : BandOp k) :
    k.add (k.add (kacPetersonCocycle (bandBracket A B) C)
      (kacPetersonCocycle (bandBracket B C) A)) (kacPetersonCocycle (bandBracket C A) B) =
      k.zero := by
  rw [kp_bracket A B C (2 * (A.width + B.width + C.width)) (by omega),
    kp_bracket B C A (2 * (A.width + B.width + C.width)) (by omega),
    kp_bracket C A B (2 * (A.width + B.width + C.width)) (by omega), kadd, kadd, kzero]
  exact Phi_cocycle _ _ _ _

theorem kp_self (A : BandOp k) : kacPetersonCocycle A A = k.zero := by
  rw [kp_eq_box A A (A.width + A.width) le_rfl, Phi_self, kzero]

theorem kp_skew (A B : BandOp k) :
    kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A) := by
  rw [kp_eq_box A B (A.width + B.width) le_rfl, kp_eq_box B A (A.width + B.width) (by omega),
    Phi_skew, kneg]

theorem mul_shift_right (X : BandOp k) (m r c : ℤ) :
    (bandMul X (shiftOp k m)).val r c = X.val r (c + m) := by
  show intSum k (c - (m.natAbs : ℤ)) (2 * m.natAbs + 1)
    (fun s => k.mul (X.val r s) (if s = c + m then k.one else k.zero)) = _
  rw [intSum_eq, Finset.sum_eq_single_of_mem (c + m)]
  · rw [if_pos (Eq.refl (c + m)), kmul, kone, mul_one]
  · rw [Finset.mem_Ico]
    omega
  · intro b _ hb
    rw [if_neg hb, kmul, kzero, mul_zero]

theorem mul_shift_left (Y : BandOp k) (m r c : ℤ) :
    (bandMul (shiftOp k m) Y).val r c = Y.val (r - m) c := by
  show intSum k (c - (Y.width : ℤ)) (2 * Y.width + 1)
    (fun s => k.mul (if r = s + m then k.one else k.zero) (Y.val s c)) = _
  rw [intSum_eq, Finset.sum_eq_single (r - m)]
  · rw [if_pos (show r = r - m + m by omega), kmul, kone, one_mul]
  · intro b _ hb
    rw [if_neg (show ¬ (r = b + m) by omega), kmul, kzero, zero_mul]
  · intro hn
    rw [Finset.mem_Ico] at hn
    rw [if_pos (show r = r - m + m by omega), kmul, kone, one_mul]
    exact Y.vanish (r - m) c (by omega)

end Band

-- Explicit operators

theorem part3a (k : OMA.S_mo_233860.CommRing) :
    BandOpEq (bandMul (shiftOp k 1) (shiftOp k (-1))) (shiftOp k 0) := by
  intro r c
  rw [mul_shift_right]
  show (if r = c + -1 + 1 then k.one else k.zero) = (if r = c + 0 then k.one else k.zero)
  by_cases h : r = c
  · rw [if_pos (show r = c + -1 + 1 by omega), if_pos (show r = c + 0 by omega)]
  · rw [if_neg (show ¬ (r = c + -1 + 1) by omega), if_neg (show ¬ (r = c + 0) by omega)]

theorem part3b (k : OMA.S_mo_233860.CommRing) :
    BandOpEq (bandMul (shiftOp k (-1)) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  rw [mul_shift_right]
  show (if r = c + 1 + -1 then k.one else k.zero) = (if r = c + 0 then k.one else k.zero)
  by_cases h : r = c
  · rw [if_pos (show r = c + 1 + -1 by omega), if_pos (show r = c + 0 by omega)]
  · rw [if_neg (show ¬ (r = c + 1 + -1) by omega), if_neg (show ¬ (r = c + 0) by omega)]

theorem part3c (k : OMA.S_mo_233860.CommRing) :
    BandOpEq (bandBracket (derivOp k) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  rw [bracket_val, mul_shift_right, mul_shift_left]
  show (if r = c + 1 - 1 then OMA.S_mo_233860.intCast k (c + 1) else k.zero) -
      (if r - 1 = c - 1 then OMA.S_mo_233860.intCast k c else k.zero) =
      (if r = c + 0 then k.one else k.zero)
  by_cases h : r = c
  · rw [if_pos (show r = c + 1 - 1 by omega), if_pos (show r - 1 = c - 1 by omega),
      if_pos (show r = c + 0 by omega), kint, kint, kone]
    push_cast
    ring
  · rw [if_neg (show ¬ (r = c + 1 - 1) by omega), if_neg (show ¬ (r - 1 = c - 1) by omega),
      if_neg (show ¬ (r = c + 0) by omega), kzero, sub_zero]

theorem part3d (k : OMA.S_mo_233860.CommRing) :
    BandOpEq (bandBracket (eulerOp k) (shiftOp k 1)) (shiftOp k 1) := by
  intro r c
  rw [bracket_val, mul_shift_right, mul_shift_left]
  show (if r = c + 1 then OMA.S_mo_233860.intCast k (c + 1) else k.zero) -
      (if r - 1 = c then OMA.S_mo_233860.intCast k c else k.zero) =
      (if r = c + 1 then k.one else k.zero)
  by_cases h : r = c + 1
  · rw [if_pos h, if_pos (show r - 1 = c by omega), if_pos h, kint, kint, kone]
    push_cast
    ring
  · rw [if_neg h, if_neg (show ¬ (r - 1 = c) by omega), if_neg h, kzero, sub_zero]

theorem part3e (k : OMA.S_mo_233860.CommRing) :
    BandOpEq (bandBracket (eulerOp k) (shiftOp k (-1))) (bandNeg (shiftOp k (-1))) := by
  intro r c
  rw [bracket_val, mul_shift_right, mul_shift_left]
  show (if r = c + -1 then OMA.S_mo_233860.intCast k (c + -1) else k.zero) -
      (if r - -1 = c then OMA.S_mo_233860.intCast k c else k.zero) =
      k.neg (if r = c + -1 then k.one else k.zero)
  by_cases h : r = c + -1
  · rw [if_pos h, if_pos (show r - -1 = c by omega), if_pos h, kint, kint, kneg, kone]
    push_cast
    ring
  · rw [if_neg h, if_neg (show ¬ (r - -1 = c) by omega), if_neg h, kneg, kzero, sub_zero,
      neg_zero]

theorem bracket_shift_zero (k : OMA.S_mo_233860.CommRing) :
    BandOpEq (bandBracket (shiftOp k 1) (shiftOp k (-1))) (bandSmul k.zero (shiftOp k 0)) := by
  intro r c
  rw [bracket_val, mul_shift_right, mul_shift_right]
  show (if r = c + -1 + 1 then k.one else k.zero) - (if r = c + 1 + -1 then k.one else k.zero) =
    k.mul k.zero (if r = c + 0 then k.one else k.zero)
  rw [kmul, kzero, zero_mul]
  by_cases h : r = c
  · rw [if_pos (show r = c + -1 + 1 by omega), if_pos (show r = c + 1 + -1 by omega), sub_self]
  · rw [if_neg (show ¬ (r = c + -1 + 1) by omega), if_neg (show ¬ (r = c + 1 + -1) by omega),
      sub_self]

set_option maxHeartbeats 800000 in
theorem Gf_shift (k : OMA.S_mo_233860.CommRing) (r s : ℤ) :
    Gf (shiftOp k 1) (shiftOp k (-1)) r s = if r = 0 ∧ s = -1 then (1 : k.carrier) else 0 := by
  show (if 0 ≤ r ∧ ¬ 0 ≤ s then
      (if r = s + 1 then k.one else k.zero) * (if s = r + -1 then k.one else k.zero) -
      (if r = s + -1 then k.one else k.zero) * (if s = r + 1 then k.one else k.zero) else 0) = _
  rw [kone, kzero]
  split_ifs <;> first | (exfalso; omega) | simp

theorem kp_shift (k : OMA.S_mo_233860.CommRing) :
    kacPetersonCocycle (shiftOp k 1) (shiftOp k (-1)) = k.one := by
  have hw : (shiftOp k 1).width + (shiftOp k (-1)).width = 2 := rfl
  rw [kp_window, Finset.sum_eq_single_of_mem (0 : ℤ)]
  · rw [Finset.sum_eq_single_of_mem (-1 : ℤ)]
    · rw [Gf_shift, if_pos (show (0 : ℤ) = 0 ∧ (-1 : ℤ) = -1 from ⟨rfl, rfl⟩), kone]
    · rw [Finset.mem_Ico]
      omega
    · intro b _ hb
      rw [Gf_shift, if_neg (show ¬ ((0 : ℤ) = 0 ∧ b = -1) from fun h => hb h.2)]
  · rw [Finset.mem_Ico]
    omega
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro s _
    rw [Gf_shift, if_neg (show ¬ (b = 0 ∧ s = -1) from fun h => hb h.1)]

theorem not_cob (k : CharZeroBase) (lam : BandOp k.toCommRing → k.carrier)
    (hlam : ∀ X Y, BandOpEq X Y → lam X = lam Y)
    (hadd : ∀ X Y, lam (bandAdd X Y) = k.add (lam X) (lam Y)) :
    ¬ (∀ X Y, kacPetersonCocycle X Y = lam (bandBracket X Y)) := by
  intro h
  have h1 := h (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1))
  rw [kp_shift] at h1
  have hZ : lam (bandBracket (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1))) =
      lam (bandSmul k.zero (shiftOp k.toCommRing 0)) :=
    hlam _ _ (bracket_shift_zero k.toCommRing)
  have hZZ : lam (bandSmul k.zero (shiftOp k.toCommRing 0)) =
      lam (bandAdd (bandSmul k.zero (shiftOp k.toCommRing 0))
        (bandSmul k.zero (shiftOp k.toCommRing 0))) := by
    apply hlam
    intro r c
    show k.mul k.zero ((shiftOp k.toCommRing 0).val r c) =
      k.add (k.mul k.zero ((shiftOp k.toCommRing 0).val r c))
        (k.mul k.zero ((shiftOp k.toCommRing 0).val r c))
    rw [k_zero_mul, k.zero_add]
  rw [hadd] at hZZ
  have hz : lam (bandSmul k.zero (shiftOp k.toCommRing 0)) = k.zero := by
    rw [kadd] at hZZ
    rw [kzero]
    linear_combination -hZZ
  exact k.one_ne_zero (h1.trans (hZ.trans hz))

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_233860.main := by
  refine ⟨fun k A φ => Sol.part1a A φ,
    fun k g lam => ⟨Sol.cobCocycle g lam, fun _ _ => rfl, lam, fun _ _ => rfl⟩,
    fun k g ω => ⟨Sol.centralExt g ω, rfl, fun _ _ _ _ => rfl⟩,
    fun k A x d h => ⟨fun m n => Sol.part2a A x d h m n,
      fun φ hφ a ha => Sol.part2b k A x d h φ hφ a ha⟩,
    fun k => ⟨Sol.part3a k.toCommRing, Sol.part3b k.toCommRing, Sol.part3c k.toCommRing,
      Sol.part3d k.toCommRing, Sol.part3e k.toCommRing,
      fun A B => ⟨Sol.kp_self A, Sol.kp_skew A B⟩, fun A B C => Sol.kp_cocycle A B C,
      ⟨Sol.bracket_shift_zero k.toCommRing, Sol.kp_shift k.toCommRing, Sol.not_cob k⟩⟩⟩
