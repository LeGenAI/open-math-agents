import OMAStatements.S_mo_236276
import Mathlib

namespace Sol

open OMA.S_mo_236276
open PowerSeries

/-! The ring structure of a `CommRingS` -/

theorem crs_eq_zero (R : CommRingS) (x : R.E) (h : x = R.add x x) : x = R.zero := by
  calc x = R.add x R.zero := (R.add_zero x).symm
    _ = R.add x (R.add x (R.neg x)) := by rw [R.add_neg]
    _ = R.add (R.add x x) (R.neg x) := (R.add_assoc _ _ _).symm
    _ = R.add x (R.neg x) := by rw [← h]
    _ = R.zero := R.add_neg x

theorem crs_zero_mul (R : CommRingS) (a : R.E) : R.mul R.zero a = R.zero := by
  apply crs_eq_zero
  calc R.mul R.zero a = R.mul (R.add R.zero R.zero) a := by rw [R.zero_add]
    _ = R.add (R.mul R.zero a) (R.mul R.zero a) := R.right_distrib _ _ _

theorem crs_mul_zero (R : CommRingS) (a : R.E) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm]; exact crs_zero_mul R a

instance instCR (R : CommRingS) : CommRing R.E where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := fun a => by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := crs_zero_mul R
  mul_zero := crs_mul_zero R
  natCast := natCastR R
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  npow := fun n x => powR R x n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  nsmul := @nsmulRec R.E ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec R.E ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec R.E ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem add_def (R : CommRingS) (a b : R.E) : R.add a b = a + b := rfl
theorem mul_def (R : CommRingS) (a b : R.E) : R.mul a b = a * b := rfl
theorem zero_def (R : CommRingS) : R.zero = (0 : R.E) := rfl
theorem one_def (R : CommRingS) : R.one = (1 : R.E) := rfl
theorem natCast_def (R : CommRingS) (n : ℕ) : natCastR R n = (n : R.E) := rfl
theorem pow_def (R : CommRingS) (x : R.E) (n : ℕ) : powR R x n = x ^ n := rfl

theorem sumNat_eq (R : CommRingS) (n : ℕ) (f : ℕ → R.E) :
    sumNat R n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-! Finite sums -/

theorem sum3_rev {M : Type*} [AddCommMonoid M] (s t u : Finset ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k = ∑ k ∈ u, ∑ j ∈ t, ∑ i ∈ s, f i j k := by
  calc ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k = ∑ i ∈ s, ∑ k ∈ u, ∑ j ∈ t, f i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ u, ∑ i ∈ s, ∑ j ∈ t, f i j k := Finset.sum_comm
    _ = ∑ k ∈ u, ∑ j ∈ t, ∑ i ∈ s, f i j k :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm

theorem sum3_rot {M : Type*} [AddCommMonoid M] (s t u : Finset ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k = ∑ j ∈ t, ∑ k ∈ u, ∑ i ∈ s, f i j k := by
  calc ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k = ∑ j ∈ t, ∑ i ∈ s, ∑ k ∈ u, f i j k :=
        Finset.sum_comm
    _ = ∑ j ∈ t, ∑ k ∈ u, ∑ i ∈ s, f i j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem sum_tri_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - j), f i j := by
  apply Finset.sum_comm'
  intro x y
  simp only [Finset.mem_range]
  omega

theorem sum_tri_single {M : Type*} [AddCommMonoid M] (N a b : ℕ) (w : ℕ → ℕ → M)
    (h : ∀ i j, (i ≠ a ∨ j ≠ b) → w i j = 0) :
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), w i j =
      if a + b ≤ N then w a b else 0 := by
  split_ifs with hab
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · intro j _ hj
        exact h a j (Or.inr hj)
      · intro hb
        exfalso
        simp only [Finset.mem_range] at hb
        omega
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      exact h i j (Or.inl hi)
    · intro ha
      exfalso
      simp only [Finset.mem_range] at ha
      omega
  · apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    apply h
    by_contra hc
    push_neg at hc
    simp only [Finset.mem_range] at hi hj
    omega

/-! Truncated substitution: generic estimates -/

section Gen
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

theorem aeval_mem_of_low (I : Ideal B) (t : B) (N : ℕ) (ht : t ^ N ∈ I) (Q : Polynomial R)
    (hQ : ∀ d < N, Q.coeff d = 0) : Polynomial.aeval t Q ∈ I := by
  obtain ⟨Q', rfl⟩ := Polynomial.X_pow_dvd_iff.mpr hQ
  rw [map_mul, map_pow, Polynomial.aeval_X]
  exact I.mul_mem_right _ ht

theorem aeval_trunc_sub_mem (I : Ideal B) (t : B) (N M : ℕ) (hNM : N ≤ M) (ht : t ^ N ∈ I)
    (f : PowerSeries R) :
    Polynomial.aeval t (trunc M f) - Polynomial.aeval t (trunc N f) ∈ I := by
  rw [← map_sub]
  apply aeval_mem_of_low I t N ht
  intro d hd
  rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc, if_pos (lt_of_lt_of_le hd hNM), if_pos hd,
    sub_self]

theorem aeval_trunc_mul_mem (I : Ideal B) (t : B) (N : ℕ) (ht : t ^ N ∈ I)
    (f g : PowerSeries R) :
    Polynomial.aeval t (trunc N (f * g)) -
      Polynomial.aeval t (trunc N f) * Polynomial.aeval t (trunc N g) ∈ I := by
  rw [← map_mul, ← map_sub, ← trunc_trunc_mul_trunc]
  apply aeval_mem_of_low I t N ht
  intro d hd
  rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe,
    sub_self]

end Gen

/-! Substitution into one-variable series -/

section S1
variable {A : Type*} [CommRing A]

noncomputable def I1 (A : Type*) [CommRing A] (N : ℕ) : Ideal (PowerSeries A) :=
  Ideal.span {(X : PowerSeries A) ^ N}

theorem mem_I1 {x : PowerSeries A} {N : ℕ} : x ∈ I1 A N ↔ ∀ m < N, coeff m x = 0 := by
  rw [I1, Ideal.mem_span_singleton, X_pow_dvd_iff]

theorem pow_mem_I1 {t : PowerSeries A} (ht : constantCoeff t = 0) (N : ℕ) : t ^ N ∈ I1 A N := by
  rw [I1, Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr ht) N

theorem coeff_eq_of_sub_mem_I1 {x y : PowerSeries A} {N m : ℕ} (h : x - y ∈ I1 A N)
    (hm : m < N) : coeff m x = coeff m y := by
  have := mem_I1.mp h m hm
  rw [map_sub, sub_eq_zero] at this
  exact this

variable {R : Type*} [CommRing R] [Algebra R (PowerSeries A)]

noncomputable def subst1 (t : PowerSeries A) (f : PowerSeries R) : PowerSeries A :=
  mk fun m => coeff m (Polynomial.aeval t (trunc (m + 1) f))

theorem coeff_subst1_of_le (t : PowerSeries A) (ht : constantCoeff t = 0) (f : PowerSeries R)
    (m M : ℕ) (hM : m + 1 ≤ M) :
    coeff m (subst1 t f) = coeff m (Polynomial.aeval t (trunc M f)) := by
  rw [subst1, coeff_mk]
  symm
  exact coeff_eq_of_sub_mem_I1 (aeval_trunc_sub_mem _ t (m + 1) M hM (pow_mem_I1 ht _) f)
    (Nat.lt_succ_self m)

theorem subst1_mul (t : PowerSeries A) (ht : constantCoeff t = 0) (f g : PowerSeries R) :
    subst1 t (f * g) = subst1 t f * subst1 t g := by
  ext m
  rw [coeff_subst1_of_le t ht (f * g) m (m + 1) le_rfl,
    coeff_eq_of_sub_mem_I1 (aeval_trunc_mul_mem _ t (m + 1) (pow_mem_I1 ht _) f g)
      (Nat.lt_succ_self m), coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_subst1_of_le t ht f x.1 (m + 1) (by omega),
    coeff_subst1_of_le t ht g x.2 (m + 1) (by omega)]

theorem subst1_add (t : PowerSeries A) (f g : PowerSeries R) :
    subst1 t (f + g) = subst1 t f + subst1 t g := by
  ext m
  simp only [subst1, coeff_mk, map_add]

theorem subst1_C (t : PowerSeries A) (a : R) :
    subst1 t (C a) = algebraMap R (PowerSeries A) a := by
  ext m
  rw [subst1, coeff_mk, trunc_C, Polynomial.aeval_C]

theorem subst1_one (t : PowerSeries A) : subst1 (R := R) t 1 = 1 := by
  rw [← map_one (C (R := R)), subst1_C, map_one]

theorem subst1_zero (t : PowerSeries A) : subst1 (R := R) t 0 = 0 := by
  ext m
  simp only [subst1, coeff_mk, map_zero]

theorem subst1_X (t : PowerSeries A) (ht : constantCoeff t = 0) : subst1 (R := R) t X = t := by
  ext m
  rw [subst1, coeff_mk]
  cases m with
  | zero =>
    rw [zero_add, trunc_one_X, map_zero, map_zero, coeff_zero_eq_constantCoeff_apply, ht]
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, trunc_X, Polynomial.aeval_X]

noncomputable def subst1Hom (t : PowerSeries A) (ht : constantCoeff t = 0) : PowerSeries R →+* PowerSeries A where
  toFun := subst1 t
  map_one' := subst1_one t
  map_mul' := subst1_mul t ht
  map_zero' := subst1_zero t
  map_add' := subst1_add t

theorem subst1Hom_apply (t : PowerSeries A) (ht : constantCoeff t = 0) (f : PowerSeries R) :
    subst1Hom t ht f = subst1 t f := rfl

end S1

section S1A
variable {A : Type*} [CommRing A]

theorem coeff_subst1_sum (t : PowerSeries A) (ht : constantCoeff t = 0) (f : PowerSeries A)
    (m M : ℕ) (hM : m + 1 ≤ M) :
    coeff m (subst1 t f) = ∑ r ∈ Finset.range M, coeff r f * coeff m (t ^ r) := by
  rw [coeff_subst1_of_le t ht f m M hM, Polynomial.aeval_def, eval₂_trunc_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← C_eq_algebraMap, coeff_C_mul]

theorem coeff_evX (H : PowerSeries (PowerSeries A)) (a : ℕ) :
    coeff a (subst1 (X : PowerSeries A) H) =
      ∑ k ∈ Finset.range (a + 1), coeff (a - k) (coeff k H) := by
  rw [coeff_subst1_of_le X constantCoeff_X H a (a + 1) le_rfl, Polynomial.aeval_def,
    eval₂_trunc_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Algebra.algebraMap_self, RingHom.id_apply, coeff_mul_X_pow', if_pos (by omega)]

/-- uniqueness of continuous substitution homomorphisms -/
theorem ringHom_eq (φ ψ : PowerSeries A →+* PowerSeries A)
    (hC : ∀ a, φ (C a) = ψ (C a)) (hX : φ X = ψ X) (h0 : constantCoeff (φ X) = 0) : φ = ψ := by
  have hpoly : ∀ P : Polynomial A, φ (P : PowerSeries A) = ψ (P : PowerSeries A) := by
    intro P
    have := Polynomial.ringHom_ext (f := φ.comp Polynomial.coeToPowerSeries.ringHom)
      (g := ψ.comp Polynomial.coeToPowerSeries.ringHom)
      (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_C, hC])
      (by
        simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_X, hX])
    exact RingHom.congr_fun this P
  have h0' : constantCoeff (ψ X) = 0 := by rw [← hX]; exact h0
  refine RingHom.ext fun f => PowerSeries.ext fun m => ?_
  have hdiv : (X : PowerSeries A) ^ (m + 1) ∣ f - (trunc (m + 1) f : PowerSeries A) := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hk, sub_self]
  obtain ⟨q, hq⟩ := hdiv
  have hf : f = (trunc (m + 1) f : PowerSeries A) + X ^ (m + 1) * q := by
    rw [← hq]; ring
  have key : ∀ χ : PowerSeries A →+* PowerSeries A, constantCoeff (χ X) = 0 →
      coeff m (χ (X ^ (m + 1) * q)) = 0 := by
    intro χ hχ
    rw [map_mul, map_pow]
    apply X_pow_dvd_iff.mp _ m (Nat.lt_succ_self m)
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hχ) _) _
  rw [hf, map_add, map_add, map_add, map_add, key φ h0, key ψ h0', hpoly]

end S1A

/-! Substitution into two-variable series -/

section S2
variable {A : Type*} [CommRing A]

noncomputable def Low2 (x : PowerSeries (PowerSeries A)) (N : ℕ) : Prop :=
  ∀ j i, i + j < N → coeff i (coeff j x) = 0

theorem low2_mul {x y : PowerSeries (PowerSeries A)} {M N : ℕ} (hx : Low2 x M) (hy : Low2 y N) :
    Low2 (x * y) (M + N) := by
  intro j i hij
  rw [coeff_mul, map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  by_cases h : q.1 + p.1 < M
  · rw [hx p.1 q.1 h, zero_mul]
  · rw [hy p.2 q.2 (by omega), mul_zero]

theorem low2_pow {t : PowerSeries (PowerSeries A)} (ht : Low2 t 1) (N : ℕ) : Low2 (t ^ N) N := by
  induction N with
  | zero => intro j i h; omega
  | succ N ih =>
    rw [pow_succ]
    exact low2_mul ih ht

noncomputable def I2 (A : Type*) [CommRing A] (N : ℕ) : Ideal (PowerSeries (PowerSeries A)) where
  carrier := {x | Low2 x N}
  add_mem' := by
    intro x y hx hy j i hij
    rw [map_add, map_add, hx j i hij, hy j i hij, add_zero]
  zero_mem' := by
    intro j i _
    rw [map_zero, map_zero]
  smul_mem' := by
    intro c x hx
    have := low2_mul (M := 0) (x := c) (fun j i h => absurd h (Nat.not_lt_zero _)) hx
    rw [zero_add] at this
    exact this

theorem mem_I2 {x : PowerSeries (PowerSeries A)} {N : ℕ} : x ∈ I2 A N ↔ Low2 x N := Iff.rfl

theorem alg2 (a : A) : algebraMap A (PowerSeries (PowerSeries A)) a = C (C a) := by
  rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

noncomputable def subst2 (t : PowerSeries (PowerSeries A)) (f : PowerSeries A) : PowerSeries (PowerSeries A) :=
  mk fun j => mk fun i => coeff i (coeff j (Polynomial.aeval t (trunc (i + j + 1) f)))

theorem coeff_subst2_of_le (t : PowerSeries (PowerSeries A)) (ht : Low2 t 1) (f : PowerSeries A)
    (j i M : ℕ) (hM : i + j + 1 ≤ M) :
    coeff i (coeff j (subst2 t f)) = coeff i (coeff j (Polynomial.aeval t (trunc M f))) := by
  rw [subst2, coeff_mk, coeff_mk]
  have h := mem_I2.mp (aeval_trunc_sub_mem (I2 A (i + j + 1)) t (i + j + 1) M hM
    (mem_I2.mpr (low2_pow ht _)) f) j i (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

theorem subst2_mul (t : PowerSeries (PowerSeries A)) (ht : Low2 t 1) (f g : PowerSeries A) :
    subst2 t (f * g) = subst2 t f * subst2 t g := by
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => ?_
  have h := mem_I2.mp (aeval_trunc_mul_mem (I2 A (i + j + 1)) t (i + j + 1)
    (mem_I2.mpr (low2_pow ht _)) f g) j i (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [coeff_subst2_of_le t ht (f * g) j i (i + j + 1) le_rfl, h, coeff_mul, coeff_mul, map_sum,
    map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [coeff_subst2_of_le t ht f p.1 q.1 (i + j + 1) (by omega),
    coeff_subst2_of_le t ht g p.2 q.2 (i + j + 1) (by omega)]

theorem subst2_add (t : PowerSeries (PowerSeries A)) (f g : PowerSeries A) :
    subst2 t (f + g) = subst2 t f + subst2 t g := by
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => ?_
  simp only [subst2, coeff_mk, map_add]

theorem subst2_C (t : PowerSeries (PowerSeries A)) (a : A) : subst2 t (C a) = C (C a) := by
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => ?_
  rw [subst2, coeff_mk, coeff_mk, trunc_C, Polynomial.aeval_C, alg2]

theorem subst2_one (t : PowerSeries (PowerSeries A)) : subst2 t 1 = 1 := by
  rw [← map_one (C (R := A)), subst2_C, map_one, map_one]

theorem subst2_zero (t : PowerSeries (PowerSeries A)) : subst2 t 0 = 0 := by
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => ?_
  simp only [subst2, coeff_mk, map_zero]

theorem subst2_X (t : PowerSeries (PowerSeries A)) (ht : Low2 t 1) : subst2 t X = t := by
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => ?_
  rw [subst2, coeff_mk, coeff_mk]
  rcases Nat.eq_zero_or_pos (i + j) with h | h
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    rw [trunc_one_X, map_zero, map_zero, map_zero, ht 0 0 (by omega)]
  · rw [show i + j + 1 = (i + j - 1) + 2 by omega, trunc_X, Polynomial.aeval_X]

noncomputable def subst2Hom (t : PowerSeries (PowerSeries A)) (ht : Low2 t 1) :
    PowerSeries A →+* PowerSeries (PowerSeries A) where
  toFun := subst2 t
  map_one' := subst2_one t
  map_mul' := subst2_mul t ht
  map_zero' := subst2_zero t
  map_add' := subst2_add t

theorem subst2Hom_apply (t : PowerSeries (PowerSeries A)) (ht : Low2 t 1) (f : PowerSeries A) :
    subst2Hom t ht f = subst2 t f := rfl

theorem coeff_subst2_sum (t : PowerSeries (PowerSeries A)) (ht : Low2 t 1) (f : PowerSeries A)
    (j i M : ℕ) (hM : i + j + 1 ≤ M) :
    coeff i (coeff j (subst2 t f)) =
      ∑ n ∈ Finset.range M, coeff n f * coeff i (coeff j (t ^ n)) := by
  rw [coeff_subst2_of_le t ht f j i M hM, Polynomial.aeval_def, eval₂_trunc_eq_sum_range, map_sum,
    map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [alg2, coeff_C_mul, coeff_C_mul]

end S2

/-! Three-variable series -/

section T3
variable {R : CommRingS}

abbrev B3 (R : CommRingS) : Type := PowerSeries (PowerSeries (PowerSeries R.E))

noncomputable def T3 (f : FPS3 R) : B3 R := mk fun c => mk fun b => mk fun a => f a b c

noncomputable def c3 (a b c : ℕ) (x : B3 R) : R.E := coeff a (coeff b (coeff c x))

theorem c3_T3 (f : FPS3 R) (a b c : ℕ) : c3 a b c (T3 f) = f a b c := by
  simp only [c3, T3, coeff_mk]

theorem ext3 {x y : B3 R} (h : ∀ a b c, c3 a b c x = c3 a b c y) : x = y :=
  PowerSeries.ext fun c => PowerSeries.ext fun b => PowerSeries.ext fun a => h a b c

theorem T3_inj {f g : FPS3 R} (h : T3 f = T3 g) : f = g := by
  funext a b c
  rw [← c3_T3 f, ← c3_T3 g, h]

theorem c3_add (x y : B3 R) (a b c : ℕ) : c3 a b c (x + y) = c3 a b c x + c3 a b c y := by
  simp only [c3, map_add]

theorem c3_C3_mul (r : R.E) (x : B3 R) (a b c : ℕ) :
    c3 a b c (C (C (C r)) * x) = r * c3 a b c x := by
  simp only [c3, coeff_C_mul]

theorem c3_mul (x y : B3 R) (a b c : ℕ) :
    c3 a b c (x * y) = ∑ k ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (b + 1),
      ∑ i ∈ Finset.range (a + 1), c3 i j k x * c3 (a - i) (b - j) (c - k) y := by
  simp only [c3, coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]

theorem T3_mul (f g : FPS3 R) : T3 (mulFPS3 R f g) = T3 f * T3 g := by
  apply ext3
  intro a b c
  rw [c3_mul, c3_T3]
  simp only [c3_T3, mulFPS3, sumNat_eq, mul_def]
  exact sum3_rev _ _ _ (fun i j k => f i j k * g (a - i) (b - j) (c - k))

theorem T3_one : T3 (oneFPS3 R) = 1 := by
  apply ext3
  intro a b c
  rw [c3_T3]
  simp only [c3, oneFPS3, coeff_one]
  by_cases hc : c = 0 <;> by_cases hb : b = 0 <;> by_cases ha : a = 0 <;>
    simp [ha, hb, hc, one_def, zero_def]

theorem T3_pow (f : FPS3 R) (n : ℕ) : T3 (powFPS3 R f n) = T3 f ^ n := by
  induction n with
  | zero => exact T3_one
  | succ n ih =>
    show T3 (mulFPS3 R (powFPS3 R f n) f) = _
    rw [T3_mul, ih, pow_succ]

theorem T3_varX : T3 (varX3 R) = C (C X) := by
  apply ext3
  intro a b c
  rw [c3_T3]
  simp only [c3, varX3, coeff_C, coeff_X]
  by_cases hc : c = 0 <;> by_cases hb : b = 0 <;> by_cases ha : a = 1 <;>
    simp [ha, hb, hc, one_def, zero_def, coeff_C, coeff_X]

theorem T3_varY : T3 (varY3 R) = C X := by
  apply ext3
  intro a b c
  rw [c3_T3]
  simp only [c3, varY3, coeff_C, coeff_X]
  by_cases hc : c = 0 <;> by_cases hb : b = 1 <;> by_cases ha : a = 0 <;>
    simp [ha, hb, hc, one_def, zero_def, coeff_one, coeff_C, coeff_X]

theorem T3_varZ : T3 (varZ3 R) = X := by
  apply ext3
  intro a b c
  rw [c3_T3]
  simp only [c3, varZ3, coeff_X]
  by_cases hc : c = 1 <;> by_cases hb : b = 0 <;> by_cases ha : a = 0 <;>
    simp [ha, hb, hc, one_def, zero_def, coeff_one]

noncomputable def rot (f : FPS3 R) : FPS3 R := fun a b c => f c a b

theorem rot_mul (f g : FPS3 R) : rot (mulFPS3 R f g) = mulFPS3 R (rot f) (rot g) := by
  funext a b c
  simp only [rot, mulFPS3, sumNat_eq, mul_def]
  exact sum3_rot _ _ _ (fun i j k => f i j k * g (c - i) (a - j) (b - k))

theorem ite_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x y : α) :
    (if P then x else y) = (if Q then x else y) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem rot_one : rot (oneFPS3 R) = oneFPS3 R := by
  funext a b c
  simp only [rot, oneFPS3]
  exact ite_iff (by constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩) _ _

theorem rot_pow (f : FPS3 R) (n : ℕ) : rot (powFPS3 R f n) = powFPS3 R (rot f) n := by
  induction n with
  | zero => exact rot_one
  | succ n ih =>
    show rot (mulFPS3 R (powFPS3 R f n) f) = mulFPS3 R (powFPS3 R (rot f) n) (rot f)
    rw [rot_mul, ih]

theorem rot_varX : rot (varX3 R) = varZ3 R := by
  funext a b c
  simp only [rot, varX3, varZ3]
  exact ite_iff (by constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩) _ _

theorem rot_varY : rot (varY3 R) = varX3 R := by
  funext a b c
  simp only [rot, varY3, varX3]
  exact ite_iff (by constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩) _ _

theorem rot_varZ : rot (varZ3 R) = varY3 R := by
  funext a b c
  simp only [rot, varZ3, varY3]
  exact ite_iff (by constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩) _ _

theorem rot_eval (F : FPS2 R) (g h : FPS3 R) :
    rot (eval2In3 R F g h) = eval2In3 R F (rot g) (rot h) := by
  funext a b c
  show eval2In3 R F g h c a b = eval2In3 R F (rot g) (rot h) a b c
  simp only [eval2In3, ← rot_pow, ← rot_mul]
  simp only [rot]
  rw [show c + a + b = a + b + c by omega]

theorem eval_c3 (F : FPS2 R) (g h : FPS3 R) (a b c : ℕ) :
    eval2In3 R F g h a b c = ∑ i ∈ Finset.range (a + b + c + 1),
      ∑ j ∈ Finset.range (a + b + c + 1 - i), F i j * c3 a b c (T3 g ^ i * T3 h ^ j) := by
  simp only [eval2In3, sumNat_eq, mul_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← T3_pow, ← T3_pow, ← T3_mul, c3_T3]

theorem eval_comm (F : FPS2 R) (hF : ∀ i j, F i j = F j i) (g h : FPS3 R) :
    eval2In3 R F g h = eval2In3 R F h g := by
  funext a b c
  rw [eval_c3, eval_c3]
  refine (sum_tri_swap _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hF i j, mul_comm (T3 g ^ i)]

theorem c3_XY (i j a b c : ℕ) :
    c3 a b c ((C (C X) : B3 R) ^ i * (C X) ^ j) = if i = a ∧ j = b ∧ c = 0 then 1 else 0 := by
  rw [← map_pow, ← map_pow, ← map_pow, ← map_mul]
  simp only [c3, coeff_C]
  by_cases hc : c = 0
  · rw [if_pos hc, coeff_mul_X_pow']
    by_cases hj : j ≤ b
    · rw [if_pos hj, coeff_C]
      by_cases hb : b - j = 0
      · rw [if_pos hb, coeff_X_pow]
        by_cases ha : a = i
        · rw [if_pos ha, if_pos ⟨ha.symm, by omega, hc⟩]
        · rw [if_neg ha, if_neg (fun h => ha h.1.symm)]
      · rw [if_neg hb, map_zero, if_neg (fun h => hb (by omega))]
    · rw [if_neg hj, map_zero, if_neg (fun h => hj (by omega))]
  · rw [if_neg hc, map_zero, map_zero, if_neg (fun h => hc h.2.2)]

theorem c3_CX (Y : PowerSeries (PowerSeries R.E)) (i j a b c : ℕ) :
    c3 a b c ((C Y : B3 R) ^ i * X ^ j) = if j = c then coeff a (coeff b (Y ^ i)) else 0 := by
  rw [← map_pow]
  simp only [c3, coeff_mul_X_pow', coeff_C]
  by_cases hj : j ≤ c
  · rw [if_pos hj]
    by_cases hc : c - j = 0
    · rw [if_pos hc, if_pos (by omega)]
    · rw [if_neg hc, if_neg (by omega), map_zero, map_zero]
  · rw [if_neg hj, if_neg (by omega), map_zero, map_zero]

end T3

/-! One-variable bridge -/

section Bridge1
variable {R : CommRingS}

theorem coeff_mulFPS (f g : FPS R) (n : ℕ) : mulFPS R f g n = coeff n (mk f * mk g) := by
  simp only [mulFPS, sumNat_eq, mul_def, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, Nat.succ_eq_add_one]

theorem mk_mulFPS (f g : FPS R) : mk (mulFPS R f g) = mk f * mk g := by
  ext n
  rw [coeff_mk, coeff_mulFPS]

theorem mk_oneFPS : mk (oneFPS R) = 1 := by
  ext n
  rw [coeff_mk, coeff_one]
  rfl

theorem mk_powFPS (f : FPS R) (k : ℕ) : mk (powFPS R f k) = mk f ^ k := by
  induction k with
  | zero => exact mk_oneFPS
  | succ k ih =>
    show mk (mulFPS R (powFPS R f k) f) = _
    rw [mk_mulFPS, ih, pow_succ]

theorem mk_varT : mk (varT R) = X := by
  ext n
  rw [coeff_mk, coeff_X]
  rfl

theorem mk_zeroFPS : mk (zeroFPS R) = 0 := by
  ext n
  rw [coeff_mk, map_zero]
  rfl

theorem mk_smulFPS (c : R.E) (f : FPS R) : mk (smulFPS R c f) = C c * mk f := by
  ext n
  rw [coeff_mk, coeff_C_mul, coeff_mk]
  rfl

theorem mk_derivFPS (f : FPS R) : mk (derivFPS R f) = derivative R.E (mk f) := by
  ext n
  rw [coeff_mk, coeff_derivative, coeff_mk]
  show ((n + 1 : ℕ) : R.E) * f (n + 1) = _
  push_cast
  ring

end Bridge1

/-! The formal group law as a two-variable series -/

section FGL
variable {R : CommRingS} (G : FormalGroupLaw R)

noncomputable def Fh : PowerSeries (PowerSeries R.E) := mk fun j => mk fun i => G.F i j

theorem coeff_Fh (i j : ℕ) : coeff i (coeff j (Fh G)) = G.F i j := by
  simp only [Fh, coeff_mk]

theorem Fh_zero : coeff 0 (Fh G) = X := by
  ext i
  rw [coeff_Fh, G.unit_right, coeff_X]
  rfl

theorem low2_Fh : Low2 (Fh G) 1 := by
  intro j i h
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst hi hj
  rw [coeff_Fh, G.unit_right]
  rfl

theorem mapc_Fh : map constantCoeff (Fh G) = X := by
  ext j
  rw [coeff_map, ← coeff_zero_eq_constantCoeff_apply, coeff_Fh, G.unit_left, coeff_X]
  rfl

def Sym2 (x : PowerSeries (PowerSeries R.E)) : Prop :=
  ∀ i j, coeff i (coeff j x) = coeff j (coeff i x)

theorem sym2_mul {x y : PowerSeries (PowerSeries R.E)} (hx : Sym2 x) (hy : Sym2 y) :
    Sym2 (x * y) := by
  intro i j
  rw [coeff_mul, map_sum, coeff_mul, map_sum]
  simp only [coeff_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  rw [hx, hy]

theorem sym2_one : Sym2 (1 : PowerSeries (PowerSeries R.E)) := by
  intro i j
  simp only [coeff_one]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, coeff_one]

theorem sym2_Fh_pow (n : ℕ) : Sym2 (Fh G ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact sym2_one
  | succ n ih =>
    rw [pow_succ]
    refine sym2_mul ih ?_
    intro i j
    rw [coeff_Fh, coeff_Fh, G.comm]

noncomputable def sF : PowerSeries R.E →+* PowerSeries (PowerSeries R.E) :=
  subst2Hom (Fh G) (low2_Fh G)

theorem sF_apply (h : PowerSeries R.E) : sF G h = subst2 (Fh G) h := rfl

noncomputable def Om : B3 R := map (sF G) (Fh G)

theorem c3_Om_pow (m a k l M : ℕ) (hM : a + k + 1 ≤ M) :
    c3 a k l (Om G ^ m) = ∑ n ∈ Finset.range M,
      coeff n (coeff l (Fh G ^ m)) * coeff a (coeff k (Fh G ^ n)) := by
  rw [Om, ← map_pow, c3, coeff_map, sF_apply, coeff_subst2_sum _ (low2_Fh G) _ k a M hM]

theorem Om_swap (m a k l : ℕ) : c3 a k l (Om G ^ m) = c3 k a l (Om G ^ m) := by
  rw [c3_Om_pow G m a k l (a + k + 1) le_rfl, c3_Om_pow G m k a l (a + k + 1) (by omega)]
  apply Finset.sum_congr rfl
  intro n _
  rw [sym2_Fh_pow G n a k]

/-- the left composite `F(F(X,Y),Z)` -/
noncomputable def PP : FPS3 R :=
  eval2In3 R G.F (eval2In3 R G.F (varX3 R) (varY3 R)) (varZ3 R)

theorem T3_U : T3 (eval2In3 R G.F (varX3 R) (varY3 R)) = C (Fh G) := by
  apply ext3
  intro a b c
  rw [c3_T3, eval_c3, T3_varX, T3_varY]
  rw [sum_tri_single _ a b (fun i j => G.F i j * c3 a b c ((C (C X) : B3 R) ^ i * (C X) ^ j))]
  · rw [if_pos (by omega), c3_XY]
    simp only [c3, coeff_C]
    by_cases hc : c = 0
    · simp [hc, coeff_Fh]
    · simp [hc]
  · intro i j hij
    rw [c3_XY, if_neg (by omega), mul_zero]

theorem T3_PP : T3 (PP G) = Om G := by
  apply ext3
  intro a b c
  rw [PP, c3_T3, eval_c3, T3_U, T3_varZ]
  have hO := c3_Om_pow G 1 a b c (a + b + c + 1) (by omega)
  rw [pow_one, pow_one] at hO
  rw [hO]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [c3_CX, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', coeff_Fh]
  split_ifs with h
  · rfl
  · rw [low2_pow (low2_Fh G) i b a (by simp only [Finset.mem_range] at h hi; omega), mul_zero]

theorem rot_PP : rot (PP G) = PP G := by
  have hPQ : PP G = eval2In3 R G.F (varX3 R) (eval2In3 R G.F (varY3 R) (varZ3 R)) := G.assoc
  calc rot (PP G) = rot (eval2In3 R G.F (varX3 R) (eval2In3 R G.F (varY3 R) (varZ3 R))) := by
        rw [← hPQ]
    _ = eval2In3 R G.F (varZ3 R) (eval2In3 R G.F (varX3 R) (varY3 R)) := by
        rw [rot_eval, rot_eval, rot_varX, rot_varY, rot_varZ]
    _ = PP G := by rw [eval_comm _ G.comm]; rfl

theorem Om_cyc (m a b c : ℕ) : c3 a b c (Om G ^ m) = c3 c a b (Om G ^ m) := by
  rw [← T3_PP, ← T3_pow, c3_T3, c3_T3]
  conv_lhs => rw [← rot_PP G, ← rot_pow]
  rfl

theorem Om_symm (m a k l : ℕ) : c3 a k l (Om G ^ m) = c3 a l k (Om G ^ m) := by
  rw [Om_cyc G m a k l, Om_swap G m l a k]

end FGL

/-! The operators `DL k` (coefficients of `h(F(X,Y))` in `Y`) -/

section Ops
variable {R : CommRingS} (G : FormalGroupLaw R)

noncomputable def DL (k : ℕ) : Module.End R.E (PowerSeries R.E) where
  toFun h := coeff k (subst2 (Fh G) h)
  map_add' x y := by rw [subst2_add, map_add]
  map_smul' a x := by
    rw [RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul, subst2_mul _ (low2_Fh G), subst2_C,
      coeff_C_mul]

theorem DL_apply (k : ℕ) (h : PowerSeries R.E) : DL G k h = coeff k (subst2 (Fh G) h) := rfl

theorem DL_C_mul (k : ℕ) (a : R.E) (x : PowerSeries R.E) : DL G k (C a * x) = C a * DL G k x := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem coeff_DL (k a M : ℕ) (hM : a + k + 1 ≤ M) (h : PowerSeries R.E) :
    coeff a (DL G k h) = ∑ n ∈ Finset.range M, coeff n h * coeff a (coeff k (Fh G ^ n)) := by
  rw [DL_apply, coeff_subst2_sum _ (low2_Fh G) h k a M hM]

theorem DL_DL (k l a : ℕ) (h : PowerSeries R.E) :
    coeff a (DL G k (DL G l h)) =
      ∑ m ∈ Finset.range (a + k + l + 1), coeff m h * c3 a k l (Om G ^ m) := by
  rw [coeff_DL G k a (a + k + 1) le_rfl]
  have step : ∀ n ∈ Finset.range (a + k + 1),
      coeff n (DL G l h) * coeff a (coeff k (Fh G ^ n)) =
        ∑ m ∈ Finset.range (a + k + l + 1),
          coeff m h * (coeff n (coeff l (Fh G ^ m)) * coeff a (coeff k (Fh G ^ n))) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [coeff_DL G l n (a + k + l + 1) (by omega), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, c3_Om_pow G m a k l (a + k + 1) le_rfl]

theorem DL_comm (k l : ℕ) : DL G k * DL G l = DL G l * DL G k := by
  apply LinearMap.ext
  intro h
  apply PowerSeries.ext
  intro a
  rw [Module.End.mul_apply, Module.End.mul_apply, DL_DL, DL_DL,
    show a + l + k = a + k + l by omega]
  apply Finset.sum_congr rfl
  intro m _
  rw [Om_symm G m a k l]

theorem DL_const (m : ℕ) (h : PowerSeries R.E) : constantCoeff (DL G m h) = coeff m h := by
  have key : (map constantCoeff).comp (sF G) = RingHom.id (PowerSeries R.E) := by
    apply ringHom_eq
    · intro a
      rw [RingHom.comp_apply, sF_apply, subst2_C, map_C, constantCoeff_C, RingHom.id_apply]
    · rw [RingHom.comp_apply, sF_apply, subst2_X _ (low2_Fh G), mapc_Fh, RingHom.id_apply]
    · rw [RingHom.comp_apply, sF_apply, subst2_X _ (low2_Fh G), mapc_Fh, constantCoeff_X]
  have := congrArg (coeff m) (RingHom.congr_fun key h)
  rw [RingHom.comp_apply, coeff_map, RingHom.id_apply, sF_apply] at this
  rw [DL_apply]
  exact this

theorem coeff0_Fh_pow (n : ℕ) : coeff 0 (Fh G ^ n) = X ^ n := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, Fh_zero]

theorem coeff1_Fh_pow (n : ℕ) :
    coeff 1 (Fh G ^ n) = (n : PowerSeries R.E) * X ^ (n - 1) * coeff 1 (Fh G) := by
  induction n with
  | zero => rw [pow_zero, coeff_one, if_neg one_ne_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ n ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.succ_eq_add_one,
      Nat.sub_zero, Nat.sub_self]
    rw [ih, coeff0_Fh_pow, Fh_zero]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

theorem DL1_eq (h : PowerSeries R.E) : DL G 1 h = coeff 1 (Fh G) * derivative R.E h := by
  ext i
  rw [coeff_DL G 1 i (i + 1 + 1) (by omega), Finset.sum_range_succ']
  simp only [coeff1_Fh_pow, Nat.cast_zero, zero_mul, map_zero, mul_zero, add_zero]
  rw [mul_comm (coeff 1 (Fh G)), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp only [coeff_derivative, Nat.add_sub_cancel]
  rw [← map_natCast (C (R := R.E)) (k + 1), mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    if_pos (by omega)]
  push_cast
  ring

end Ops

/-! Composition with `F(u(Y), Y)` -/

section Euh
variable {A : Type*} [CommRing A]

noncomputable def EuHf (u : PowerSeries A) (Gs : PowerSeries (PowerSeries A)) : PowerSeries A :=
  subst1 (X : PowerSeries A) (mk fun k => subst1 u (coeff k Gs))

theorem coeff_EuHf (u : PowerSeries A) (Gs : PowerSeries (PowerSeries A)) (a : ℕ) :
    coeff a (EuHf u Gs) = ∑ k ∈ Finset.range (a + 1), coeff (a - k) (subst1 u (coeff k Gs)) := by
  rw [EuHf, coeff_evX]
  simp only [coeff_mk]

noncomputable def EuH (u : PowerSeries A) (hu : constantCoeff u = 0) :
    PowerSeries (PowerSeries A) →+* PowerSeries A :=
  (subst1Hom (R := PowerSeries A) (X : PowerSeries A) constantCoeff_X).comp
    (map (subst1Hom (R := A) u hu))

theorem EuH_apply (u : PowerSeries A) (hu : constantCoeff u = 0) (Gs : PowerSeries (PowerSeries A)) :
    EuH u hu Gs = EuHf u Gs := by
  rw [EuH, RingHom.comp_apply, subst1Hom_apply, EuHf]
  congr 1
  ext k
  rw [coeff_map, coeff_mk, subst1Hom_apply]

theorem EuH_C (u : PowerSeries A) (hu : constantCoeff u = 0) (a : A) :
    EuH u hu (C (C a)) = C a := by
  rw [EuH, RingHom.comp_apply, map_C, subst1Hom_apply, subst1Hom_apply, subst1_C, subst1_C,
    Algebra.algebraMap_self, RingHom.id_apply, ← C_eq_algebraMap]

end Euh

section Expand
variable {R : CommRingS} (G : FormalGroupLaw R)

theorem const_EuHf (u : PowerSeries R.E) (hu : constantCoeff u = 0) :
    constantCoeff (EuHf u (Fh G)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_EuHf, Finset.sum_range_one, Nat.sub_zero, Fh_zero,
    subst1_X u hu, coeff_zero_eq_constantCoeff_apply, hu]

theorem assoc_comp (u : PowerSeries R.E) (hu : constantCoeff u = 0) :
    subst1Hom (R := R.E) (EuHf u (Fh G)) (const_EuHf G u hu) = (EuH u hu).comp (sF G) := by
  apply ringHom_eq
  · intro a
    rw [subst1Hom_apply, subst1_C, ← C_eq_algebraMap, RingHom.comp_apply, sF_apply, subst2_C,
      EuH_C]
  · rw [subst1Hom_apply, subst1_X _ (const_EuHf G u hu), RingHom.comp_apply, sF_apply,
      subst2_X _ (low2_Fh G), EuH_apply]
  · rw [subst1Hom_apply, subst1_X _ (const_EuHf G u hu)]
    exact const_EuHf G u hu

noncomputable def mb : ℕ → PowerSeries R.E
  | 0 => 0
  | n + 1 => EuHf (mb n) (Fh G)

theorem mb_const (n : ℕ) : constantCoeff (mb G n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => exact const_EuHf G (mb G n) ih

noncomputable def EE : PowerSeries (Module.End R.E (PowerSeries R.E)) := mk fun k => DL G k

theorem expand (n : ℕ) : ∀ (a : ℕ) (h : PowerSeries R.E),
    coeff a (subst1 (mb G n) h) = constantCoeff ((coeff a (EE G ^ n)) h) := by
  induction n with
  | zero =>
    intro a h
    rw [pow_zero, coeff_one]
    show coeff a (subst1 0 h) = _
    rw [coeff_subst1_sum 0 (map_zero _) h a (a + 1) le_rfl]
    rcases a with _ | a
    · simp [coeff_one, coeff_zero_eq_constantCoeff_apply]
    · rw [if_neg (Nat.succ_ne_zero a), LinearMap.zero_apply, map_zero]
      apply Finset.sum_eq_zero
      intro r _
      rcases r with _ | r
      · rw [pow_zero, coeff_one, if_neg (Nat.succ_ne_zero a), mul_zero]
      · rw [zero_pow (Nat.succ_ne_zero r), map_zero, mul_zero]
  | succ n ih =>
    intro a h
    have hu := mb_const G n
    show coeff a (subst1 (EuHf (mb G n) (Fh G)) h) = _
    rw [← subst1Hom_apply (EuHf (mb G n) (Fh G)) (const_EuHf G _ hu) h, assoc_comp G (mb G n) hu,
      RingHom.comp_apply, EuH_apply, coeff_EuHf, pow_succ, coeff_mul, LinearMap.sum_apply,
      map_sum, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Prod.swap, Module.End.mul_apply]
    rw [ih, EE, coeff_mk, DL_apply, sF_apply]

end Expand

/-! Frobenius in characteristic `p` -/

section Frob

theorem frob_sum {S : Type*} [Semiring S] {p : ℕ} (hp : p.Prime) (hpS : (p : S) = 0)
    (x : ℕ → S) (hc : ∀ i j, Commute (x i) (x j)) (N : ℕ) :
    (∑ i ∈ Finset.range N, x i) ^ p = ∑ i ∈ Finset.range N, x i ^ p := by
  induction N with
  | zero => rw [Finset.sum_range_zero, Finset.sum_range_zero, zero_pow hp.ne_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    obtain ⟨r, hr⟩ :=
      (Commute.sum_left _ _ _ fun i _ => hc i N).exists_add_pow_prime_eq hp
    rw [hr, hpS, zero_mul, zero_mul, zero_mul, add_zero]

theorem monomial_pow' {S : Type*} [Semiring S] (k : ℕ) (a : S) (n : ℕ) :
    (monomial k a) ^ n = monomial (n * k) (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, zero_mul, monomial_zero_eq_C_apply, map_one]
  | succ n ih => rw [pow_succ, ih, monomial_mul_monomial, pow_succ, add_mul, one_mul]

theorem coeff_pow_congr {S : Type*} [Semiring S] (u v : PowerSeries S) (N : ℕ)
    (h : ∀ k < N, coeff k u = coeff k v) (n : ℕ) : ∀ k < N, coeff k (u ^ n) = coeff k (v ^ n) := by
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [ih q.1 (by omega), h q.2 (by omega)]

variable {R : CommRingS} (G : FormalGroupLaw R)

theorem coeff_EE_pow_p {p : ℕ} (hp : p.Prime) (hpA : (p : R.E) = 0) (m : ℕ) :
    coeff m (EE G ^ p) = if p ∣ m then DL G (m / p) ^ p else 0 := by
  have hE : ((p : ℕ) : Module.End R.E (PowerSeries R.E)) = 0 := by
    apply LinearMap.ext
    intro h
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul R.E, hpA, zero_smul,
      LinearMap.zero_apply]
  have hS : ((p : ℕ) : PowerSeries (Module.End R.E (PowerSeries R.E))) = 0 := by
    rw [← map_natCast (C (R := Module.End R.E (PowerSeries R.E))) p, hE, map_zero]
  have hx : ∀ i j, Commute (monomial i (DL G i)) (monomial j (DL G j)) := by
    intro i j
    show monomial i (DL G i) * monomial j (DL G j) = monomial j (DL G j) * monomial i (DL G i)
    rw [monomial_mul_monomial, monomial_mul_monomial, add_comm, DL_comm]
  have htr : ∀ k < m + 1, coeff k (EE G) =
      coeff k (∑ i ∈ Finset.range (m + 1), monomial i (DL G i)) := by
    intro k hk
    rw [EE, coeff_mk, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk)]
  rw [coeff_pow_congr _ _ (m + 1) htr p m (Nat.lt_succ_self m),
    frob_sum hp hS (fun i => monomial i (DL G i)) hx, map_sum]
  simp only [monomial_pow', coeff_monomial]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q hp.pos, Finset.sum_eq_single q]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
    · intro hq
      exfalso
      apply hq
      rw [Finset.mem_range]
      have := hp.two_le
      nlinarith
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    exact hdvd ⟨i, h⟩

end Frob

/-! Consequences in characteristic `p` -/

section CharP
variable {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : p.Prime) (hpA : (p : R.E) = 0)
include hp hpA

theorem coeff_mb_p (m : ℕ) :
    coeff m (mb G p) = if p ∣ m then constantCoeff ((DL G (m / p) ^ p) X) else 0 := by
  have e := expand G p m X
  rw [subst1_X _ (mb_const G p), coeff_EE_pow_p G hp hpA] at e
  rw [e]
  split_ifs
  · rfl
  · rw [LinearMap.zero_apply, map_zero]

theorem mb_vanish (m : ℕ) (hm : ¬ p ∣ m) : coeff m (mb G p) = 0 := by
  rw [coeff_mb_p G hp hpA, if_neg hm]

theorem hasse_c : coeff p (mb G p) = constantCoeff ((DL G 1 ^ p) X) := by
  rw [coeff_mb_p G hp hpA, if_pos (dvd_refl p), Nat.div_self hp.pos]

theorem Xp_dvd_mb : (X : PowerSeries R.E) ^ p ∣ mb G p := by
  rw [X_pow_dvd_iff]
  intro m hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, mb_const]
  · apply mb_vanish G hp hpA
    intro hd
    have := Nat.le_of_dvd h0 hd
    omega

theorem DLp_const (h : PowerSeries R.E) :
    constantCoeff ((DL G 1 ^ p) h) = coeff p (mb G p) * coeff 1 h := by
  have e := expand G p p h
  rw [coeff_EE_pow_p G hp hpA, if_pos (dvd_refl p), Nat.div_self hp.pos] at e
  rw [← e, coeff_subst1_sum _ (mb_const G p) h p (p + 1) le_rfl, Finset.sum_eq_single 1]
  · rw [pow_one, mul_comm]
  · intro r _ hr
    rcases r with _ | _ | r
    · rw [pow_zero, coeff_one, if_neg hp.ne_zero, mul_zero]
    · exact absurd rfl hr
    · have hd : (X : PowerSeries R.E) ^ (p * (r + 2)) ∣ mb G p ^ (r + 2) := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (Xp_dvd_mb G hp hpA) _
      have h2 := hp.two_le
      rw [X_pow_dvd_iff.mp hd p (by nlinarith), mul_zero]
  · intro h1
    exfalso
    apply h1
    rw [Finset.mem_range]
    have := hp.two_le
    omega

theorem DLp (h : PowerSeries R.E) : (DL G 1 ^ p) h = C (coeff p (mb G p)) * DL G 1 h := by
  ext m
  have hc : DL G m * DL G 1 ^ p = DL G 1 ^ p * DL G m :=
    Commute.pow_right (DL_comm G m 1 : Commute (DL G m) (DL G 1)) p
  calc coeff m ((DL G 1 ^ p) h) = constantCoeff (DL G m ((DL G 1 ^ p) h)) :=
        (DL_const G m _).symm
    _ = constantCoeff ((DL G 1 ^ p) (DL G m h)) := by
        rw [← Module.End.mul_apply, hc, Module.End.mul_apply]
    _ = coeff p (mb G p) * coeff 1 (DL G m h) := DLp_const G hp hpA _
    _ = coeff p (mb G p) * constantCoeff (DL G 1 (DL G m h)) := by rw [DL_const]
    _ = coeff p (mb G p) * constantCoeff (DL G m (DL G 1 h)) := by
        rw [← Module.End.mul_apply, ← DL_comm G m 1, Module.End.mul_apply]
    _ = coeff p (mb G p) * coeff m (DL G 1 h) := by rw [DL_const]
    _ = coeff m (C (coeff p (mb G p)) * DL G 1 h) := (coeff_C_mul _ _ _).symm

end CharP

/-! Translation to the statement -/

section Main
variable {R : CommRingS} (G : FormalGroupLaw R)

theorem fps_eq_of_mk {f g : FPS R} (h : mk f = mk g) : f = g := by
  funext n
  rw [← coeff_mk n f, h, coeff_mk]

theorem mk_invDiffUnit : mk (invDiffUnit G) = coeff 1 (Fh G) := by
  ext i
  rw [coeff_mk, coeff_Fh]
  rfl

theorem mk_invDeriv (f : FPS R) : mk (invDeriv G f) = DL G 1 (mk f) := by
  rw [invDeriv, mk_mulFPS, mk_invDiffUnit, mk_derivFPS, DL1_eq]

theorem mk_iterDeriv (k : ℕ) (f : FPS R) : mk (iterDeriv G k f) = (DL G 1 ^ k) (mk f) := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_apply]; rfl
  | succ k ih =>
    show mk (invDeriv G (iterDeriv G k f)) = _
    rw [mk_invDeriv, ih, pow_succ', Module.End.mul_apply]

theorem mk_iterScaled (lam : R.E) (k : ℕ) (f : FPS R) :
    mk (iterScaledDeriv G lam k f) = C (lam ^ k) * (DL G 1 ^ k) (mk f) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, map_one, one_mul, Module.End.one_apply]; rfl
  | succ k ih =>
    show mk (smulFPS R lam (invDeriv G (iterScaledDeriv G lam k f))) = _
    rw [mk_smulFPS, mk_invDeriv, ih, DL_C_mul, pow_succ' (DL G 1) k, Module.End.mul_apply,
      pow_succ lam k, map_mul]
    ring

theorem hasseKM_eq (p : ℕ) : hasseKM G p = constantCoeff ((DL G 1 ^ p) X) := by
  show iterDeriv G p (varT R) 0 = _
  rw [← coeff_mk 0 (iterDeriv G p (varT R)), mk_iterDeriv, mk_varT,
    coeff_zero_eq_constantCoeff_apply]

theorem mk_mulBy (n : ℕ) : mk (mulBy G n) = mb G n := by
  induction n with
  | zero => exact mk_zeroFPS
  | succ n ih =>
    show mk (eval2 R G.F (mulBy G n) (varT R)) = EuHf (mb G n) (Fh G)
    ext a
    rw [coeff_mk, coeff_EuHf]
    simp only [eval2, sumNat_eq, mul_def]
    rw [sum_tri_swap]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_subst1_sum (mb G n) (mb_const G n) _ (a - j) (a - j + 1) le_rfl,
      show a + 1 - j = a - j + 1 by omega]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mulFPS, mk_powFPS, mk_powFPS, mk_varT, ih, coeff_mul_X_pow', if_pos (by omega),
      coeff_Fh]

end Main

theorem part1 (p : Nat) (hp : NatPrime p) (R : CommRingS) (hpR : natCastR R p = R.zero)
    (G : FormalGroupLaw R) :
    (∃ V : FPS R,
      V 0 = R.zero ∧
      (∀ n, mulBy G p n = if p ∣ n then V (n / p) else R.zero) ∧
      V 1 = hasseVerschiebung G p) ∧
    (∀ f : FPS R,
      iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f)) ∧
    hasseVerschiebung G p = hasseKM G p ∧
    (∀ (lam : R.E) (f : FPS R),
      iterScaledDeriv G lam p f =
        smulFPS R (R.mul (powR R lam (p - 1)) (hasseVerschiebung G p))
          (smulFPS R lam (invDeriv G f))) := by
  have hpp : p.Prime := Nat.prime_def.mpr hp
  have hpA : ((p : ℕ) : R.E) = 0 := hpR
  have hmb : ∀ n, mulBy G p n = coeff n (mb G p) := fun n => by rw [← mk_mulBy, coeff_mk]
  have hV : hasseVerschiebung G p = coeff p (mb G p) := hmb p
  have hK : hasseKM G p = coeff p (mb G p) := by
    rw [hasseKM_eq, hasse_c G hpp hpA]
  refine ⟨⟨fun k => mulBy G p (p * k), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show mulBy G p (p * 0) = R.zero
    rw [mul_zero, hmb, coeff_zero_eq_constantCoeff_apply, mb_const]
    rfl
  · intro n
    split_ifs with h
    · show mulBy G p n = mulBy G p (p * (n / p))
      rw [Nat.mul_div_cancel' h]
    · rw [hmb, mb_vanish G hpp hpA n h]
      rfl
  · show mulBy G p (p * 1) = mulBy G p p
    rw [mul_one]
  · intro f
    apply fps_eq_of_mk
    rw [mk_iterDeriv, mk_smulFPS, mk_invDeriv, DLp G hpp hpA, hK]
  · rw [hV, hK]
  · intro lam f
    apply fps_eq_of_mk
    rw [mk_iterScaled, mk_smulFPS, mk_smulFPS, mk_invDeriv, DLp G hpp hpA, hV, mul_def, pow_def,
      ← pow_sub_one_mul hpp.ne_zero lam, map_mul, map_mul]
    ring

/-! Examples: additive and multiplicative laws -/

section Part2

theorem sum_tri_pick {M : Type*} [AddCommMonoid M] (N a0 b0 : ℕ) (y : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
      (if i = a0 ∧ j = b0 then y i j else 0) = if a0 + b0 ≤ N then y a0 b0 else 0 := by
  rw [sum_tri_single N a0 b0 (fun i j => if i = a0 ∧ j = b0 then y i j else 0)
    (fun i j hij => if_neg (by omega))]
  rw [if_pos (⟨rfl, rfl⟩ : a0 = a0 ∧ b0 = b0)]

noncomputable def Fc (R : CommRingS) (c : R.E) : FPS2 R := fun i j =>
  if i = 1 ∧ j = 0 then (1 : R.E) else if i = 0 ∧ j = 1 then (1 : R.E)
  else if i = 1 ∧ j = 1 then c else (0 : R.E)

theorem Fc_split (R : CommRingS) (c : R.E) (i j : ℕ) (y : R.E) :
    Fc R c i j * y = ((if i = 1 ∧ j = 0 then y else 0) + (if i = 0 ∧ j = 1 then y else 0)) +
      (if i = 1 ∧ j = 1 then c * y else 0) := by
  simp only [Fc]
  split_ifs <;> first | (exfalso; omega) | ring

theorem mul_low {R : CommRingS} (g h : FPS3 R) (hg : g 0 0 0 = 0) (hh : h 0 0 0 = 0)
    (a b c : ℕ) (hN : a + b + c ≤ 1) : c3 a b c (T3 g * T3 h) = 0 := by
  rw [c3_mul]
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro i hi
  rw [c3_T3, c3_T3]
  simp only [Finset.mem_range] at hi hj hk
  by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    rw [hg, zero_mul]
  · have e1 : a - i = 0 := by omega
    have e2 : b - j = 0 := by omega
    have e3 : c - k = 0 := by omega
    rw [e1, e2, e3, hh, mul_zero]

theorem eval_Gc {R : CommRingS} (c : R.E) (g h : FPS3 R) (hg : g 0 0 0 = 0) (hh : h 0 0 0 = 0) :
    T3 (eval2In3 R (Fc R c) g h) = T3 g + T3 h + C (C (C c)) * (T3 g * T3 h) := by
  apply ext3
  intro a b c'
  rw [c3_T3, eval_c3, c3_add, c3_add, c3_C3_mul, c3_T3, c3_T3]
  simp only [Fc_split, Finset.sum_add_distrib]
  rw [sum_tri_pick, sum_tri_pick, sum_tri_pick]
  rcases Nat.lt_or_ge (a + b + c') 2 with hlt | hge
  · rw [mul_low g h hg hh a b c' (by omega), mul_zero, add_zero,
      if_neg (show ¬(1 + 1 ≤ a + b + c') by omega), add_zero]
    rcases Nat.lt_or_ge (a + b + c') 1 with h0 | h1
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c' = 0 := by omega
      subst ha hb hc
      rw [if_neg (show ¬(1 + 0 ≤ 0 + 0 + 0) by omega), if_neg (show ¬(0 + 1 ≤ 0 + 0 + 0) by omega),
        hg, hh]
      simp only [add_zero]
    · rw [if_pos (show 1 + 0 ≤ a + b + c' by omega), if_pos (show 0 + 1 ≤ a + b + c' by omega)]
      simp only [pow_one, pow_zero, mul_one, one_mul, c3_T3, add_zero]
  · rw [if_pos (show 1 + 0 ≤ a + b + c' by omega), if_pos (show 0 + 1 ≤ a + b + c' by omega),
      if_pos (show 1 + 1 ≤ a + b + c' by omega)]
    simp only [pow_one, pow_zero, mul_one, one_mul, c3_T3]

theorem eval_Fc_zero {R : CommRingS} (c : R.E) (g h : FPS3 R) :
    eval2In3 R (Fc R c) g h 0 0 0 = 0 := by
  rw [eval_c3]
  simp [Fc]

noncomputable def Gc (R : CommRingS) (c : R.E) : FormalGroupLaw R where
  F := Fc R c
  unit_right := by
    intro i
    simp only [Fc]
    by_cases h : i = 1 <;> simp [h, one_def, zero_def]
  unit_left := by
    intro j
    simp only [Fc]
    by_cases h : j = 1 <;> simp [h, one_def, zero_def]
  comm := by
    intro i j
    simp only [Fc]
    split_ifs <;> first | rfl | (exfalso; omega)
  assoc := by
    apply T3_inj
    have hX0 : varX3 R 0 0 0 = 0 := by simp [varX3, zero_def]
    have hY0 : varY3 R 0 0 0 = 0 := by simp [varY3, zero_def]
    have hZ0 : varZ3 R 0 0 0 = 0 := by simp [varZ3, zero_def]
    rw [eval_Gc c _ _ (eval_Fc_zero c _ _) hZ0, eval_Gc c _ _ hX0 hY0,
      eval_Gc c _ _ hX0 (eval_Fc_zero c _ _), eval_Gc c _ _ hY0 hZ0]
    ring

theorem om_Gc (R : CommRingS) (c : R.E) : coeff 1 (Fh (Gc R c)) = 1 + C c * X := by
  ext i
  rw [coeff_Fh, map_add, coeff_one, coeff_C_mul, coeff_X]
  show Fc R c i 1 = _
  simp only [Fc]
  rcases i with _ | _ | i <;> simp

theorem deriv_C_mul {A : Type*} [CommRing A] (a : A) (f : PowerSeries A) :
    derivative A (C a * f) = C a * derivative A f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

theorem DL1_Gc_pow (R : CommRingS) (c : R.E) (k : ℕ) :
    (DL (Gc R c) 1 ^ (k + 1)) X = C (c ^ k) * (1 + C c * X) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, DL1_eq, om_Gc, derivative_X, mul_one, pow_zero, map_one, one_mul]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, DL1_eq, om_Gc]
    have hd : derivative R.E (C (c ^ k) * (1 + C c * X)) = C (c ^ k) * C c := by
      rw [deriv_C_mul, map_add, derivative_one, deriv_C_mul, derivative_X, zero_add, mul_one]
    rw [hd, pow_succ, map_mul]
    ring

theorem hasseKM_Gc (R : CommRingS) (c : R.E) (p : ℕ) (hp1 : 1 ≤ p) :
    hasseKM (Gc R c) p = c ^ (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [hasseKM_eq, DL1_Gc_pow, map_mul, constantCoeff_C, map_add, map_one, map_mul,
    constantCoeff_C, constantCoeff_X, mul_zero, add_zero, mul_one, Nat.add_sub_cancel]

def ZR (p : ℕ) : CommRingS where
  E := ZMod p
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add
  right_distrib := add_mul

theorem natCast_ZR (p n : ℕ) : natCastR (ZR p) n = ((n : ℕ) : ZMod p) := by
  induction n with
  | zero =>
    show (0 : ZMod p) = ((0 : ℕ) : ZMod p)
    rw [Nat.cast_zero]
  | succ n ih =>
    show (ZR p).add (natCastR (ZR p) n) (ZR p).one = ((n + 1 : ℕ) : ZMod p)
    rw [ih]
    show ((n : ℕ) : ZMod p) + 1 = ((n + 1 : ℕ) : ZMod p)
    rw [Nat.cast_succ]

end Part2

theorem part2 (p : Nat) (hp : NatPrime p) :
    ∃ (R : CommRingS) (Gord Gss : FormalGroupLaw R),
      natCastR R p = R.zero ∧
      R.one ≠ R.zero ∧
      hasseVerschiebung Gord p = R.one ∧
      hasseKM Gord p = R.one ∧
      hasseVerschiebung Gss p = R.zero ∧
      hasseKM Gss p = R.zero := by
  have hpp : p.Prime := Nat.prime_def.mpr hp
  have h2 := hpp.two_le
  have hpR : natCastR (ZR p) p = (ZR p).zero := by
    rw [natCast_ZR]
    exact ZMod.natCast_self p
  have hK1 : hasseKM (Gc (ZR p) 1) p = (ZR p).one := by
    rw [hasseKM_Gc _ _ p (by omega), one_pow]
    rfl
  have hK0 : hasseKM (Gc (ZR p) 0) p = (ZR p).zero := by
    rw [hasseKM_Gc _ _ p (by omega), zero_pow (by omega)]
    rfl
  refine ⟨ZR p, Gc (ZR p) 1, Gc (ZR p) 0, hpR, ?_, ?_, hK1, ?_, hK0⟩
  · show (1 : ZMod p) ≠ 0
    haveI : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  · rw [(part1 p hp (ZR p) hpR (Gc (ZR p) 1)).2.2.1, hK1]
  · rw [(part1 p hp (ZR p) hpR (Gc (ZR p) 0)).2.2.1, hK0]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_236276.main := ⟨Sol.part1, Sol.part2⟩
