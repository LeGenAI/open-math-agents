import OMAStatements.S_mo_133947

namespace AffineCurveProof

open OMA.S_mo_133947
open Polynomial

section RationalPoints

variable {K : Type} [Field K]

lemma numerator_identity (z : RatFunc K) :
    algebraMap K[X] (RatFunc K) z.num = z * algebraMap K[X] (RatFunc K) z.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z))).mp
    (RatFunc.num_div_denom z)

lemma derivative_pth (p : ℕ) [CharP K p] (F : K[X]) :
    derivative (F ^ p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K p, map_zero, zero_mul, zero_mul]

-- A polynomial which becomes a p-th power in the fraction field has zero derivative.
lemma derivative_of_fraction_power (p : ℕ) [CharP K p] (F : K[X]) (z : RatFunc K)
    (h : algebraMap K[X] (RatFunc K) F = z ^ p) : derivative F = 0 := by
  have he : F * z.denom ^ p = z.num ^ p := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul, map_pow, h, numerator_identity z, mul_pow]
  have hd := congrArg (derivative (R := K)) he
  rw [derivative_mul, derivative_pth p z.denom, derivative_pth p z.num,
    mul_zero, add_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_right (pow_ne_zero p (RatFunc.denom_ne_zero z))

lemma cleared_derivative (p : ℕ) [CharP K p] (hp : p ≠ 0) (x y : RatFunc K)
    (h : y ^ p = x - RatFunc.X * x ^ p) :
    derivative (x.num * x.denom ^ (p - 1)) = x.num ^ p := by
  have he : algebraMap K[X] (RatFunc K) (x.num * x.denom ^ (p - 1) - X * x.num ^ p) =
      (y * algebraMap K[X] (RatFunc K) x.denom) ^ p := by
    simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, numerator_identity x, mul_pow]
    rw [mul_assoc, mul_pow_sub_one hp, h, sub_mul, mul_assoc]
  have hd := derivative_of_fraction_power p _ _ he
  have ht : derivative (X * x.num ^ p) = x.num ^ p := by
    rw [derivative_mul, derivative_X, derivative_pth p, one_mul, mul_zero, add_zero]
  rw [map_sub, ht] at hd
  exact sub_eq_zero.mp hd

lemma numerator_vanishes (p : ℕ) (hp : 2 < p) (A B : K[X]) (hc : IsCoprime A B)
    (hd : derivative (A * B ^ (p - 1)) = A ^ p) : A = 0 := by
  have hb : B ^ (p - 1 - 1) ∣ derivative (A * B ^ (p - 1)) :=
    pow_sub_one_dvd_derivative_of_pow_dvd (n := p - 1) (dvd_mul_left _ _)
  rw [hd] at hb
  have hdiv : B ∣ A ^ p :=
    (dvd_pow_self B (show p - 1 - 1 ≠ 0 by omega)).trans hb
  have hc' : IsCoprime B (A ^ p) := hc.symm.pow_right
  have hu : IsUnit (B ^ (p - 1)) := (hc'.isUnit_of_dvd hdiv).pow (p - 1)
  have hself : A * B ^ (p - 1) ∣ derivative (A * B ^ (p - 1)) := by
    rw [hd, hu.mul_right_dvd]
    exact dvd_pow_self A (by omega)
  have hz := dvd_derivative_iff.mp hself
  rw [hd] at hz
  exact eq_zero_of_pow_eq_zero hz

lemma rational_points (p : ℕ) [CharP K p] (hp : 2 < p) (x y : RatFunc K)
    (h : y ^ p = x - RatFunc.X * x ^ p) : x = 0 ∧ y = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hx : x = 0 := RatFunc.num_eq_zero_iff.mp
    (numerator_vanishes p hp x.num x.denom (RatFunc.isCoprime_num_denom x)
      (cleared_derivative p hp0 x y h))
  rw [hx, zero_pow hp0, mul_zero, sub_zero] at h
  exact ⟨hx, eq_zero_of_pow_eq_zero h⟩

end RationalPoints

lemma parametrization {L : Type} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (t α : L) (ha : α ^ p = t) :
    Nonempty (L ≃ { q : L × L // q.2 ^ p = q.1 - t * q.1 ^ p }) := by
  have on_curve (u : L) : (u - α * u ^ p) ^ p = u ^ p - t * (u ^ p) ^ p := by
    rw [sub_pow_char u (α * u ^ p) (p := p), mul_pow, ha]
  refine ⟨{
    toFun := fun u => ⟨(u ^ p, u - α * u ^ p), on_curve u⟩
    invFun := fun q => q.val.2 + α * q.val.1
    left_inv := fun u => sub_add_cancel u (α * u ^ p)
    right_inv := ?_
  }⟩
  rintro ⟨⟨x, y⟩, hxy⟩
  change y ^ p = x - t * x ^ p at hxy
  have hu : (y + α * x) ^ p = x := by
    rw [add_pow_char y (α * x) p, mul_pow, ha, hxy, sub_add_cancel]
  apply Subtype.ext
  change ((y + α * x) ^ p, y + α * x - α * (y + α * x) ^ p) = (x, y)
  rw [hu, add_sub_cancel_right]

theorem main_proof :
    ∀ (k₀ : Type) [Field k₀] (p : ℕ) [Fact p.Prime] [CharP k₀ p],
      2 < p →
      (∀ x y : RatFunc k₀,
        y ^ p = x - RatFunc.X * x ^ p → x = 0 ∧ y = 0) ∧
      (∀ (L : Type) [Field L] [Algebra (RatFunc k₀) L] (α : L),
        α ^ p = algebraMap (RatFunc k₀) L RatFunc.X →
        Nonempty (L ≃ { q : L × L //
          q.2 ^ p = q.1 - algebraMap (RatFunc k₀) L RatFunc.X * q.1 ^ p })) := by
  intro k₀ _ p _ _ hp
  refine ⟨rational_points p hp, ?_⟩
  intro L _ _ α ha
  letI : CharP L p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc k₀) L) p (by omega)
  exact parametrization p (algebraMap (RatFunc k₀) L RatFunc.X) α ha

end AffineCurveProof

theorem OMA.solution : type_of% @OMA.S_mo_133947.main := AffineCurveProof.main_proof
