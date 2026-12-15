import OMAStatements.S_mo_172502

namespace RosenlichtProof

open OMA.S_mo_172502
open MvPolynomial

lemma proj_homogeneous {k : Type*} [Field k] (p : ℕ) (hp : 2 < p) (a : k) :
    (rosenlichtProj p a).IsHomogeneous p := by
  have hm : (X (R := k) (0 : Fin 3) * X 2 ^ (p - 1)).IsHomogeneous (1 + (p - 1)) :=
    (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X_pow 2 (p - 1))
  rw [show 1 + (p - 1) = p by omega] at hm
  unfold rosenlichtProj
  exact IsHomogeneous.add (IsHomogeneous.sub (isHomogeneous_X_pow 1 p) hm)
    (isHomogeneous_C_mul_X_pow a 0 p)

lemma affine_eval {K : Type*} [Field K] (p : ℕ) (a : K) (u : Fin 2 → K) :
    MvPolynomial.eval u (rosenlichtAffine p a) = u 1 ^ p - u 0 + a * u 0 ^ p := by
  simp only [rosenlichtAffine, map_add, map_sub, map_mul, map_pow, eval_X, eval_C]

lemma affine_origin {K : Type*} [Field K] (p : ℕ) (hp : 2 < p) (a : K) :
    MvPolynomial.eval ![0, 0] (rosenlichtAffine p a) = 0 := by
  rw [affine_eval]
  change (0 : K) ^ p - 0 + a * 0 ^ p = 0
  rw [zero_pow (show p ≠ 0 by omega), sub_zero, mul_zero, add_zero]

lemma affine_add {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (u v : Fin 2 → K) :
    MvPolynomial.eval (u + v) (rosenlichtAffine p a) =
      MvPolynomial.eval u (rosenlichtAffine p a) +
      MvPolynomial.eval v (rosenlichtAffine p a) := by
  simp only [affine_eval, Pi.add_apply]
  rw [add_pow_char (u 1) (v 1) p, add_pow_char (u 0) (v 0) p]
  ring

lemma pderiv_pth {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (i : Fin 2) (f : MvPolynomial (Fin 2) K) :
    pderiv i (f ^ p) = 0 := by
  rw [pderiv_pow, CharP.cast_eq_zero (MvPolynomial (Fin 2) K) p, zero_mul, zero_mul]

lemma affine_smooth {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (a : K) (u : Fin 2 → K) :
    MvPolynomial.eval u (pderiv 0 (rosenlichtAffine p a)) ≠ 0 := by
  simp only [rosenlichtAffine, map_add, map_sub, pderiv_C_mul, pderiv_pth p,
    pderiv_X_self, mul_zero, add_zero, map_zero, map_one]
  exact sub_ne_zero.mpr zero_ne_one

lemma chart_eval {K : Type*} [Field K] (p : ℕ) (hp : 2 < p) (a y : K) :
    MvPolynomial.eval ![y, 0] (rosenlichtInfChart p a) = y ^ p + a := by
  simp only [rosenlichtInfChart, map_add, map_sub, map_pow, eval_X, eval_C]
  change y ^ p - (0 : K) ^ (p - 1) + a = y ^ p + a
  rw [zero_pow (show p - 1 ≠ 0 by omega), sub_zero]

lemma no_chart_root {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : 2 < p) (a : k) (ha : ∀ b : k, b ^ p ≠ a) (y : k) :
    MvPolynomial.eval ![y, 0] (rosenlichtInfChart p a) ≠ 0 := by
  rw [chart_eval p hp]
  intro h
  apply ha (0 - y)
  rw [sub_pow_char (p := p), zero_pow (show p ≠ 0 by omega)]
  calc
    0 - y ^ p = (y ^ p + a) - y ^ p := by rw [h]
    _ = a := by ring

lemma chart_partial {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : 2 < p) (a y : K) (i : Fin 2) :
    MvPolynomial.eval ![y, 0] (pderiv i (rosenlichtInfChart p a)) = 0 := by
  have hz : MvPolynomial.eval ![y, 0] (X (1 : Fin 2) ^ (p - 1 - 1)) = 0 := by
    rw [map_pow, eval_X]
    change (0 : K) ^ (p - 1 - 1) = 0
    exact zero_pow (by omega)
  unfold rosenlichtInfChart
  rw [map_add, map_sub, pderiv_pth p, pderiv_C, pderiv_pow]
  simp only [map_add, map_sub, map_zero, map_mul, hz, mul_zero, zero_mul, sub_zero, add_zero]

theorem main_proof :
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (k : Type*) [Field k] [CharP k p] (a : k),
        (∀ b : k, b ^ p ≠ a) →
        -- 1. The projective closure polynomial is homogeneous of degree `p`.
        (rosenlichtProj p a).IsHomogeneous p ∧
        -- 2. The affine curve is an additive subgroup over every `k`-algebra `K` and smooth everywhere.
        (∀ (K : Type*) [Field K] [Algebra k K],
          (MvPolynomial.eval ![0, 0] (rosenlichtAffine p (algebraMap k K a)) = 0) ∧
          (∀ u v : Fin 2 → K,
            MvPolynomial.eval u (rosenlichtAffine p (algebraMap k K a)) = 0 →
            MvPolynomial.eval v (rosenlichtAffine p (algebraMap k K a)) = 0 →
            MvPolynomial.eval (u + v) (rosenlichtAffine p (algebraMap k K a)) = 0) ∧
          (∀ u : Fin 2 → K,
            MvPolynomial.eval u (pderiv 0 (rosenlichtAffine p (algebraMap k K a))) ≠ 0)) ∧
        -- 3. No `k`-point lies on the line at infinity `z = 0` in the chart `x = 1`.
        (∀ y : k, MvPolynomial.eval ![y, 0] (rosenlichtInfChart p a) ≠ 0) ∧
        -- 4. Over any field extension `K / k` containing `α` with `α^p + a = 0`, the point
        -- `(α, 0)` at infinity is singular (both partial derivatives vanish).
        (∀ (K : Type*) [Field K] [Algebra k K] (α : K),
          α ^ p + algebraMap k K a = 0 →
          MvPolynomial.eval ![α, 0] (rosenlichtInfChart p (algebraMap k K a)) = 0 ∧
          MvPolynomial.eval ![α, 0] (pderiv 0 (rosenlichtInfChart p (algebraMap k K a))) = 0 ∧
          MvPolynomial.eval ![α, 0] (pderiv 1 (rosenlichtInfChart p (algebraMap k K a))) = 0) := by
  intro p hprime hp k hk hchar a ha
  refine ⟨proj_homogeneous p hp a, ?_, no_chart_root p hp a ha, ?_⟩
  · intro K hK hAlg
    letI : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap k K) p (by omega)
    refine ⟨affine_origin p hp _, ?_, affine_smooth p _⟩
    intro u v hu hv
    rw [affine_add p, hu, hv, add_zero]
  · intro K hK hAlg α hα
    letI : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap k K) p (by omega)
    refine ⟨?_, chart_partial p hp _ α 0, chart_partial p hp _ α 1⟩
    rw [chart_eval p hp, hα]

end RosenlichtProof

theorem OMA.solution : type_of% @OMA.S_mo_172502.main := RosenlichtProof.main_proof
