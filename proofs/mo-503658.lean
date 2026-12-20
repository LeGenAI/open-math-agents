import OMAStatements.S_mo_503658
import Mathlib

namespace Sol

open Polynomial

/-- The eigenspace has full algebraic multiplicity iff the second generalized eigenspace
equals the eigenspace. -/
theorem part3 {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (f : Module.End F V) (μ : F) :
    (Module.finrank F (f.eigenspace μ) = f.charpoly.rootMultiplicity μ ↔
      f.genEigenspace μ 2 = f.eigenspace μ) := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  have e1 : f.eigenspace μ = LinearMap.ker (f - μ • (1 : Module.End F V)) :=
    Module.End.eigenspace_def
  have e2 : f.genEigenspace μ 2 = LinearMap.ker ((f - μ • (1 : Module.End F V)) ^ 2) :=
    Module.End.genEigenspace_nat (f := f) (μ := μ) (k := 2)
  constructor
  · intro h
    have hle : f.eigenspace μ ≤ f.maxGenEigenspace μ := Module.End.eigenspace_le_maxGenEigenspace
    have heq : f.eigenspace μ = f.maxGenEigenspace μ := Submodule.eq_of_le_of_finrank_eq hle h
    apply le_antisymm
    · calc f.genEigenspace μ 2 ≤ f.maxGenEigenspace μ := (f.genEigenspace μ).monotone le_top
        _ = f.eigenspace μ := heq.symm
    · exact (f.genEigenspace μ).monotone (by norm_num)
  · intro h
    have h' : LinearMap.ker ((f - μ • (1 : Module.End F V)) ^ 1) =
        LinearMap.ker ((f - μ • (1 : Module.End F V)) ^ 2) := by
      rw [pow_one, ← e1, ← e2, h]
    have heq : f.maxGenEigenspace μ = f.eigenspace μ := by
      refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
      intro x hx
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ x).mp hx
      rw [e1, LinearMap.mem_ker]
      cases k with
      | zero =>
        rw [pow_zero, Module.End.one_apply] at hk
        rw [hk, map_zero]
      | succ m =>
        have hc := Module.End.ker_pow_constant (k := 1) h' m
        have hk' : x ∈ LinearMap.ker ((f - μ • (1 : Module.End F V)) ^ (1 + m)) := by
          rw [LinearMap.mem_ker, add_comm]
          exact hk
        rw [← hc, pow_one, LinearMap.mem_ker] at hk'
        exact hk'
    rw [heq]

/-- The reverse of a power is the power of the reverse (over a field). -/
theorem reverse_pow' {F : Type} [Field F] (a : F[X]) (n : ℕ) :
    (a ^ n).reverse = a.reverse ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, reverse_C]
  | succ n ih => rw [pow_succ, pow_succ, reverse_mul_of_domain, ih]

/-- The reverse of `X - C μ` is `C (-μ) * (X - C μ⁻¹)` for `μ ≠ 0`. -/
theorem reverse_X_sub_C' {F : Type} [Field F] (μ : F) (hμ : μ ≠ 0) :
    (X - C μ : F[X]).reverse = C (-μ) * (X - C μ⁻¹) := by
  have hX : (X : F[X]).reverse = 1 := by
    have h := reverse_X_mul (1 : F[X])
    rw [mul_one, ← C_1, reverse_C] at h
    rw [h, C_1]
  have e : (X - C μ : F[X]) = X + C (-μ) := by rw [C_neg, sub_eq_add_neg]
  have h1 : C (-μ) * C μ⁻¹ = (-1 : F[X]) := by
    rw [← C_mul, neg_mul, mul_inv_cancel₀ hμ, C_neg, C_1]
  rw [e, reverse_add_C, hX, natDegree_X, pow_one]
  linear_combination h1

/-- For a nonzero polynomial and `μ ≠ 0`, the multiplicity of `μ⁻¹` as a root of the reverse
equals the multiplicity of `μ` as a root. -/
theorem rootMult_reverse {F : Type} [Field F] (p : F[X]) (hp : p ≠ 0) (μ : F) (hμ : μ ≠ 0) :
    p.reverse.rootMultiplicity μ⁻¹ = p.rootMultiplicity μ := by
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp μ
  generalize p.rootMultiplicity μ = m at hpq ⊢
  subst hpq
  have hq' : q.reverse.eval μ⁻¹ ≠ 0 := by
    letI : Invertible μ := invertibleOfNonzero hμ
    intro h0
    apply hndvd
    rw [dvd_iff_isRoot, IsRoot.def]
    have h1 : eval₂ (RingHom.id F) (⅟μ) q.reverse = 0 := by
      rw [invOf_eq_inv, eval₂_id]
      exact h0
    have h2 := (eval₂_reverse_eq_zero_iff (RingHom.id F) μ q).mp h1
    rw [eval₂_id] at h2
    exact h2
  have hrev : ((X - C μ) ^ m * q).reverse = (C (-μ) ^ m * q.reverse) * (X - C μ⁻¹) ^ m := by
    rw [reverse_mul_of_domain, reverse_pow', reverse_X_sub_C' μ hμ, mul_pow]
    ring
  have hc : C (-μ) ≠ (0 : F[X]) := by
    rw [Ne, C_eq_zero]
    exact neg_ne_zero.mpr hμ
  have hq : q ≠ 0 := by
    rintro rfl
    exact hp (mul_zero _)
  have hne : C (-μ) ^ m * q.reverse ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ hc)
    rwa [Ne, reverse_eq_zero]
  rw [hrev, rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_eq_zero, zero_add]
  rw [IsRoot.def, eval_mul, eval_pow, eval_C]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hμ)) hq'

/-- A space injecting into the `μ`-eigenspace has dimension at most that of the eigenspace. -/
theorem finrank_le_eigenspace {F V M : Type} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [AddCommGroup M] [Module F M] [Module.Finite F M]
    (f : Module.End F V) (μ : F) (ι : M →ₗ[F] V) (hι : Function.Injective ι)
    (hfι : ∀ x : M, f (ι x) = μ • ι x) :
    Module.finrank F M ≤ Module.finrank F (f.eigenspace μ) := by
  let ι' : M →ₗ[F] f.eigenspace μ :=
    ι.codRestrict (f.eigenspace μ) (fun x => Module.End.mem_eigenspace_iff.mpr (hfι x))
  have hinj : Function.Injective ι' := fun a b hab => hι (congrArg Subtype.val hab)
  exact LinearMap.finrank_le_finrank_of_injective hinj

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_503658.main := by
  intro F _ V _ _ _ f μ
  refine ⟨LinearMap.finrank_maxGenEigenspace_eq f μ,
    fun k => LinearMap.finrank_genEigenspace_le f μ k, Sol.part3 f μ, ?_⟩
  intro hμ
  have hrev : f.charpoly.reverse.rootMultiplicity μ⁻¹ = f.charpoly.rootMultiplicity μ :=
    Sol.rootMult_reverse _ (LinearMap.charpoly_monic f).ne_zero μ hμ
  refine ⟨hrev, ?_⟩
  intro M _ _ _ ι hι hfι P₀ P₂ h₀ h₂
  refine ⟨?_, Polynomial.rootMultiplicity_eq_zero h₀, Polynomial.rootMultiplicity_eq_zero h₂⟩
  rw [hrev]
  exact le_trans (Sol.finrank_le_eigenspace f μ ι hι hfι) (LinearMap.finrank_eigenspace_le f μ)
