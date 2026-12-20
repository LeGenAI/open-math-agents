import OMAStatements.S_mo_86419
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  obtain ⟨ev, hev⟩ : ∃ ev : SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₐ[ℝ] (V → ℝ),
      ∀ g : V →ₗ[ℝ] ℝ, ev (SymmetricAlgebra.ι ℝ _ g) = (g : V → ℝ) :=
    ⟨SymmetricAlgebra.lift (LinearMap.ltoFun ℝ V ℝ ℝ),
      fun g => (SymmetricAlgebra.lift_ι_apply _ g).trans LinearMap.ltoFun_apply⟩
  refine ⟨LinearMap.pi (fun a : V => TensorProduct.lift
      ((LinearMap.lsmul ℝ W).comp ((LinearMap.proj a).comp ev.toLinearMap))), ?_⟩
  intro i x ω a
  first
    | (rw [LinearMap.pi_apply, TensorProduct.lift.tmul, LinearMap.comp_apply,
          LinearMap.lsmul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          AlgHom.toLinearMap_apply, map_prod, Finset.prod_apply]
       simp only [hev])
    | simp [map_prod, Finset.prod_apply, hev]
