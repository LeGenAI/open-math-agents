import OMAStatements.S_mo_296792
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Sites.Abelian

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol hcomp halg hhol hres
  subst hcomp
  have hinc : ∀ U : X.affineOpensᵒᵖ,
      QuasiIso ((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex
        (ComplexShape.up ℕ)).map inc) := by
    intro U
    have h1 := hhol U
    have h2 := halg U
    rw [Functor.map_comp] at h2
    exact quasiIso_of_comp_right _ _ (hφ := h1) (hφφ' := h2)
  have hq : QuasiIso (inc ≫ res) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    rw [Functor.map_comp]
    have h1 := hinc U
    have h2 := hres U
    infer_instance
  infer_instance
