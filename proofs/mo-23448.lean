import OMAStatements.S_mo_23448
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Etale.Kaehler

theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  refine ⟨fun S T h h' φ n => ?_, fun A L _ _ _ _ _ _ _ _ => ?_⟩
  · have hcomm := HomologicalComplex.HomologySequence.δ_naturality φ h h' n (n + 1) rfl
    refine ⟨hcomm, fun x y hxy hx => ?_⟩
    unfold OMA.S_mo_23448.connection at hx ⊢
    have e := CategoryTheory.ConcreteCategory.congr_hom hcomm x
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, hx, map_zero, hxy] at e
    exact e.symm
  · haveI : Algebra.FormallyEtale A L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, fun a => ?_⟩
    rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k A L a,
      LinearEquiv.apply_symm_apply]
