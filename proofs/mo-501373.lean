import OMAStatements.S_mo_501373
import Mathlib.Topology.LocallyConstant.Basic

open CategoryTheory TensorProduct

namespace Sol

open OMA.S_mo_501373

theorem part1 (Y : Type) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [ContinuousSMul ℂ Y] : Subsingleton Y := by
  have key : ∀ z : Y, z = 0 := by
    intro z
    have hcont : Continuous (fun c : ℂ => c • z) := continuous_id.smul continuous_const
    have hlc : IsLocallyConstant (fun c : ℂ => c • z) :=
      (IsLocallyConstant.iff_continuous _).2 hcont
    have h := hlc.apply_eq_of_preconnectedSpace 1 0
    simpa using h
  exact ⟨fun x y => by rw [key x, key y]⟩

variable {C : Type} [Category.{0} C] {r : ℕ}

noncomputable def phi (D : Charts C r) (i : C) : D.extended.obj i ≃+ D.topological.obj i :=
  (D.e i).symm.trans
    ((TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)).toAddEquiv.trans (D.t i))

noncomputable def isoAt (D : Charts C r) (i : C) : D.extended.obj i ≅ D.topological.obj i :=
  (phi D i).toAddCommGrpIso

theorem isoAt_hom_apply (D : Charts C r) (i : C) (x : D.extended.obj i) :
    (isoAt D i).hom x = phi D i x := rfl

theorem phi_tmul (D : Charts C r) (i : C) (b : D.B i) (v : Fin r → D.A i) :
    phi D i (D.e i (b ⊗ₜ[D.A i] v)) =
      D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
  have h1 : phi D i (D.e i (b ⊗ₜ[D.A i] v)) =
      D.t i (TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r) (b ⊗ₜ[D.A i] v)) := by
    unfold phi
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply, AddEquiv.trans_apply]
    rfl
  rw [h1, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  exact congrArg (D.t i) (funext fun l => Algebra.smul_def (v l) b)

theorem natural (D : Charts C r) {i j : C} (f : i ⟶ j) :
    D.extended.map f ≫ (isoAt D j).hom = (isoAt D i).hom ≫ D.topological.map f := by
  apply AddCommGrpCat.ext
  intro x
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, isoAt_hom_apply, isoAt_hom_apply]
  obtain ⟨y, rfl⟩ := (D.e i).surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
    rw [D.changeE f b v, phi_tmul, phi_tmul, D.changeT f]
    refine congrArg (D.t j) (funext fun l => ?_)
    simp only [act, Function.comp_apply, map_sum, map_mul, D.compat, Finset.sum_mul, mul_assoc]
  | add y z hy hz => simp only [map_add, hy, hz]

noncomputable def isoAll (D : Charts C r) : D.extended ≅ D.topological :=
  NatIso.ofComponents (fun i => isoAt D i) (fun f => natural D f)

theorem isoAll_tmul (D : Charts C r) (i : C) (b : D.B i) (v : Fin r → D.A i) :
    (isoAll D).hom.app i (D.e i (b ⊗ₜ[D.A i] v)) =
      D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
  show (isoAt D i).hom (D.e i (b ⊗ₜ[D.A i] v)) = _
  rw [isoAt_hom_apply]
  exact phi_tmul D i b v

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  refine ⟨Sol.part1, ?_⟩
  intro C _ r D
  refine ⟨Sol.isoAll D, ?_, ?_⟩
  · intro i b v
    exact Sol.isoAll_tmul D i b v
  · intro T _ F
    exact ⟨F.mapIso (Sol.isoAll D)⟩
