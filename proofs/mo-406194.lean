import OMAStatements.S_mo_406194
import Mathlib

open CategoryTheory

namespace Sol

/-- A surjection onto a projective `ℤ`-module splits; the module structures are taken from
the data, not from instance search. -/
theorem lift_split {M N : Type} [AddCommGroup M] [AddCommGroup N] {iM : Module ℤ M}
    {iN : Module ℤ N} (hN : Module.Projective ℤ N) (f : M →ₗ[ℤ] N)
    (hf : Function.Surjective f) : ∃ σ : N →ₗ[ℤ] M, ∀ y, f (σ y) = y := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨h, fun y => LinearMap.congr_fun hh y⟩

/-- The general statement, for any homotopy equivalence of chain complexes of abelian groups. -/
theorem rep_of_fund {C D : OMA.S_mo_406194.Chains} (e : HomotopyEquiv C D) (n : ℕ)
    (hp : OMA.S_mo_406194.HasProjectiveImage (C.d n (n-1)).hom) (z : C.X n)
    (hz : OMA.S_mo_406194.Fundamental C n z) : OMA.S_mo_406194.Representatives e n z := by
  obtain ⟨hz0, hzu⟩ := hz
  -- the differential kills `z` in every degree
  have hd0 : ∀ j, C.d n j z = 0 := by
    intro j
    by_cases hj : (ComplexShape.down ℕ).Rel n j
    · have hj' : j = n - 1 := by
        have h' : j + 1 = n := hj
        omega
      subst hj'
      exact hz0
    · rw [C.shape n j hj]
      first
        | rfl
        | simp
  -- `d ∘ d = 0`
  have hdd : ∀ y : C.X (n+1), C.d n (n-1) (C.d (n+1) n y) = 0 := by
    intro y
    have h : (C.d (n+1) n ≫ C.d n (n-1)) y = 0 := by
      rw [HomologicalComplex.d_comp_d]
      first
        | rfl
        | simp
    rw [ModuleCat.comp_apply] at h
    exact h
  -- `e.inv` is a chain map
  have hinvc : ∀ t : D.X (n+1), e.inv.f n (D.d (n+1) n t) = C.d (n+1) n (e.inv.f (n+1) t) := by
    intro t
    have h : (e.inv.f (n+1) ≫ C.d (n+1) n) t = (D.d (n+1) n ≫ e.inv.f n) t := by
      rw [HomologicalComplex.Hom.comm]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    exact h.symm
  -- `e.hom z` is a cycle
  have hb0 : D.d n (n-1) (e.hom.f n z) = 0 := by
    have h : (e.hom.f n ≫ D.d n (n-1)) z = (C.d n (n-1) ≫ e.hom.f (n-1)) z := by
      rw [HomologicalComplex.Hom.comm]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hz0, map_zero] at h
    exact h
  -- the homotopy `e.inv ∘ e.hom ≃ id` at the cycle `z`
  have key : e.inv.f n (e.hom.f n z) =
      z + C.d (n+1) n (e.homotopyHomInvId.hom n (n+1) z) := by
    have hh := e.homotopyHomInvId.comm n
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)] at hh
    have h2 : ((e.hom ≫ e.inv).f n) z = (dNext n e.homotopyHomInvId.hom +
        e.homotopyHomInvId.hom n (n+1) ≫ C.d (n+1) n + HomologicalComplex.Hom.f (𝟙 C) n) z := by
      rw [hh]
    have h3 : (dNext n e.homotopyHomInvId.hom) z = 0 := by
      show (C.d n ((ComplexShape.down ℕ).next n) ≫
        e.homotopyHomInvId.hom ((ComplexShape.down ℕ).next n) n) z = 0
      rw [ModuleCat.comp_apply, hd0, map_zero]
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h2
    rw [h2]
    simp only [ModuleCat.hom_add, LinearMap.add_apply]
    rw [h3, ModuleCat.comp_apply, HomologicalComplex.id_f, ModuleCat.id_apply]
    abel
  -- a splitting of the boundary map onto its image
  obtain ⟨σ, hσ⟩ := lift_split (M := C.X n) (N := LinearMap.range (C.d n (n-1)).hom) hp
    (C.d n (n-1)).hom.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  have hσ' : ∀ y, C.d n (n-1) (σ y) = y.val := fun y => congrArg Subtype.val (hσ y)
  -- corrected representatives are cycles
  have hcyc : ∀ x : D.X n,
      C.d n (n-1) (e.inv.f n x - σ ((C.d n (n-1)).hom.rangeRestrict (e.inv.f n x))) = 0 := by
    intro x
    rw [map_sub, hσ', sub_eq_zero]
    rfl
  choose wf hwf using fun x => (hzu _ (hcyc x)).exists
  have hw0 : wf 0 = 0 := by
    apply (hzu _ (hcyc 0)).unique (hwf 0)
    refine ⟨0, ?_⟩
    simp
  have hwadd : ∀ x1 x2, wf (x1 + x2) = wf x1 + wf x2 := by
    intro x1 x2
    obtain ⟨y1, h1⟩ := hwf x1
    obtain ⟨y2, h2⟩ := hwf x2
    apply (hzu _ (hcyc (x1 + x2))).unique (hwf (x1 + x2))
    refine ⟨y1 + y2, ?_⟩
    simp only [map_add, add_smul, add_zsmul]
    rw [show ∀ a b c d : C.X n, a + b - (c + d) = (a - c) + (b - d) from
      fun a b c d => by abel, h1, h2]
    abel
  have hwd : ∀ t : D.X (n+1), wf (D.d (n+1) n t) = 0 := by
    intro t
    apply (hzu _ (hcyc (D.d (n+1) n t))).unique (hwf (D.d (n+1) n t))
    refine ⟨e.inv.f (n+1) t, ?_⟩
    have hr : (C.d n (n-1)).hom.rangeRestrict (C.d (n+1) n (e.inv.f (n+1) t)) = 0 :=
      Subtype.ext (hdd _)
    rw [hinvc t, hr, map_zero, sub_zero]
    simp
  have hwb : wf (e.hom.f n z) = 1 := by
    apply (hzu _ (hcyc (e.hom.f n z))).unique (hwf (e.hom.f n z))
    refine ⟨e.homotopyHomInvId.hom n (n+1) z, ?_⟩
    have hr : (C.d n (n-1)).hom.rangeRestrict (e.inv.f n (e.hom.f n z)) = 0 := by
      apply Subtype.ext
      show C.d n (n-1) (e.inv.f n (e.hom.f n z)) = 0
      rw [key, map_add, hz0, hdd, add_zero]
    rw [hr, map_zero, sub_zero, key]
    simp
  unfold OMA.S_mo_406194.Representatives
  intro b
  refine ⟨hb0, ⟨e.homotopyHomInvId.hom n (n+1) z, key⟩, σ.toAddMonoidHom,
    { toFun := wf, map_zero' := hw0, map_add' := hwadd }, ?_, ?_, ?_, ?_⟩
  · intro y
    exact hσ' y
  · intro x
    exact hwf x
  · intro t
    exact hwd t
  · exact hwb

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_406194.main := by
  intro G _ P n hp z hz
  exact Sol.rep_of_fund (OMA.S_mo_406194.compareBar P) n hp z hz
