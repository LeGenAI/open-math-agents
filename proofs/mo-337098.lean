import OMAStatements.S_mo_337098

namespace LeGenAI337098

open CategoryTheory OMA.S_mo_337098

theorem main_proof : ∀ {C : Type*} [Category C] {D : Type*} [Category D]
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] [W.HasLeftCalculusOfFractions],
    (∀ {A B : C} (f : A ⟶ B), IsIso (L.map f) → W f) →
    ∀ (X Y : C), Nonempty (L.obj X ≅ L.obj Y) →
      ∃ (Z : C) (a : X ⟶ Z) (b : Y ⟶ Z), W a ∧ W b := by
  rintro C _ D _ W L _ _ hsat X Y ⟨e⟩
  -- write `e.hom` as a left fraction `L f ≫ (L s)⁻¹` with `f : X ⟶ Z`, `s : Y ⟶ Z`, `W s`
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
  refine ⟨φ.Y', φ.f, φ.s, ?_, φ.hs⟩
  -- `L f = e.hom ≫ L s` is an isomorphism, so `W f` by saturation
  apply hsat
  have h1 : L.map φ.f = e.hom ≫ L.map φ.s := by
    rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s]
  rw [h1]
  infer_instance

end LeGenAI337098

theorem OMA.solution : type_of% @OMA.S_mo_337098.main := LeGenAI337098.main_proof
