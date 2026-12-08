import OMAStatements.S_mo_498332

namespace LeGenAI498332

open CategoryTheory OMA.S_mo_498332

/-- If `R` is fully faithful, the counit is an isomorphism, so in a skeletal `D` it is an equality. -/
theorem counit_obj_eq {C D : Type} [Category.{0} C] [Category.{0} D] (hD : Skeletal D)
    {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) [R.Full] [R.Faithful] (Y : D) :
    L.obj (R.obj Y) = Y :=
  hD (Nonempty.intro (asIso (h.counit.app Y)))

/-- If `L` is fully faithful, the unit is an isomorphism, so in a skeletal `C` it is an equality. -/
theorem unit_obj_eq {C D : Type} [Category.{0} C] [Category.{0} D] (hC : Skeletal C)
    {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) [L.Full] [L.Faithful] (X : C) :
    R.obj (L.obj X) = X :=
  (hC (Nonempty.intro (asIso (h.unit.app X)))).symm

theorem main_proof : ∀ (C D : Type) [Category.{0} C] [Category.{0} D],
    Skeletal C → Skeletal D → ∀ (L : C ⥤ D) (R : D ⥤ C), Nonempty (L ⊣ R) → Functor.Full R → Functor.Faithful R →
      ((∀ Y : D, L.obj (R.obj Y) = Y) ∧ (∀ a b : D, R.obj a = R.obj b → a = b) ∧
        (∀ X : C, L.obj (R.obj (L.obj X)) = L.obj X) ∧
        (∀ Y : D, R.obj (L.obj (R.obj Y)) = R.obj Y)) ∧
      (Functor.Full L → Functor.Faithful L → ∀ X : C, R.obj (L.obj X) = X) := by
  intro C D _ _ hC hD L R hadj hRfull hRfaith
  obtain ⟨h⟩ := hadj
  haveI := hRfull
  haveI := hRfaith
  have e : ∀ Y : D, L.obj (R.obj Y) = Y := counit_obj_eq hD h
  refine ⟨⟨e, ?_, fun X => e (L.obj X), fun Y => congrArg R.obj (e Y)⟩, ?_⟩
  · intro a b hab
    calc a = L.obj (R.obj a) := (e a).symm
      _ = L.obj (R.obj b) := by rw [hab]
      _ = b := e b
  · intro hLfull hLfaith X
    haveI := hLfull
    haveI := hLfaith
    exact unit_obj_eq hC h X

end LeGenAI498332

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := LeGenAI498332.main_proof
