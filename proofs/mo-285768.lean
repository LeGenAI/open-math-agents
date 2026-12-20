import OMAStatements.S_mo_285768

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ hf
  refine ⟨?_, ?_⟩
  · haveI : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
    exact ⟨⟩
  · intro hX
    exact Function.Surjective.connectedSpace hf.surj f.continuous
