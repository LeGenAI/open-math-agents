import OMAStatements.S_mo_290596

theorem OMA.solution : type_of% @OMA.S_mo_290596.main := by
  intro E F _ _ _ _ f x
  exact conformalAt_iff_isConformalMap_fderiv
