import OMAStatements.S_mo_277077

theorem OMA.solution : type_of% @OMA.S_mo_277077.main := by
  intro E F G _ _ _ _ _ _ f g f' g' x hf hg
  exact hg.comp x hf
