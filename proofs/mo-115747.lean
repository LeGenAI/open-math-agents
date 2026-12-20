import OMAStatements.S_mo_115747

theorem OMA.solution : type_of% @OMA.S_mo_115747.main :=
  fun _ _ _ _ _ hX hY h => ProbabilityTheory.IndepFun.variance_add hX hY h
