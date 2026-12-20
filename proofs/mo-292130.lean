import OMAStatements.S_mo_292130

theorem OMA.solution : type_of% @OMA.S_mo_292130.main := by
  intro R _ _ p hp hne
  exact Ideal.IsPrime.isMaximal hp hne
