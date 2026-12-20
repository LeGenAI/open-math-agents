import OMAStatements.S_mo_286210

theorem OMA.solution : type_of% @OMA.S_mo_286210.main := by
  intro σ R _ _ _
  exact MvPolynomial.isNoetherianRing
