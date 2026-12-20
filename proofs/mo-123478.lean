import OMAStatements.S_mo_123478

theorem OMA.solution : type_of% @OMA.S_mo_123478.main :=
  fun _ _ _ s =>
    ⟨s.finite_toSet.isCompact_convexHull ℝ, s.finite_toSet.isClosed_convexHull ℝ⟩
