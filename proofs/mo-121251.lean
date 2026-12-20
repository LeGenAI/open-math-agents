import OMAStatements.S_mo_121251

theorem OMA.solution : type_of% @OMA.S_mo_121251.main :=
  fun _ _ _ _ h => MeasureTheory.measure_iUnion_null_iff.mpr h
