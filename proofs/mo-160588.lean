import OMAStatements.S_mo_160588

theorem OMA.solution : type_of% @OMA.S_mo_160588.main := by
  intro E F G _ _ _ _ _ _ B x y
  exact (B x).le_of_opNorm_le (B.le_opNorm x) y
