import OMAStatements.S_mo_146966

theorem OMA.solution : type_of% @OMA.S_mo_146966.main := by
  intro α f hf
  exact @Ultrafilter.exists_le α f hf
