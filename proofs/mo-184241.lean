import OMAStatements.S_mo_184241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184241.main := by
  intro E X _ _ f hf
  exact ⟨hf.continuous, hf.isOpenMap⟩
