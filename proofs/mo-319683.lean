import OMAStatements.S_mo_319683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319683.main := by
  intro E _ _ e x
  exact e.norm_map x
