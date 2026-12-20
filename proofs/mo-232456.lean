import OMAStatements.S_mo_232456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232456.main := by
  intro f hf
  exact hf.ae_differentiableAt
