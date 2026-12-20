import OMAStatements.S_mo_313338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313338.main := by
  intro α _ μ E _ _
  exact MeasureTheory.Lp.instCompleteSpace
