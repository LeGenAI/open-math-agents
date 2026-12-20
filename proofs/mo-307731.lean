import OMAStatements.S_mo_307731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307731.main := by
  intro E _ _ _ _ _ _ μ _ x r
  exact MeasureTheory.Measure.addHaar_sphere μ x r
