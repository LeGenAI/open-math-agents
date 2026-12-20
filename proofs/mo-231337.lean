import OMAStatements.S_mo_231337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231337.main := by
  intro F E _ _ _ p _
  exact Polynomial.Gal.galActionHom_injective p E
