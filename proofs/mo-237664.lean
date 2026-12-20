import OMAStatements.S_mo_237664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237664.main := by
  intro X _ _ s hs
  exact hs.isClosed
