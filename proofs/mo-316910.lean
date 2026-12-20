import OMAStatements.S_mo_316910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316910.main := by
  intro k G _ _ V g h
  exact FDRep.char_conj V g h
