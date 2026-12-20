import OMAStatements.S_mo_373642
import Mathlib.Tactic.Common

namespace Sol

open OMA.S_mo_373642

theorem c7 (u : List Nat) : coeff u (y7 ++ [a]) = coeff u [[7]] := by
  by_cases h1 : u = [7]
  · subst h1
    first | decide | rfl
  · by_cases h2 : u = a
    · subst h2
      first | decide | rfl
    · have h1' : ¬ ([7] = u) := fun h => h1 h.symm
      have h2' : ¬ (a = u) := fun h => h2 h.symm
      simp [coeff, y7, List.filter_cons, h1, h2, h1', h2']

theorem c13 (u : List Nat) : coeff u (y13 ++ [b]) = coeff u [[13]] := by
  by_cases h1 : u = [13]
  · subst h1
    first | decide | rfl
  · by_cases h2 : u = b
    · subst h2
      first | decide | rfl
    · have h1' : ¬ ([13] = u) := fun h => h1 h.symm
      have h2' : ¬ (b = u) := fun h => h2 h.symm
      simp [coeff, y13, List.filter_cons, h1, h2, h1', h2']

end Sol

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  refine ⟨fun u => ⟨Sol.c7 u, Sol.c13 u⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | decide | rfl
