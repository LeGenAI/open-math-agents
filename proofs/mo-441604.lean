import OMAStatements.S_mo_441604
import Mathlib

namespace Sol
end Sol

open OMA.S_mo_441604 in
theorem OMA.solution : type_of% @OMA.S_mo_441604.main := by
  intro K _ a ha ha1 htwo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b x y z
    unfold act ab
    grind
  · intro b c d x z w
    have hw := Lean.Grind.Field.mul_inv_cancel ha1
    refine ⟨-((1 - b * b) * x + ab c d z w) * (a * a - 1)⁻¹, ?_, ?_⟩
    · unfold ab at *
      grind
    · intro r hr
      unfold ab at *
      grind
  · intro t u v ht
    have hw := Lean.Grind.Field.mul_inv_cancel ht
    constructor
    · intro h
      grind
    · intro h
      subst h
      grind
  · unfold ab
    grind
  · unfold ab
    grind
  · intro h e f h1 h2 h3
    have ia := Lean.Grind.Field.mul_inv_cancel ha
    have he : e * (a * a - 1) = 0 := by grind
    have hf : f * (a * a - 1) = 0 := by grind
    have hh : h * (1 + 1) = 0 := by grind
    refine ⟨?_, ?_, ?_⟩
    · rcases Lean.Grind.Field.of_mul_eq_zero hh with h' | h'
      · exact h'
      · exact absurd h' htwo
    · rcases Lean.Grind.Field.of_mul_eq_zero he with h' | h'
      · exact h'
      · exact absurd h' ha1
    · rcases Lean.Grind.Field.of_mul_eq_zero hf with h' | h'
      · exact h'
      · exact absurd h' ha1
  · decide
