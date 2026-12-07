import Length37
import StatementPR

/-!
Compatibility with Left to Solve statement PR #217913, Git blob
53ca517486a5e633ada8016deeb654a98b8f1c0d. Compile that statement as
StatementPR.olean. The proof uses only its definitions.
-/
namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors
open scoped BigOperators

private def translate : Pauli → LeGenAI.SymmetricThreeErrors.Pauli
  | .one => .id
  | .x => .X
  | .y => .Y
  | .z => .Z

theorem legenai_length37 : admissible 37 := by
  obtain ⟨c, ho, hs, h⟩ := LeGenAI.SymmetricThreeErrors.Witness.exists_length37
  refine ⟨c, ho, hs, ?_⟩
  intro p hp
  have hne (a : Pauli) : translate a ≠ .id ↔ a ≠ .one := by cases a <;> decide
  have hw : LeGenAI.SymmetricThreeErrors.weight (translate ∘ p) ≤ 6 := by
    simpa [LeGenAI.SymmetricThreeErrors.weight_eq_support, Function.comp_def, hne] using hp
  obtain ⟨z, hz⟩ := h (translate ∘ p) hw
  refine ⟨z, fun a b => ?_⟩
  have hbit (d : Pauli) (k : Bool) :
      (onBit d k).1 = LeGenAI.SymmetricThreeErrors.outBit (translate d) k := by
    cases d <;> cases k <;> rfl
  have hphase (d : Pauli) (k : Bool) :
      (onBit d k).2 = LeGenAI.SymmetricThreeErrors.phase (translate d) k := by
    cases d <;> cases k <;> rfl
  simpa only [element, LeGenAI.SymmetricThreeErrors.entry, Function.comp_apply,
    hbit, hphase] using hz a b

/-- The remaining obligation in the precise statement proposed in PR #217913. -/
theorem legenai_remaining_lower_bound :
    IsLeast {n : ℕ | admissible n} 37 ↔ ∀ n < 37, ¬ admissible n := by
  constructor
  · intro h n hn hc
    exact (Nat.not_le_of_lt hn) (h.2 hc)
  · intro h
    exact ⟨legenai_length37, fun n hn => Nat.le_of_not_gt (fun hlt => h n hlt hn)⟩

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
