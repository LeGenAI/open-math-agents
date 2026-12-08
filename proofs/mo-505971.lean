import OMAStatements.S_mo_505971

namespace LeGenAI505971

open OMA.S_mo_505971 Matrix

/-- `K = [[0, -1], [1, 0]]` as an element of `SL(2, ℤ)`. -/
def K : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩

theorem coe_K : ((K : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![0, -1; 1, 0] := rfl

/-- In `SL(2, ℤ)` the transpose of `A` is the conjugate `K A⁻¹ K⁻¹`. -/
theorem transpose_eq (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((K * A⁻¹ * K⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).transpose := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, coe_K,
    Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem main_proof : ∀ S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ),
    ((∀ A ∈ S, A⁻¹ ∈ S) ∧ (∀ A ∈ S, ∃ B ∈ S, (B : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ).transpose) ∧
      (∀ A ∈ S, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g * A * g⁻¹ ∈ S)) ↔
    ((∀ A ∈ S, A⁻¹ ∈ S) ∧ (∀ A ∈ S, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g * A * g⁻¹ ∈ S)) := by
  intro S
  constructor
  · rintro ⟨hinv, -, hconj⟩
    exact ⟨hinv, hconj⟩
  · rintro ⟨hinv, hconj⟩
    exact ⟨hinv, fun A hA => ⟨K * A⁻¹ * K⁻¹, hconj _ (hinv A hA) K, transpose_eq A⟩, hconj⟩

end LeGenAI505971

theorem OMA.solution : type_of% @OMA.S_mo_505971.main := LeGenAI505971.main_proof
