import OMAStatements.S_mo_252077

namespace PseudoInverseProof

open OMA.S_mo_252077 Filter Topology

/-- The family `diag(z, 0)`. -/
def Amat (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![z, 0; 0, 0]

/-- Its Moore-Penrose inverse `diag(z⁻¹, 0)` (with `0⁻¹ = 0`). -/
noncomputable def Xmat (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![z⁻¹, 0; 0, 0]

theorem mul_inv_mul_self' (z : ℝ) : z * z⁻¹ * z = z := by
  by_cases h : z = 0
  · simp [h]
  · field_simp

theorem inv_mul_inv_self' (z : ℝ) : z⁻¹ * z * z⁻¹ = z⁻¹ := by
  by_cases h : z = 0
  · simp [h]
  · field_simp

theorem isMoorePenrose_Xmat (z : ℝ) : IsMoorePenrose (Amat z) (Xmat z) := by
  have h1 := mul_inv_mul_self' z
  have h2 := inv_mul_inv_self' z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Amat, Xmat, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

theorem entry_eq (B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ) (hz : z ≠ 0)
    (h : Amat z * B * Amat z = Amat z) : B 0 0 = z⁻¹ := by
  have h00 := congrFun (congrFun h 0) 0
  simp [Amat, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hm : z * B 0 0 = 1 := by
    simpa [hz, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h00
  exact eq_inv_of_mul_eq_one_right hm

theorem main_proof : ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Continuous A ∧
    (∀ z, ∃ X, IsMoorePenrose (A z) X) ∧
    ∀ B : ℝ → Matrix (Fin 2) (Fin 2) ℝ, (∀ z, IsMoorePenrose (A z) (B z)) →
      ¬ ContinuousAt B 0 := by
  refine ⟨Amat, ?_, fun z => ⟨Xmat z, isMoorePenrose_Xmat z⟩, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Amat] <;> fun_prop
  · intro B hB hc
    have h1 : Tendsto (fun z => B z 0 0) (𝓝[>] 0) (𝓝 (B 0 0 0)) :=
      ((continuous_id.matrix_elem 0 0).continuousAt.comp hc).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => B z 0 0) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (entry_eq (B z) z (ne_of_gt hz) (hB z).1).symm
    exact not_tendsto_atTop_of_tendsto_nhds h1 h2

end PseudoInverseProof

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := PseudoInverseProof.main_proof
