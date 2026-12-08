import OMAStatements.S_mo_466405

namespace KaplanYorkeProof

open OMA.S_mo_466405

theorem ky_eq {n : ℕ} (L : Fin n → ℝ) (hL : 0 < ∑ i, L i) : ky L = (n : ℝ) := by
  have hone : ∀ i : Fin n, min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) = 1 := by
    intro i
    have : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hmem : (n : ℝ) ∈ {d : ℝ | d ∈ Set.Icc 0 (n : ℝ) ∧
      0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * L i} := by
    refine ⟨⟨Nat.cast_nonneg n, le_rfl⟩, ?_⟩
    simp only [hone, one_mul]
    exact hL.le
  unfold ky
  apply le_antisymm
  · refine csSup_le ⟨_, hmem⟩ ?_
    intro d hd
    exact hd.1.2
  · exact le_csSup ⟨(n : ℝ), fun d hd => hd.1.2⟩ hmem

theorem main_proof : (∀ {n : ℕ} (L : Fin n → ℝ), 0 < ∑ i, L i → ky L = (n : ℝ)) ∧
    (∀ L : Fin 1 → ℝ, 0 < L 0 → ky L = 1) := by
  refine ⟨fun L hL => ky_eq L hL, fun L hL => ?_⟩
  have h := ky_eq L (by simpa using hL)
  simpa using h

end KaplanYorkeProof

theorem OMA.solution : type_of% @OMA.S_mo_466405.main := KaplanYorkeProof.main_proof
