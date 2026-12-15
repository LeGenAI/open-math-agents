import OMAStatements.S_mo_52323

namespace CartanCoincidences

open OMA.S_mo_52323
open CartanMatrix

lemma relabel_C_two :
    ∃ σ : Equiv.Perm (Fin 2), (C 2).submatrix σ σ = B 2 := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  decide

lemma relabel_D_three :
    ∃ σ : Equiv.Perm (Fin 3), (D 3).submatrix σ σ = A 3 := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  decide

theorem main_proof :
    B 1 = A 1 ∧ C 1 = A 1 ∧
      (∃ σ : Equiv.Perm (Fin 2), (C 2).submatrix σ σ = B 2) ∧
      (∃ σ : Equiv.Perm (Fin 3), (D 3).submatrix σ σ = A 3) ∧
      ∀ ℓ, (B ℓ).transpose = C ℓ := by
  exact ⟨B_one, C_one, relabel_C_two, relabel_D_three, B_transpose⟩

end CartanCoincidences

theorem OMA.solution : type_of% @OMA.S_mo_52323.main := CartanCoincidences.main_proof
