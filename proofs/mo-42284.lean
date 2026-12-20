import OMAStatements.S_mo_42284
import Mathlib

namespace Sol
end Sol

open OMA.S_mo_42284 in
theorem OMA.solution : type_of% @OMA.S_mo_42284.main := by
  intro R k _ _ _ _ _ r σ hinv hr hex
  obtain ⟨x, hx⟩ := hex
  obtain ⟨u, hu_def⟩ : ∃ u : R, u = x - σ x := ⟨_, rfl⟩
  have hσu : σ u = -u := by
    rw [hu_def, map_sub, hinv]
    ring
  have hu0 : u ≠ 0 := by
    intro h
    apply hx
    rw [hu_def, sub_eq_zero] at h
    exact h.symm
  have hru : r u = 0 := by
    rw [hu_def, map_sub, hr, sub_self]
  refine ⟨u, hu0, hru, pow_ne_zero 2 (mul_ne_zero two_ne_zero hu0), ?_, ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ ?_ <;>
      simp only [F, map_add, map_mul, hinv, hσu] <;> ring
  · intro p
    dsimp only
    refine Prod.ext ?_ ?_ <;>
      simp only [F, T, map_add, map_mul, map_ofNat, hσu] <;> ring
  · refine ⟨(1, 0), (1, u), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [red]
    · simp [red, hru]
    · intro h
      exact hu0 (by simpa [F] using congrArg Prod.fst h)
    · intro h
      exact hu0 (by simpa [F, hσu] using congrArg Prod.snd h)
    · simp [F, proportional]
    · simp [F, proportional, hσu]
    · simp [red]
    · simp [red]
    · simp [red, proportional]
