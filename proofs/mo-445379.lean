import OMAStatements.S_mo_445379
import Mathlib

namespace Sol
open OMA.S_mo_445379

/-- The test form `dx₁ ∧ dx₂ − dy₁ ∧ dy₂` in the coframe `(x, y, z, w)`. -/
noncomputable def beta : Form := ⟨0, 1, 0, 0, -1, 0⟩

theorem value_beta (c : Patch) (p : c.U) : value beta (c.u p) (c.v p) = 0 := by
  rw [c.cr p]
  simp only [value, beta]
  ring

theorem period_beta (l : List Patch) : period beta l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hz : (fun p => value beta (c.u p) (c.v p)) = fun _ => (0 : ℝ) := by
      funext p
      exact value_beta c p
    show c.integral (fun p => value beta (c.u p) (c.v p)) + period beta l = 0
    rw [hz, c.zero, ih, add_zero]

theorem cup_beta : cup alpha beta = 1 := by
  simp only [cup, alpha, beta]
  ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_445379.main := by
  intro l h
  have h1 := h Sol.beta
  rw [Sol.cup_beta, Sol.period_beta] at h1
  exact one_ne_zero h1
