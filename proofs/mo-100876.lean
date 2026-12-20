import OMAStatements.S_mo_100876

namespace Sol

/-- The running maximum of `f` is a monotone majorant of `f`. -/
theorem running_max (f : ℕ → ℕ) : ∃ g : ℕ → ℕ, Monotone g ∧ ∀ n, f n ≤ g n :=
  ⟨partialSups f, (partialSups f).monotone, fun n => le_partialSups f n⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  intro f
  exact Sol.running_max f
