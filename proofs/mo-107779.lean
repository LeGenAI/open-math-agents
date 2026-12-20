import OMAStatements.S_mo_107779

namespace Sol

theorem sawtooth_periodic : Function.Periodic (fun x : ℝ => Int.fract x - 1 / 2) 1 := by
  intro x
  simp only [Int.fract_add_one]

theorem sawtooth_bound (x : ℝ) : |Int.fract x - 1 / 2| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]
  constructor <;> linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_107779.main :=
  ⟨Sol.sawtooth_periodic, Sol.sawtooth_bound⟩
