import OMAStatements.S_mo_121589

theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  intro m τ
  have h : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ + 1)
      = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ
        + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  simp only [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
