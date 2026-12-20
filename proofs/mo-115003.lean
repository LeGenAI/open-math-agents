import OMAStatements.S_mo_115003

namespace Sol

theorem geometric_bound (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r)
    (h : ∀ n, |a (n + 1)| ≤ r * |a n|) (n : ℕ) : |a n| ≤ r ^ n * |a 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc |a (n + 1)| ≤ r * |a n| := h n
      _ ≤ r * (r ^ n * |a 0|) := mul_le_mul_of_nonneg_left ih hr0
      _ = r ^ (n + 1) * |a 0| := by ring

theorem geometric_tendsto (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, |a (n + 1)| ≤ r * |a n|) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ => r ^ n * |a 0|) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |a 0|
    rw [zero_mul] at this
    exact this
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  exact geometric_bound a r hr0 h n

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_115003.main :=
  fun a r hr0 hr1 h => ⟨Sol.geometric_bound a r hr0 h, Sol.geometric_tendsto a r hr0 hr1 h⟩
