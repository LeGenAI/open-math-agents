import OMAStatements.S_mo_500209
import Mathlib

namespace Sol

/-- A natural number strictly between two consecutive squares is not a square. -/
theorem not_sq (n k : ℕ) (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r k with h | h
  · have := Nat.mul_le_mul h h
    omega
  · have h' : k + 1 ≤ r := h
    have := Nat.mul_le_mul h' h'
    omega

/-- If `c` is not a rational square and `x * x = c * (y * y)`, then `y = 0`. -/
theorem nsq (c : ℚ) (hc : ¬ IsSquare c) (x y : ℚ) (h : x * x = c * (y * y)) : y = 0 := by
  by_contra hy
  apply hc
  refine ⟨x / y, ?_⟩
  rw [div_mul_div_comm, h, mul_div_cancel_right₀ _ (mul_ne_zero hy hy)]

theorem not_sq_two : ¬ IsSquare (2 : ℚ) := by
  exact_mod_cast not_sq 2 1 (by norm_num) (by norm_num)

theorem not_sq_three : ¬ IsSquare (3 : ℚ) := by
  exact_mod_cast not_sq 3 1 (by norm_num) (by norm_num)

theorem not_sq_six : ¬ IsSquare (6 : ℚ) := by
  exact_mod_cast not_sq 6 2 (by norm_num) (by norm_num)

/-- An integral ternary quadratic form that is nonnegative on all integer points
has nonnegative determinant `a * b - m ^ 2 - n ^ 2`. -/
theorem psd (a b m n : ℤ)
    (h : ∀ x y z : ℤ, 0 ≤ a * (x * x + y * y) + b * z * z - 2 * z * (m * x + n * y)) :
    m * m + n * n ≤ a * b := by
  have ha := h 1 0 0
  have hb := h 0 0 1
  have h1 := h m n a
  have h2 := h (m * (b + 1)) (n * (b + 1)) 1
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  rcases lt_or_eq_of_le ha0 with ha' | ha'
  · by_contra hc
    push_neg at hc
    nlinarith [mul_pos ha' (sub_pos.mpr hc)]
  · subst ha'
    by_contra hc
    push_neg at hc
    have hS : 1 ≤ m * m + n * n := by linarith
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hS)]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_500209.Test]
    exact ⟨0, 1, by norm_num, by norm_num⟩
  · intro p q h
    simp only [OMA.S_mo_500209.Test] at h
    rcases h with ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩
    · exact ⟨Sol.nsq 3 Sol.not_sq_three (3 * s) p (by linear_combination h2),
        Sol.nsq 3 Sol.not_sq_three r q (by linear_combination h1)⟩
    · exact ⟨Sol.nsq 2 Sol.not_sq_two s p (by linear_combination h2),
        Sol.nsq 2 Sol.not_sq_two r q (by linear_combination h1)⟩
    · exact ⟨Sol.nsq 6 Sol.not_sq_six (3 * s) p (by linear_combination h2),
        Sol.nsq 6 Sol.not_sq_six r q (by linear_combination h1)⟩
  · intro a b m n D hD
    have h : ∀ x y z : ℤ, 0 ≤ a * (x * x + y * y) + b * z * z - 2 * z * (m * x + n * y) := by
      intro x y z
      have e := hD x y z
      have h0 : (0 : ℤ) ≤ (D x y z : ℤ) := by positivity
      simp only [OMA.S_mo_500209.degree] at e
      linarith
    have := Sol.psd a b m n h
    linarith
