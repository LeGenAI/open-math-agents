import OMAStatements.S_mo_362117

open Polynomial OMA.S_mo_362117 in
theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  have hd : ∀ w : ℂ, deriv cover w = 2 * w := by
    intro w
    show deriv (fun x : ℂ => x ^ 2) w = 2 * w
    rw [deriv_pow_field]
    norm_num
  have hbranch : ∀ z : ℂ, branch z ↔ z = 0 := by
    intro z
    constructor
    · rintro ⟨w, hw, hdw⟩
      rw [hd] at hdw
      have hw0 : w = 0 := by
        rcases mul_eq_zero.1 hdw with h | h
        · norm_num at h
        · exact h
      rw [← hw, hw0]
      show (0 : ℂ) ^ 2 = 0
      norm_num
    · intro hz
      refine ⟨0, ?_, ?_⟩
      · rw [hz]
        show (0 : ℂ) ^ 2 = 0
        norm_num
      · rw [hd, mul_zero]
  have hsq : ∀ z : ℂ, ∃ w : ℂ, cover w = z := by
    intro z
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
    exact ⟨w, hw⟩
  refine ⟨?_, hbranch, ?_, ?_⟩
  · intro w t
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      exact mul_div_cancel_left₀ w hw
    · intro w
      simp only [gen, constantTerm, cover]
      ring
    · intro A B hAB
      have hB : ∀ w, B.eval (cover w) = 0 := by
        intro w
        have h1 := hAB w
        have h2 := hAB (-w)
        have hc : cover (-w) = cover w := by
          show (-w) ^ 2 = w ^ 2
          ring
        simp only [gen] at h1 h2
        rw [hc] at h2
        linear_combination (h1 + h2) / 2
      have hB0 : B = 0 := Polynomial.funext (fun z => by
        obtain ⟨w, rfl⟩ := hsq z
        rw [hB w, eval_zero])
      have hAr : A * r * X = 0 := Polynomial.funext (fun z => by
        obtain ⟨w, rfl⟩ := hsq z
        have h1 := hAB w
        rw [hB w, add_zero] at h1
        simp only [gen] at h1
        have hcw : cover w = w ^ 2 := rfl
        simp only [eval_mul, eval_X, eval_zero]
        linear_combination w * h1 + (A.eval (cover w) * r.eval (cover w)) * hcw)
      have hA0 : A = 0 := by
        rcases mul_eq_zero.1 hAr with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · exact h'
          · exact absurd h' hr
        · exact absurd h X_ne_zero
      exact ⟨hA0, hB0⟩
    · intro z
      rw [hbranch z]
      have hdz : disc r z = 4 * (z * r.eval z ^ 2) := by
        simp only [disc, constantTerm]
        ring
      rw [hdz]
      constructor
      · intro h
        have h' : z * r.eval z ^ 2 = 0 := by
          rcases mul_eq_zero.1 h with h | h
          · norm_num at h
          · exact h
        rcases mul_eq_zero.1 h' with h | h
        · exact Or.inl h
        · exact Or.inr ((pow_eq_zero_iff two_ne_zero).1 h)
      · rintro (h | h) <;> simp [h]
  · refine ⟨?_, ?_, ?_⟩
    · simpa using X_sub_C_ne_zero (1 : ℂ)
    · simp [disc, constantTerm]
    · rw [hbranch]
      exact one_ne_zero
