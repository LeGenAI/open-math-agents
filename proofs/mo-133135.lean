import OMAStatements.S_mo_133135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  intro X A B C a b c d t hsurj hbil h2 hd
  have hA : ∀ x, A x = 0 := by
    intro x0
    by_contra hx0
    have hB : ∀ y, B y = 0 := by
      intro y
      have h00 := (hbil x0 x0).1
      have hB0 : B x0 = 0 := by
        have hm : A x0 * B x0 = 0 := by linarith
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h hx0
        · exact h
      have hy := (hbil x0 y).1
      rw [hB0, mul_zero, add_zero] at hy
      rcases mul_eq_zero.mp hy with h | h
      · exact absurd h hx0
      · exact h
    have hC : ∀ y, C y = 0 := by
      intro y
      have h00 := (hbil x0 x0).2
      have hC0 : C x0 = 0 := by
        have hm : A x0 * C x0 = 0 := by linarith
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h hx0
        · exact h
      have hy := (hbil x0 y).2
      rw [hC0, mul_zero, add_zero] at hy
      rcases mul_eq_zero.mp hy with h | h
      · exact absurd h hx0
      · exact h
    obtain ⟨n, x, -, h1, h1'⟩ := hsurj 0 1 0
    obtain ⟨m, y, -, -, h3⟩ := hsurj 0 0 1
    rw [hB x, add_zero] at h1
    rw [hC x, add_zero] at h1'
    rw [hC y, add_zero] at h3
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h1
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h1' with h | h
      · exact absurd h hn
      · exact h
    rw [hc, mul_zero] at h3
    exact absurd h3 (by norm_num)
  have ha : a = 1 ∨ a = -1 := by
    obtain ⟨n, x, h1, -, -⟩ := hsurj 1 0 0
    rw [hA x, add_zero, mul_comm] at h1
    exact Int.eq_one_or_neg_one_of_mul_eq_one h1
  refine ⟨hA, ha, ?_⟩
  rcases ha with rfl | rfl <;> omega
