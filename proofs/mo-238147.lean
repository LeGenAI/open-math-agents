import OMAStatements.S_mo_238147
import Mathlib

namespace Sol

/-- The coefficient is negative exactly at `-1`. -/
theorem coeff_neg_iff (g : ℕ) (x : ℤ) : OMA.S_mo_238147.coeff g x < 0 ↔ x = -1 := by
  have hp : (0 : ℤ) < (2 : ℤ) ^ (2 * g - 3) := pow_pos (by norm_num) _
  unfold OMA.S_mo_238147.coeff
  constructor
  · intro h
    have hneg : x * (x + 2) < 0 := by
      by_contra hc
      push_neg at hc
      have h0 := mul_nonneg hp.le hc
      linarith
    have h1 : -2 < x := by nlinarith
    have h2 : x < 0 := by nlinarith
    omega
  · rintro rfl
    nlinarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_238147.main := by
  intro g n hg s hs
  constructor
  · rintro ⟨d, hsum, -, -, -, hd⟩
    by_contra hall
    push_neg at hall
    have hle : ∑ i, d i ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      have h1 := (Sol.coeff_neg_iff g (d i)).mp ((hd i).mpr (hall i))
      omega
    omega
  · rintro ⟨j, hj⟩
    obtain ⟨i0, hi0⟩ := hs
    let d : Fin n → ℤ := fun i =>
      if i ∈ s then -1 else if i = j then 2 * (g : ℤ) - 2 + (s.card : ℤ) else 0
    have hds : ∀ i ∈ s, d i = -1 := fun i hi => if_pos hi
    have hdn : ∀ i, i ∉ s → d i = if i = j then 2 * (g : ℤ) - 2 + (s.card : ℤ) else 0 :=
      fun i hi => if_neg hi
    have h1 : ∑ i ∈ s, d i = ∑ i ∈ s, (-1 : ℤ) := Finset.sum_congr rfl hds
    have h2 : ∑ i ∈ sᶜ, d i =
        ∑ i ∈ sᶜ, (if i = j then 2 * (g : ℤ) - 2 + (s.card : ℤ) else 0) :=
      Finset.sum_congr rfl (fun i hi => hdn i (Finset.mem_compl.mp hi))
    have h3 : ∑ i ∈ sᶜ, (if i = j then 2 * (g : ℤ) - 2 + (s.card : ℤ) else 0) =
        2 * (g : ℤ) - 2 + (s.card : ℤ) := by
      rw [Finset.sum_ite_eq']
      exact if_pos (Finset.mem_compl.mpr hj)
    have hsum : ∑ i, d i = 2 * (g : ℤ) - 2 := by
      rw [← Finset.sum_add_sum_compl s d, h1, h2, h3, Finset.sum_const, nsmul_eq_mul]
      ring
    refine ⟨d, hsum, by rw [hsum]; ring, ⟨i0, hds i0 hi0⟩, ?_, ?_⟩
    · intro h
      have h4 := h i0
      rw [hds i0 hi0] at h4
      omega
    · intro i
      rw [Sol.coeff_neg_iff]
      constructor
      · intro hi
        by_contra hni
        rw [hdn i hni] at hi
        split_ifs at hi with hij <;> omega
      · intro hi
        exact hds i hi
