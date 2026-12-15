import OMAStatements.S_mo_497319

namespace CardinalEquationProof

open OMA.S_mo_497319
open Cardinal

theorem doubling_iff (a : Cardinal.{0}) :
    a + a = a ↔ a = 0 ∨ ℵ₀ ≤ a := by
  constructor
  · intro h
    rcases lt_or_ge a ℵ₀ with ha | ha
    · left
      exact Cardinal.eq_of_add_eq_add_right (h.trans (zero_add a).symm) ha
    · exact Or.inr ha
  · rintro (rfl | ha)
    · exact zero_add 0
    · exact Cardinal.add_eq_self ha

theorem finite_power_cases {a : Cardinal.{0}} (ha : a < ℵ₀)
    (h : (2 : Cardinal.{0}) ^ a = a ^ a) : a = 0 ∨ a = 2 := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp ha
  by_cases hn : n = 0
  · left
    rw [hn, Nat.cast_zero]
  · right
    simp only [Cardinal.power_natCast] at h
    have hp : n ^ n = (2 : ℕ) ^ n := by
      apply Nat.cast_injective (R := Cardinal.{0})
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_two]
      exact h.symm
    have hn₂ : n = 2 := Nat.pow_left_injective hn hp
    rw [hn₂, Nat.cast_two]

theorem power_iff (a : Cardinal.{0}) :
    (2 : Cardinal.{0}) ^ a = a ^ a ↔ a = 0 ∨ a = 2 ∨ ℵ₀ ≤ a := by
  constructor
  · intro h
    rcases lt_or_ge a ℵ₀ with ha | ha
    · rcases finite_power_cases ha h with hz | ht
      · exact Or.inl hz
      · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ha)
  · rintro (rfl | rfl | ha)
    · simp only [Cardinal.power_zero]
    · rfl
    · exact (Cardinal.power_self_eq ha).symm

theorem main_proof :
    ∀ a : Cardinal.{0},
      (a + a = a ↔ a = 0 ∨ ℵ₀ ≤ a) ∧
      ((2 : Cardinal.{0}) ^ a = a ^ a ↔ a = 0 ∨ a = 2 ∨ ℵ₀ ≤ a) := by
  intro a
  exact ⟨doubling_iff a, power_iff a⟩

end CardinalEquationProof

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := CardinalEquationProof.main_proof
