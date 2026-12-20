import OMAStatements.S_mo_501508
import Mathlib

open OMA.S_mo_501508

namespace Sol

theorem part1 : ∀ p : ℚ × ℚ × ℚ, plus p = 0 → p = 0 := by
  rintro ⟨x, y, z⟩ h
  change x ^ 2 + y ^ 2 + z ^ 2 = 0 at h
  have hx2 : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hy2 : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hz2 : z ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hx : x = 0 := by
    first
    | exact (pow_eq_zero_iff two_ne_zero).mp hx2
    | simpa using hx2
    | nlinarith
  have hy : y = 0 := by
    first
    | exact (pow_eq_zero_iff two_ne_zero).mp hy2
    | simpa using hy2
    | nlinarith
  have hz : z = 0 := by
    first
    | exact (pow_eq_zero_iff two_ne_zero).mp hz2
    | simpa using hz2
    | nlinarith
  rw [hx, hy, hz]
  rfl

theorem part2 : ∃ p : ℚ × ℚ × ℚ, p ≠ 0 ∧ minus p = 0 := by
  refine ⟨(1, 0, 1), fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.fst h
    norm_num at h1
  · show (1 : ℚ) ^ 2 + 0 ^ 2 - 1 ^ 2 = 0
    norm_num

theorem pow_five_succ (n : ℕ) : (2 : ℤ) ^ (5 ^ (n + 1)) = ((2 : ℤ) ^ (5 ^ n)) ^ 5 := by
  first
  | (rw [pow_succ, pow_mul]; done)
  | (rw [← pow_mul, ← pow_succ]; done)
  | ring

/-- `2 ^ (5 ^ n)` is a square root of `-1` modulo `5 ^ (n + 1)`. -/
theorem key (n : ℕ) : (5 : ℤ) ^ (n + 1) ∣ ((2 : ℤ) ^ (5 ^ n)) ^ 2 + 1 := by
  induction n with
  | zero =>
    first
    | norm_num
    | decide
    | exact ⟨1, by norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pow_five_succ n]
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (2 : ℤ) ^ (5 ^ n) := ⟨_, rfl⟩
    rw [← hb] at hk ⊢
    refine ⟨k * (125 * (5 ^ n * k) ^ 4 - 125 * (5 ^ n * k) ^ 3 + 50 * (5 ^ n * k) ^ 2
      - 10 * (5 ^ n * k) + 1), ?_⟩
    linear_combination (b ^ 8 + b ^ 6 * (5 ^ (n + 1) * k - 1) + b ^ 4 * (5 ^ (n + 1) * k - 1) ^ 2
      + b ^ 2 * (5 ^ (n + 1) * k - 1) ^ 3 + (5 ^ (n + 1) * k - 1) ^ 4) * hk

theorem step_dvd (n : ℕ) : (5 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (5 ^ (n + 1)) - (2 : ℤ) ^ (5 ^ n) := by
  obtain ⟨k, hk⟩ := key n
  rw [pow_five_succ n]
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (2 : ℤ) ^ (5 ^ n) := ⟨_, rfl⟩
  rw [← hb] at hk ⊢
  exact ⟨b * (b ^ 2 - 1) * k, by linear_combination (b * (b ^ 2 - 1)) * hk⟩

theorem sq_eq_neg_one {A : Type} [CommRing A] (n : ℕ) (h5 : (5 : A) ^ (n + 1) = 0) (b : ℤ)
    (hb : (5 : ℤ) ^ (n + 1) ∣ b ^ 2 + 1) : ((b : A)) ^ 2 = -1 := by
  obtain ⟨k, hk⟩ := hb
  have h := congrArg (fun z : ℤ => (z : A)) hk
  push_cast at h
  rw [h5, zero_mul] at h
  linear_combination h

theorem identities {A : Type} [CommRing A] (a : A) (ha : a ^ 2 = -1) (p : A × A × A) :
    scaleZ (-a) (scaleZ a p) = p ∧ scaleZ a (scaleZ (-a) p) = p ∧
    minus (scaleZ a p) = plus p ∧ plus (scaleZ (-a) p) = minus p := by
  obtain ⟨x, y, z⟩ := p
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (x, y, -a * (a * z)) = (x, y, z)
    rw [show -a * (a * z) = z by linear_combination (-z) * ha]
  · show (x, y, a * (-a * z)) = (x, y, z)
    rw [show a * (-a * z) = z by linear_combination (-z) * ha]
  · show x ^ 2 + y ^ 2 - (a * z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
    linear_combination (-(z ^ 2)) * ha
  · show x ^ 2 + y ^ 2 + (-a * z) ^ 2 = x ^ 2 + y ^ 2 - z ^ 2
    linear_combination (z ^ 2) * ha

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  refine ⟨Sol.part1, Sol.part2, fun n => (2 : ℤ) ^ (5 ^ n), by norm_num,
    fun n => ⟨Sol.step_dvd n, ?_⟩⟩
  intro A _ h5
  exact fun p => Sol.identities _ (Sol.sq_eq_neg_one n h5 ((2 : ℤ) ^ (5 ^ n)) (Sol.key n)) p
