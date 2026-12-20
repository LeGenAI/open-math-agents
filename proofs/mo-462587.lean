import OMAStatements.S_mo_462587
import Mathlib

namespace Sol

open OMA.S_mo_462587

theorem t_mem : t ∈ nonZeroDivisors R := by
  unfold t x y
  exact mul_mem MvPowerSeries.X_mem_nonzeroDivisors MvPowerSeries.X_mem_nonzeroDivisors

theorem t_ne_zero : t ≠ 0 := nonZeroDivisors.ne_zero t_mem

theorem part1 (f : R) : t ^ 2 ∣ t * f ↔ t ∣ f := by
  letI : IsDomain R := NoZeroDivisors.to_isDomain _
  rw [pow_two]
  exact mul_dvd_mul_iff_left t_ne_zero

theorem part2 (a b : R) (ha : t ∣ a - x) (hb : t ∣ b - y) : ¬ t ^ 2 ∣ a * b := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have ha' : a = x + t * p := by rw [← hp]; ring
  have hb' : b = y + t * q := by rw [← hq]; ring
  have hab : a * b = t * (1 + x * q + y * p + t * p * q) := by
    rw [ha', hb']
    unfold t
    ring
  rw [hab, part1]
  rintro ⟨g, hg⟩
  have h := congrArg (fun z : R => MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ) z) hg
  simp [t, x, y] at h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  refine ⟨Sol.part1, Sol.part2, ?_, ?_⟩
  · intro A _ e he n hn
    exact pow_eq_zero_of_le hn he
  · intro A L _ r u hu label special hlabel n m hn hm
    rw [hlabel, hlabel, map_pow, map_pow, hu, zero_pow hn.ne', zero_pow hm.ne']
