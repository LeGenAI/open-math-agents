import OMAStatements.S_mo_115039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  intro m hm ⟨u, hu⟩
  have e0 := congrArg (PowerSeries.coeff 0) hu
  rw [PowerSeries.coeff_expand, if_pos (dvd_zero m), Nat.zero_div,
    PowerSeries.coeff_X_pow_mul', if_neg (show ¬ m ≤ 0 by omega)] at e0
  have e1 := congrArg (PowerSeries.coeff m) hu
  rw [PowerSeries.coeff_expand, if_pos (dvd_refl m), Nat.div_self (show 0 < m by omega),
    PowerSeries.coeff_X_pow_mul', if_pos (le_refl m), Nat.sub_self, map_add,
    PowerSeries.coeff_one, if_pos rfl, e0, add_zero] at e1
  have hnd : ¬ m ∣ m + 1 := by
    intro h
    have h1 : m ∣ 1 := Nat.dvd_add_self_left.mp h
    have h2 := Nat.le_of_dvd Nat.one_pos h1
    omega
  have e2 := congrArg (PowerSeries.coeff (m + 1)) hu
  rw [PowerSeries.coeff_expand, if_neg hnd, PowerSeries.coeff_X_pow_mul',
    if_pos (show m ≤ m + 1 by omega), (show m + 1 - m = 1 by omega), map_add,
    PowerSeries.coeff_one, if_neg (show ¬ (1 : ℕ) = 0 by omega), e1, zero_add] at e2
  exact zero_ne_one e2
