import OMAStatements.S_mo_331734
import Mathlib

namespace Sol

open PowerSeries

/-- Coefficients of `(X + d)^(-(m+1))`. -/
theorem coeff_inv_pow {k : Type*} [Field k] (d : k) (hd : d ≠ 0) (m n : ℕ) :
    coeff n (((X + C d) ^ (m + 1))⁻¹ : PowerSeries k) =
      (-d⁻¹) ^ n * (d ^ (m + 1))⁻¹ * ((Nat.choose (m + n) m : ℕ) : k) := by
  have h1 : (C d * C (-d⁻¹) : PowerSeries k) = -1 := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hd, map_neg, map_one]
  have key : (C d * (1 - C (-d⁻¹) * X) : PowerSeries k) = X + C d := by
    linear_combination (-X) * h1
  have hpow : ((X + C d) ^ (m + 1) : PowerSeries k) =
      C (d ^ (m + 1)) * rescale (-d⁻¹) ((1 - X) ^ (m + 1)) := by
    simp only [map_pow, map_sub, map_one, rescale_X]
    rw [← mul_pow, key]
  have hinv : (((X + C d) ^ (m + 1))⁻¹ : PowerSeries k) =
      C ((d ^ (m + 1))⁻¹) * rescale (-d⁻¹) (mk fun j => ((Nat.choose (m + j) m : ℕ) : k)) := by
    symm
    refine (eq_inv_iff_mul_eq_one ?hc).2 ?hm
    case hc =>
      simp [hd, constantCoeff_X, constantCoeff_C]
    case hm =>
      rw [hpow]
      calc _ = C ((d ^ (m + 1))⁻¹ * d ^ (m + 1)) *
            rescale (-d⁻¹) ((mk fun j => ((Nat.choose (m + j) m : ℕ) : k)) *
              (1 - X) ^ (m + 1)) := by
            rw [map_mul, map_mul]
            ring
        _ = 1 := by
            rw [mk_add_choose_mul_one_sub_pow_eq_one, inv_mul_cancel₀ (pow_ne_zero _ hd),
              map_one, map_one, one_mul]
  rw [hinv, coeff_C_mul, coeff_rescale, coeff_mk]
  ring

theorem coeff_inv_eq_zero_iff {k : Type*} [Field k] (d : k) (hd : d ≠ 0) (m n : ℕ) :
    coeff n (((X + C d) ^ (m + 1))⁻¹ : PowerSeries k) = 0 ↔
      ((Nat.choose (m + n) m : ℕ) : k) = 0 := by
  rw [coeff_inv_pow d hd m n]
  have hu : (-d⁻¹) ^ n * (d ^ (m + 1))⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hd))) (inv_ne_zero (pow_ne_zero _ hd))
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_left hu
  · intro h
    rw [h, mul_zero]

theorem prime_dvd_choose_iff (p m n : ℕ) (hp : p.Prime) (hm : m < p) (hn : n < p) :
    p ∣ Nat.choose (m + n) m ↔ p ≤ m + n := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact (Nat.Prime.coprime_iff_not_dvd hp).1
      (hp.coprime_choose_of_lt hlt (Nat.le_add_right m n)) h
  · intro h
    exact hp.dvd_choose_add hm hn h

theorem res_two_zero {k : Type*} [Field k] (e : Fin 2 → ℕ) (P : Fin 2 → k) :
    OMA.S_mo_331734.res e P 0 = coeff (e 0 - 1) (((X + C (P 0 - P 1)) ^ e 1)⁻¹) := by
  unfold OMA.S_mo_331734.res
  rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton]

theorem res_two_one {k : Type*} [Field k] (e : Fin 2 → ℕ) (P : Fin 2 → k) :
    OMA.S_mo_331734.res e P 1 = coeff (e 1 - 1) (((X + C (P 1 - P 0)) ^ e 0)⁻¹) := by
  unfold OMA.S_mo_331734.res
  rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton]

theorem part_one {k : Type*} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p] (e : Fin 2 → ℕ)
    (he : ∀ i, 1 < e i ∧ e i < p) :
    (∃ P : Fin 2 → k, Function.Injective P ∧ ∀ j, OMA.S_mo_331734.res e P j = 0) ↔
      p + 2 ≤ e 0 + e 1 := by
  obtain ⟨a, ha⟩ : ∃ a, e 0 = a + 1 := ⟨e 0 - 1, by have := he 0; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, e 1 = b + 1 := ⟨e 1 - 1, by have := he 1; omega⟩
  have ha' : a < p := by have := he 0; omega
  have hb' : b < p := by have := he 1; omega
  have key : ∀ P : Fin 2 → k, P 0 ≠ P 1 →
      (OMA.S_mo_331734.res e P 0 = 0 ↔ p ≤ b + a) ∧
        (OMA.S_mo_331734.res e P 1 = 0 ↔ p ≤ a + b) := by
    intro P hP
    have hd : P 0 - P 1 ≠ 0 := sub_ne_zero.2 hP
    have hd' : P 1 - P 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hP)
    rw [res_two_zero, res_two_one, ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel,
      coeff_inv_eq_zero_iff _ hd, coeff_inv_eq_zero_iff _ hd', CharP.cast_eq_zero_iff k p,
      CharP.cast_eq_zero_iff k p, prime_dvd_choose_iff p b a hp hb' ha',
      prime_dvd_choose_iff p a b hp ha' hb']
    exact ⟨Iff.rfl, Iff.rfl⟩
  constructor
  · rintro ⟨P, hP, hres⟩
    have := (key P (hP.ne (by decide))).1.1 (hres 0)
    omega
  · intro h
    have h01 : (0 : k) ≠ 1 := zero_ne_one
    refine ⟨![0, 1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | rfl
          | (exfalso; exact h01 hij)
          | (exfalso; exact h01 hij.symm)
          | simp_all
    · have k2 := key ![0, 1] (by simpa using h01)
      rw [Fin.forall_fin_two]
      exact ⟨k2.1.2 (by omega), k2.2.2 (by omega)⟩

theorem coeff_one_triple {k : Type*} [Field k] (d1 d2 d3 : k) (m1 m2 m3 : ℕ)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (h : coeff 1 (((X + C d1) ^ (m1 + 1))⁻¹ *
        (((X + C d2) ^ (m2 + 1))⁻¹ * ((X + C d3) ^ (m3 + 1))⁻¹) : PowerSeries k) = 0) :
    ((m1 : k) + 1) * d2 * d3 + ((m2 : k) + 1) * d1 * d3 + ((m3 : k) + 1) * d1 * d2 = 0 := by
  have c0 : ∀ (d : k) (m : ℕ),
      constantCoeff (((X + C d) ^ (m + 1))⁻¹ : PowerSeries k) = (d ^ (m + 1))⁻¹ := by
    intro d m
    rw [constantCoeff_inv, map_pow, map_add, constantCoeff_X, constantCoeff_C, zero_add]
  have c1 : ∀ (d : k) (m : ℕ), d ≠ 0 →
      coeff 1 (((X + C d) ^ (m + 1))⁻¹ : PowerSeries k) =
        -d⁻¹ * (d ^ (m + 1))⁻¹ * ((m : k) + 1) := by
    intro d m hd
    rw [coeff_inv_pow d hd m 1, pow_one, Nat.choose_succ_self_right, Nat.cast_add_one]
  rw [coeff_one_mul, coeff_one_mul, map_mul] at h
  simp only [c0, c1 d1 m1 hd1, c1 d2 m2 hd2, c1 d3 m3 hd3] at h
  have hu : (d1 ^ (m1 + 1))⁻¹ * (d2 ^ (m2 + 1))⁻¹ * (d3 ^ (m3 + 1))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hd1)) (inv_ne_zero (pow_ne_zero _ hd2)))
      (inv_ne_zero (pow_ne_zero _ hd3))
  have hS : ((m1 : k) + 1) * d1⁻¹ + ((m2 : k) + 1) * d2⁻¹ + ((m3 : k) + 1) * d3⁻¹ = 0 := by
    have h' : ((d1 ^ (m1 + 1))⁻¹ * (d2 ^ (m2 + 1))⁻¹ * (d3 ^ (m3 + 1))⁻¹) *
        (((m1 : k) + 1) * d1⁻¹ + ((m2 : k) + 1) * d2⁻¹ + ((m3 : k) + 1) * d3⁻¹) = 0 := by
      linear_combination (-1 : k) * h
    exact (mul_eq_zero.1 h').resolve_left hu
  have e1 : d1 * d1⁻¹ = 1 := mul_inv_cancel₀ hd1
  have e2 : d2 * d2⁻¹ = 1 := mul_inv_cancel₀ hd2
  have e3 : d3 * d3⁻¹ = 1 := mul_inv_cancel₀ hd3
  linear_combination (d1 * d2 * d3) * hS - ((m1 : k) + 1) * d2 * d3 * e1
    - ((m2 : k) + 1) * d1 * d3 * e2 - ((m3 : k) + 1) * d1 * d2 * e3

theorem res_four_zero {k : Type*} [Field k] (P : Fin 4 → k) :
    OMA.S_mo_331734.res ![2, 2, 2, 4] P 0 =
      coeff 1 (((X + C (P 0 - P 1)) ^ (1 + 1))⁻¹ *
        (((X + C (P 0 - P 2)) ^ (1 + 1))⁻¹ * ((X + C (P 0 - P 3)) ^ (3 + 1))⁻¹)) := by
  unfold OMA.S_mo_331734.res
  rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
    Finset.prod_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide),
    Finset.prod_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
    Finset.prod_singleton]
  all_goals rfl

theorem res_four_two {k : Type*} [Field k] (P : Fin 4 → k) :
    OMA.S_mo_331734.res ![2, 2, 2, 4] P 2 =
      coeff 1 (((X + C (P 2 - P 0)) ^ (1 + 1))⁻¹ *
        (((X + C (P 2 - P 1)) ^ (1 + 1))⁻¹ * ((X + C (P 2 - P 3)) ^ (3 + 1))⁻¹)) := by
  unfold OMA.S_mo_331734.res
  rw [show (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide,
    Finset.prod_insert (show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide),
    Finset.prod_insert (show (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
    Finset.prod_singleton]
  all_goals rfl

theorem part_two {k : Type*} [Field k] [CharP k 5] :
    ¬ ∃ P : Fin 4 → k, Function.Injective P ∧
      ∀ j, OMA.S_mo_331734.res ![2, 2, 2, 4] P j = 0 := by
  rintro ⟨P, hP, hres⟩
  have h01 : P 0 - P 1 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
  have h02 : P 0 - P 2 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
  have h03 : P 0 - P 3 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
  have h20 : P 2 - P 0 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
  have h21 : P 2 - P 1 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
  have h23 : P 2 - P 3 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
  have r0 := hres 0
  have r2 := hres 2
  rw [res_four_zero] at r0
  rw [res_four_two] at r2
  have E0 := coeff_one_triple _ _ _ 1 1 3 h01 h02 h03 r0
  have E2 := coeff_one_triple _ _ _ 1 1 3 h20 h21 h23 r2
  have h5 : (5 : k) = 0 := by
    have h := (CharP.cast_eq_zero_iff k 5 5).2 (dvd_refl 5)
    exact_mod_cast h
  have hT : (P 2 - P 3) ^ 2 * (P 0 - P 2) = 0 := by
    linear_combination (-2 * P 1 - 2 * P 2 + 4 * P 3) * E0
      + (-P 0 + 2 * P 1 - 2 * P 2 + P 3) * E2
      - (-4 * (P 0 - P 3) ^ 2 * (P 1 - P 3) - 2 * (P 0 - P 3) ^ 2 * (P 2 - P 3)
        + (2 * P 0 - 2 * P 3) * (P 1 - P 3) * (P 2 - P 3)
        + (3 * P 0 - 3 * P 3) * (P 2 - P 3) ^ 2 + (4 * P 0 - 4 * P 3) * (P 1 - P 3) ^ 2
        - 4 * (P 1 - P 3) ^ 2 * (P 2 - P 3) + (4 * P 1 - 4 * P 3) * (P 2 - P 3) ^ 2
        - 3 * (P 2 - P 3) ^ 3) * h5
  exact mul_ne_zero (pow_ne_zero 2 h23) (sub_ne_zero.2 (hP.ne (by decide))) hT

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  refine ⟨fun e he => Sol.part_one p hp e he, fun hp5 => ?_⟩
  subst hp5
  exact ⟨by norm_num, Sol.part_two⟩
