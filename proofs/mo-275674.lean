import OMAStatements.S_mo_275674
import Mathlib

namespace Sol

theorem one_of_mul (P Q : ℤ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : P * Q = 1) : P = 1 := by
  have hP1 : 1 ≤ P := by
    by_contra hc
    have h0 : P = 0 := by omega
    rw [h0, zero_mul] at h
    exact absurd h (by norm_num)
  have hQ1 : 1 ≤ Q := by
    by_contra hc
    have h0 : Q = 0 := by omega
    rw [h0, mul_zero] at h
    exact absurd h (by norm_num)
  exact le_antisymm (by nlinarith) hP1

theorem b_zero (m a b : ℤ) (hm : 2 ≤ m) (h : a ^ 2 + m ^ 2 * b ^ 2 = 1) : b = 0 := by
  have hm2 : (4 : ℤ) ≤ m ^ 2 := by nlinarith
  have h4 : 4 * b ^ 2 ≤ m ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg b)
  have h5 : 4 * b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have h6 : b ^ 2 = 0 := by
    have h7 := sq_nonneg b
    omega
  exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h6

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    constructor
    · intro h
      have h10 := h 1 0
      have h01 := h 0 1
      have h11 := h 1 1
      simp only [OMA.S_mo_275674.form] at h10 h01 h11
      have ha : a = 0 := by linear_combination h10
      have hd : d = 0 := by linear_combination h01
      have hc : c = -b := by linear_combination h11 - ha - hd
      subst ha hd hc
      refine ⟨b, fun x y u v => ?_, fun k x y u v => ?_⟩
      · simp only [OMA.S_mo_275674.form]
        ring
      · simp only [OMA.S_mo_275674.form]
        ring
    · rintro ⟨k, hk, -⟩ x y
      rw [hk]
      ring
  · intro n m a b c d hn hm hab hcd h1 h2
    have hprod : (a ^ 2 + m ^ 2 * b ^ 2) * (c ^ 2 + n ^ 2 * d ^ 2) = 1 := by
      linear_combination (a * c - m * b * n * d + 1) * h1 + (a * n * d + m * b * c) * h2
    have hP0 : 0 ≤ a ^ 2 + m ^ 2 * b ^ 2 := by positivity
    have hQ0 : 0 ≤ c ^ 2 + n ^ 2 * d ^ 2 := by positivity
    have hP : a ^ 2 + m ^ 2 * b ^ 2 = 1 := Sol.one_of_mul _ _ hP0 hQ0 hprod
    have hQ : c ^ 2 + n ^ 2 * d ^ 2 = 1 :=
      Sol.one_of_mul _ _ hQ0 hP0 ((mul_comm _ _).trans hprod)
    have hb := Sol.b_zero m a b hm hP
    have hd := Sol.b_zero n c d hn hQ
    subst hb hd
    have ha : a ^ 2 = 1 := by linear_combination hP
    have hc : c ^ 2 = 1 := by linear_combination hQ
    obtain ⟨u, v, -, hv⟩ := hab 0 1
    obtain ⟨u', v', -, hv'⟩ := hcd 0 1
    have hmn : m ∣ n := ⟨a * v, by linear_combination (-n) * ha + a * hv⟩
    have hnm : n ∣ m := ⟨c * v', by linear_combination (-m) * hc + c * hv'⟩
    exact le_antisymm (Int.le_of_dvd (by omega) hnm) (Int.le_of_dvd (by omega) hmn)
