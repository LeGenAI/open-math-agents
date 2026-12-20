import OMAStatements.S_mo_312891
import Mathlib

namespace Sol

open MeasureTheory

theorem key_bound (n : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : ℝ → X → X → ℝ) (e : ℕ → ℝ)
    (hdist : ∀ x y : X, dist x y ≤ Real.pi)
    (hpos : ∀ t : ℝ, 0 < t → ∀ x y, 0 ≤ K t x y)
    (hint : ∀ t : ℝ, 0 < t → ∀ x, Integrable (K t x) μ ∧ (∫ y, K t x y ∂μ) = 1)
    (hharn : ∀ t s : ℝ, 0 < t → 0 < s → ∀ x y,
      K t x x ≤ Real.sqrt ((1 + s / t)^n) *
        Real.exp (dist x y ^ 2 / (4 * s)) * K (t + s) x y)
    (htrace : ∀ t : ℝ, 0 < t → Integrable (fun x => K t x x) μ ∧
      HasSum (fun j => Real.exp (-(t * e j))) (∫ x, K t x x ∂μ))
    (hmono : Monotone e) (k : ℕ) (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    ((k : ℝ) + 1) * Real.exp (-(t * e k)) ≤
      Real.sqrt ((1 + s / t)^n) * Real.exp (Real.pi ^ 2 / (4 * s)) := by
  have hle : ∀ x y, K t x x ≤
      Real.sqrt ((1 + s / t)^n) * Real.exp (Real.pi ^ 2 / (4 * s)) * K (t + s) x y := by
    intro x y
    have hts : 0 < t + s := add_pos ht hs
    have h := hharn t s ht hs x y
    have hd0 : 0 ≤ dist x y := dist_nonneg
    have hd : dist x y ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ hd0 (hdist x y) 2
    have h4s : 0 ≤ 4 * s := by linarith
    have hexp : Real.exp (dist x y ^ 2 / (4 * s)) ≤ Real.exp (Real.pi ^ 2 / (4 * s)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hd h4s)
    have hK := hpos (t + s) hts x y
    calc K t x x ≤ Real.sqrt ((1 + s / t)^n) *
          Real.exp (dist x y ^ 2 / (4 * s)) * K (t + s) x y := h
      _ ≤ Real.sqrt ((1 + s / t)^n) * Real.exp (Real.pi ^ 2 / (4 * s)) * K (t + s) x y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) hK
  generalize hC : Real.sqrt ((1 + s / t)^n) * Real.exp (Real.pi ^ 2 / (4 * s)) = C at hle ⊢
  have hpt : ∀ x, K t x x ≤ C := by
    intro x
    have hts : 0 < t + s := add_pos ht hs
    obtain ⟨hI, h1⟩ := hint (t + s) hts x
    have hI1 := integral_mono (μ := μ) (integrable_const (K t x x)) (hI.const_mul C) (hle x)
    have hL : ∫ _y, K t x x ∂μ = K t x x := by
      first
      | (simp; done)
      | (rw [integral_const, probReal_univ, one_smul])
    have hR : ∫ y, C * K (t + s) x y ∂μ = C := by
      first
      | (rw [integral_const_mul, h1, mul_one])
      | (simp [integral_const_mul, h1]; done)
    linarith
  obtain ⟨hIt, hsum⟩ := htrace t ht
  have hI2 := integral_mono (μ := μ) hIt (integrable_const C) hpt
  have hC2 : ∫ _x, C ∂μ = C := by
    first
    | (simp; done)
    | (rw [integral_const, probReal_univ, one_smul])
  have hlow := sum_le_hasSum (Finset.range (k + 1)) 
    (fun j _ => (Real.exp_pos (-(t * e j))).le) hsum
  have hterm : ∀ j ∈ Finset.range (k + 1), Real.exp (-(t * e k)) ≤ Real.exp (-(t * e j)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hm := mul_le_mul_of_nonneg_left (hmono hjk) ht.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hsumle := Finset.sum_le_sum hterm
  have hconst : ∑ j ∈ Finset.range (k + 1), Real.exp (-(t * e k)) =
      ((k : ℝ) + 1) * Real.exp (-(t * e k)) := by
    first
    | (rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
    | (simp; done)
    | (rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
  linarith

end Sol

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312891.main := by
  intro n X _ _ μ _ K e hdist hpos hint hharn htrace hmono he0 he1 k hk
  have hL : 0 < e k := lt_of_lt_of_le he1 (hmono hk)
  have hL0 : e k ≠ 0 := hL.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := hpi.ne'
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi0
  have h2L : 0 < 2 * e k := mul_pos two_pos hL
  have ht : 0 < 1 / (2 * e k) := one_div_pos.mpr h2L
  have hs : 0 < Real.pi ^ 2 / 2 := div_pos (pow_pos hpi 2) two_pos
  have h := Sol.key_bound n μ K e hdist hpos hint hharn htrace hmono k
    (1 / (2 * e k)) (Real.pi ^ 2 / 2) ht hs
  have e1 : 1 / (2 * e k) * e k = 1 / 2 := by
    first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff h2L.ne' two_ne_zero]; ring)
  have e2 : Real.pi ^ 2 / 2 / (1 / (2 * e k)) = Real.pi ^ 2 * e k := by
    first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [div_div_eq_mul_div, div_one]; ring)
  have e3 : Real.pi ^ 2 / (4 * (Real.pi ^ 2 / 2)) = 1 / 2 := by
    first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [div_eq_div_iff (by positivity) two_ne_zero]; ring)
  rw [e1, e2, e3] at h
  have hA1 : 0 ≤ 1 + Real.pi ^ 2 * e k := by
    have := mul_pos (pow_pos hpi 2) hL
    linarith
  have hA : 0 ≤ (1 + Real.pi ^ 2 * e k) ^ n := pow_nonneg hA1 n
  have hsq : Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) ^ 2 = (1 + Real.pi ^ 2 * e k) ^ n :=
    Real.sq_sqrt hA
  have hh : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]
    first
    | (rw [neg_add_cancel, Real.exp_zero])
    | (norm_num; done)
    | simp
  have hh2 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    first
    | (norm_num; done)
    | (congr 1; norm_num)
  have hk1 : (k : ℝ) + 1 ≤ Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) * Real.exp 1 := by
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 2)).le
    calc (k : ℝ) + 1 = ((k : ℝ) + 1) * Real.exp (-(1 / 2)) * Real.exp (1 / 2) := by
          rw [mul_assoc, hh, mul_one]
      _ ≤ Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) * Real.exp (1 / 2) * Real.exp (1 / 2) := h'
      _ = Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) * Real.exp 1 := by rw [mul_assoc, hh2]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hsq2 : ((k : ℝ) + 1) ^ 2 ≤ (Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) * Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ hk0 hk1 2
  have hexp2 : Real.exp 1 ^ 2 ≤ Real.exp (5 / 2) := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by norm_num)
  calc ((k : ℝ) + 1) ^ 2
      ≤ (Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) * Real.exp 1) ^ 2 := hsq2
    _ = Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) ^ 2 * Real.exp 1 ^ 2 := by rw [mul_pow]
    _ = (1 + Real.pi ^ 2 * e k) ^ n * Real.exp 1 ^ 2 := by rw [hsq]
    _ ≤ (1 + Real.pi ^ 2 * e k) ^ n * Real.exp (5 / 2) := mul_le_mul_of_nonneg_left hexp2 hA
    _ = Real.exp (5 / 2) * (1 + Real.pi ^ 2 * e k) ^ n := by ring
