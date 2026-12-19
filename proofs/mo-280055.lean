import OMAStatements.S_mo_280055
import Mathlib

namespace Sol

open MeasureTheory Set Filter

/-! Summability over the integers. -/

theorem summable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ => Real.exp (-(b * |(n : ℝ)|))) := by
  have h : Summable (fun n : ℕ => Real.exp (-(b * (n : ℝ)))) := by
    refine (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hb)).congr (fun n => ?_)
    ring_nf
  apply Summable.of_nat_of_neg
  · refine h.congr (fun n => ?_)
    simp
  · refine h.congr (fun n => ?_)
    simp

theorem summable_gauss {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ => Real.exp (-(b * (n : ℝ) ^ 2))) := by
  refine (summable_exp_neg_mul_abs hb).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun n => ?_)
  apply Real.exp_le_exp.mpr
  have h : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs h
      nlinarith [sq_abs (n : ℝ)]
  nlinarith

theorem summable_g {a : ℝ} (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) := by
  have hb : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  have h1 := summable_exp_neg_mul_abs hb
  have h2 := h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine h2.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2 ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ), abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ),
      sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|)]
  have := mul_le_mul_of_nonneg_left hsq hb.le
  nlinarith

/-! Jacobi's transformation in the form needed here. -/

theorem jacobi_sq {t : ℝ} (ht : 0 < t) :
    ∑' n : ℤ, Real.exp (-(t ^ 2 * (n : ℝ) ^ 2)) =
      Real.sqrt Real.pi / t * ∑' n : ℤ, Real.exp (-(Real.pi ^ 2 / t ^ 2 * (n : ℝ) ^ 2)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht' : t ≠ 0 := ht.ne'
  have ha : 0 < t ^ 2 / Real.pi := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have e1 : ∀ n : ℤ, -Real.pi * (t ^ 2 / Real.pi) * (n : ℝ) ^ 2 = -(t ^ 2 * (n : ℝ) ^ 2) := by
    intro n
    field_simp
  have e2 : ∀ n : ℤ, -Real.pi / (t ^ 2 / Real.pi) * (n : ℝ) ^ 2 =
      -(Real.pi ^ 2 / t ^ 2 * (n : ℝ) ^ 2) := by
    intro n
    field_simp
  have e3 : (1 : ℝ) / (t ^ 2 / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / t := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ Real.pi_pos.le, Real.sqrt_sq ht.le, one_div_div]
  simp only [e1, e2, e3] at h
  exact h

noncomputable def gE (s : ℝ) (m : ℤ) : ENNReal := ENNReal.ofReal (Real.exp (-(s * (m : ℝ) ^ 2)))

theorem theta_ennreal {t : ℝ} (ht : 0 < t) :
    ∑' m : ℤ, gE (t ^ 2) m =
      ENNReal.ofReal (Real.sqrt Real.pi / t) * ∑' m : ℤ, gE (Real.pi ^ 2 / t ^ 2) m := by
  unfold gE
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (summable_gauss (b := t ^ 2) (by positivity)),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (summable_gauss (b := Real.pi ^ 2 / t ^ 2) (by positivity)),
    ← ENNReal.ofReal_mul (by positivity), jacobi_sq ht]

theorem tsum_prod_mul (c : ENNReal) (f g : ℤ → ENNReal) :
    ∑' p : ℤ × ℤ, c * f p.1 * g p.2 = c * (∑' m, f m) * ∑' n, g n := by
  have h1 : ∑' p : ℤ × ℤ, c * f p.1 * g p.2 = ∑' m : ℤ, ∑' n : ℤ, (c * f m) * g n :=
    ENNReal.tsum_prod'
  have h2 : ∀ m : ℤ, ∑' n : ℤ, (c * f m) * g n = (c * f m) * ∑' n, g n :=
    fun m => ENNReal.tsum_mul_left
  have h3 : ∑' m : ℤ, (c * f m) * ∑' n, g n = (∑' m : ℤ, c * f m) * ∑' n, g n :=
    ENNReal.tsum_mul_right
  have h4 : ∑' m : ℤ, c * f m = c * ∑' m, f m := ENNReal.tsum_mul_left
  rw [h1, tsum_congr h2, h3, h4]

theorem theta_product {a t : ℝ} (ht : 0 < t) :
    ∑' p : ℤ × ℤ, ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
        t ^ 2))) =
      ENNReal.ofReal Real.pi * ∑' p : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 +
        (Real.pi * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 / t ^ 2))) := by
  have hL : ∀ p : ℤ × ℤ, ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 +
      (p.2 : ℝ) ^ 2) * t ^ 2))) =
      ENNReal.ofReal (t ^ 2 * Real.exp (-(a ^ 2 * t ^ 2))) * gE (t ^ 2) p.1 * gE (t ^ 2) p.2 := by
    intro p
    unfold gE
    have e0 : -((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t ^ 2) =
        -(a ^ 2 * t ^ 2) + -(t ^ 2 * (p.1 : ℝ) ^ 2) + -(t ^ 2 * (p.2 : ℝ) ^ 2) := by ring
    have e : t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t ^ 2)) =
        t ^ 2 * Real.exp (-(a ^ 2 * t ^ 2)) * Real.exp (-(t ^ 2 * (p.1 : ℝ) ^ 2)) *
          Real.exp (-(t ^ 2 * (p.2 : ℝ) ^ 2)) := by
      rw [e0, Real.exp_add, Real.exp_add]
      ring
    rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hR : ∀ p : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 +
        (Real.pi * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 / t ^ 2))) =
      ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2))) * gE (Real.pi ^ 2 / t ^ 2) p.1 *
        gE (Real.pi ^ 2 / t ^ 2) p.2 := by
    intro p
    unfold gE
    have hsq : (Real.pi * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 =
        Real.pi ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have e : -(a ^ 2 * t ^ 2 + (Real.pi * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 / t ^ 2) =
        -(a ^ 2 * t ^ 2) + -(Real.pi ^ 2 / t ^ 2 * (p.1 : ℝ) ^ 2) +
          -(Real.pi ^ 2 / t ^ 2 * (p.2 : ℝ) ^ 2) := by
      rw [hsq]
      ring
    rw [e, Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  have hc : ENNReal.ofReal (t ^ 2 * Real.exp (-(a ^ 2 * t ^ 2))) *
      ENNReal.ofReal (Real.sqrt Real.pi / t) * ENNReal.ofReal (Real.sqrt Real.pi / t) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : t * (Real.sqrt Real.pi / t) = Real.sqrt Real.pi := by
      field_simp
    have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    linear_combination (Real.exp (-(a ^ 2 * t ^ 2)) *
      (t * (Real.sqrt Real.pi / t) + Real.sqrt Real.pi)) * h1 + Real.exp (-(a ^ 2 * t ^ 2)) * hs
  calc ∑' p : ℤ × ℤ, ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 +
        (p.2 : ℝ) ^ 2) * t ^ 2)))
      = ∑' p : ℤ × ℤ, ENNReal.ofReal (t ^ 2 * Real.exp (-(a ^ 2 * t ^ 2))) *
          gE (t ^ 2) p.1 * gE (t ^ 2) p.2 := tsum_congr hL
    _ = ENNReal.ofReal (t ^ 2 * Real.exp (-(a ^ 2 * t ^ 2))) * (∑' m : ℤ, gE (t ^ 2) m) *
          ∑' n : ℤ, gE (t ^ 2) n := tsum_prod_mul _ _ _
    _ = ENNReal.ofReal (t ^ 2 * Real.exp (-(a ^ 2 * t ^ 2))) *
          ENNReal.ofReal (Real.sqrt Real.pi / t) * ENNReal.ofReal (Real.sqrt Real.pi / t) *
          ((∑' m : ℤ, gE (Real.pi ^ 2 / t ^ 2) m) * ∑' n : ℤ, gE (Real.pi ^ 2 / t ^ 2) n) := by
        rw [theta_ennreal ht]
        ring
    _ = ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2))) *
          ((∑' m : ℤ, gE (Real.pi ^ 2 / t ^ 2) m) * ∑' n : ℤ, gE (Real.pi ^ 2 / t ^ 2) n) := by
        rw [hc]
    _ = ENNReal.ofReal Real.pi * (ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2))) *
          (∑' m : ℤ, gE (Real.pi ^ 2 / t ^ 2) m) * ∑' n : ℤ, gE (Real.pi ^ 2 / t ^ 2) n) := by
        ring
    _ = _ := by
        rw [← tsum_prod_mul, tsum_congr hR]

/-! The Gamma integral. -/

theorem gamma_lintegral {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * Real.exp (-(x * t ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / 4 * (x ^ (3 / 2 : ℝ))⁻¹) := by
  have hfun : (fun t : ℝ => t ^ 2 * Real.exp (-(x * t ^ 2))) =
      fun t : ℝ => t ^ (2 : ℝ) * Real.exp (-x * t ^ (2 : ℝ)) := by
    funext t
    rw [Real.rpow_two, neg_mul]
  have hint : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(x * t ^ 2))) (Ioi 0) := by
    rw [hfun]
    exact integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2) (b := x) (by norm_num)
      (by norm_num) hx
  have hval : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(x * t ^ 2)) =
      Real.sqrt Real.pi / 4 * (x ^ (3 / 2 : ℝ))⁻¹ := by
    rw [hfun, integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := x) (by norm_num)
      (by norm_num) hx]
    have h1 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    have h2 : (-((2 : ℝ) + 1) / 2) = -(3 / 2) := by norm_num
    rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_neg hx.le]
    ring
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun t => by positivity))).symm

theorem gaussian_lintegral :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have h1 : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  have h2 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ (fun u => (Real.exp_pos _).le))]

theorem hasDerivAt_const_div' (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => k / s) (-k / t ^ 2) t := by
  have h := (hasDerivAt_inv ht).const_mul k
  have e1 : (fun s : ℝ => k / s) = (fun y : ℝ => k * y⁻¹) := by
    funext s
    rw [div_eq_mul_inv]
  have e2 : -k / t ^ 2 = k * -(t ^ 2)⁻¹ := by ring
  rw [e1, e2]
  exact h

/-! The key one-dimensional integral. -/

theorem key_integral {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 + c ^ 2 / t ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / (2 * a)) *
        ENNReal.ofReal (Real.exp (-(2 * a * c))) := by
  rcases hc.eq_or_lt with rfl | hc
  · have h0 : ∀ t : ℝ, Real.exp (-(a ^ 2 * t ^ 2 + 0 ^ 2 / t ^ 2)) =
        Real.exp (-a ^ 2 * t ^ 2) := by
      intro t
      congr 1
      ring
    simp_rw [h0]
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-a ^ 2 * t ^ 2)) (Ioi 0) :=
      (integrable_exp_neg_mul_sq (by positivity)).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun t => (Real.exp_pos _).le)),
      integral_gaussian_Ioi, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    congr 1
    rw [Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
    ring
  · have ha' : a ≠ 0 := ha.ne'
    have hc' : c ≠ 0 := hc.ne'
    have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal a *
        ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2))) := by
      fun_prop
    -- first substitution
    have hA : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (a + c / t ^ 2) *
        ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
      have himg : (fun t : ℝ => a * t - c / t) '' Ioi 0 = univ := by
        apply eq_univ_of_forall
        intro u
        have hD0 : 0 ≤ u ^ 2 + 4 * a * c := by positivity
        have hD2 : Real.sqrt (u ^ 2 + 4 * a * c) ^ 2 = u ^ 2 + 4 * a * c := Real.sq_sqrt hD0
        have hDu : |u| < Real.sqrt (u ^ 2 + 4 * a * c) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg u) (by nlinarith [mul_pos ha hc])
        have hsum : 0 < u + Real.sqrt (u ^ 2 + 4 * a * c) := by linarith [neg_abs_le u]
        refine ⟨(u + Real.sqrt (u ^ 2 + 4 * a * c)) / (2 * a), ?_, ?_⟩
        · show 0 < (u + Real.sqrt (u ^ 2 + 4 * a * c)) / (2 * a)
          exact div_pos hsum (by positivity)
        · show a * ((u + Real.sqrt (u ^ 2 + 4 * a * c)) / (2 * a)) -
            c / ((u + Real.sqrt (u ^ 2 + 4 * a * c)) / (2 * a)) = u
          have e1 : a * ((u + Real.sqrt (u ^ 2 + 4 * a * c)) / (2 * a)) =
              (u + Real.sqrt (u ^ 2 + 4 * a * c)) / 2 := by
            field_simp
          have e2 : c / ((u + Real.sqrt (u ^ 2 + 4 * a * c)) / (2 * a)) =
              (Real.sqrt (u ^ 2 + 4 * a * c) - u) / 2 := by
            rw [div_div_eq_mul_div, div_eq_div_iff hsum.ne' two_ne_zero]
            linear_combination -hD2
          rw [e1, e2]
          ring
      have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => a * t - c / t)
          (a + c / t ^ 2) (Ioi 0) t := by
        intro t ht
        have ht' : t ≠ 0 := ne_of_gt ht
        have h1 : HasDerivAt (fun t : ℝ => a * t) a t := by
          simpa using (hasDerivAt_id t).const_mul a
        have h2 := hasDerivAt_const_div' c ht'
        exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
      have hinj : InjOn (fun t : ℝ => a * t - c / t) (Ioi 0) := by
        apply StrictMonoOn.injOn
        intro x hx y hy hxy
        have hx' : 0 < x := hx
        show a * x - c / x < a * y - c / y
        have h1 : a * x < a * y := mul_lt_mul_of_pos_left hxy ha
        have h2 : c / y < c / x := div_lt_div_of_pos_left hc hx' hxy
        linarith
      have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
        (fun u => ENNReal.ofReal (Real.exp (-u ^ 2)))
      rw [himg, Measure.restrict_univ, gaussian_lintegral] at key
      rw [key]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [abs_of_pos (by positivity)]
    -- second substitution
    have hB : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c / t ^ 2) *
        ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) =
        ENNReal.ofReal a * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) := by
      have hk : 0 < c / a := div_pos hc ha
      have himg : (fun s : ℝ => c / a / s) '' Ioi 0 = Ioi 0 := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : 0 < x := hx
          show 0 < c / a / x
          positivity
        · intro hy
          have hy' : 0 < y := hy
          have hy'' : y ≠ 0 := hy'.ne'
          refine ⟨c / a / y, ?_, ?_⟩
          · show 0 < c / a / y
            positivity
          · show c / a / (c / a / y) = y
            field_simp
      have hder : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => c / a / s)
          (-(c / a) / s ^ 2) (Ioi 0) s :=
        fun s hs => (hasDerivAt_const_div' (c / a) (ne_of_gt hs)).hasDerivWithinAt
      have hinj : InjOn (fun s : ℝ => c / a / s) (Ioi 0) := by
        intro x hx y hy hxy
        have hx' : x ≠ 0 := ne_of_gt hx
        have hy' : y ≠ 0 := ne_of_gt hy
        have hxy' : c / a / x = c / a / y := hxy
        rw [div_eq_div_iff hx' hy'] at hxy'
        exact (mul_left_cancel₀ hk.ne' hxy').symm
      have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
        (fun t => ENNReal.ofReal (c / t ^ 2) * ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)))
      rw [himg] at key
      rw [key, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      have hs' : 0 < s := hs
      have hs'' : s ≠ 0 := hs'.ne'
      have e1 : |-(c / a) / s ^ 2| * (c / (c / a / s) ^ 2) = a := by
        rw [abs_div, abs_neg, abs_of_pos hk, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2)]
        field_simp
      have e2 : (a * (c / a / s) - c / (c / a / s)) ^ 2 = (a * s - c / s) ^ 2 := by
        field_simp
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), e1, e2]
    -- combine
    have hsplit : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (a + c / t ^ 2) *
        ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) =
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2))) +
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c / t ^ 2) *
          ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) := by
      rw [← lintegral_add_left hmeas]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [ENNReal.ofReal_add ha.le (by positivity), add_mul]
    rw [hsplit, hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hA
    have hJ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) =
        ENNReal.ofReal (Real.sqrt Real.pi / (2 * a)) := by
      have h2 : ENNReal.ofReal (2 * a) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) =
          ENNReal.ofReal (2 * a) * ENNReal.ofReal (Real.sqrt Real.pi / (2 * a)) := by
        have h3 : 2 * a * (Real.sqrt Real.pi / (2 * a)) = Real.sqrt Real.pi := by
          field_simp
        rw [← ENNReal.ofReal_mul (by positivity), h3, ← hA, two_mul,
          ENNReal.ofReal_add ha.le ha.le, add_mul]
      exact (ENNReal.mul_right_inj (by simp [ha]) ENNReal.ofReal_ne_top).mp h2
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 + c ^ 2 / t ^ 2)))
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * a * c))) *
            ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
          have ht' : t ≠ 0 := ne_of_gt ht
          have h1 : t * (c / t) = c := by field_simp
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          linear_combination (-2 * a) * h1
      _ = ENNReal.ofReal (Real.exp (-(2 * a * c))) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * t - c / t) ^ 2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [hJ, mul_comm]

/-! The identity in extended nonnegative reals. -/

theorem main_ennreal {a : ℝ} (ha : 0 < a) :
    ∑' p : ℤ × ℤ, ENNReal.ofReal (((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) =
      ENNReal.ofReal (2 * Real.pi / a) *
        ∑' p : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(2 * Real.pi * a *
          Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) := by
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs' : Real.sqrt Real.pi ≠ 0 := hs.ne'
  have ha' : a ≠ 0 := ha.ne'
  have step1 : ∀ p : ℤ × ℤ,
      ENNReal.ofReal (((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) =
      ENNReal.ofReal (4 / Real.sqrt Real.pi) * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t ^ 2))) := by
    intro p
    have hx : 0 < a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
    rw [gamma_lintegral hx, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : 4 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 4) = 1 := by field_simp
    rw [← mul_assoc, h4, one_mul]
  have step3 : ∀ q : ℤ × ℤ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 +
        (Real.pi * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / (2 * a)) *
        ENNReal.ofReal (Real.exp (-(2 * Real.pi * a *
          Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)))) := by
    intro q
    rw [key_integral ha (by positivity)]
    have e : 2 * a * (Real.pi * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) =
        2 * Real.pi * a * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by ring
    rw [e]
  have hm1 : ∀ p : ℤ × ℤ, AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ 2 *
      Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t ^ 2))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    fun p => Measurable.aemeasurable (by fun_prop)
  have hm2 : ∀ q : ℤ × ℤ, AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 +
      (Real.pi * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t ^ 2))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    fun q => Measurable.aemeasurable (by fun_prop)
  calc ∑' p : ℤ × ℤ, ENNReal.ofReal (((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹)
      = ∑' p : ℤ × ℤ, ENNReal.ofReal (4 / Real.sqrt Real.pi) * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
            t ^ 2))) := tsum_congr step1
    _ = ENNReal.ofReal (4 / Real.sqrt Real.pi) * ∑' p : ℤ × ℤ, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
            t ^ 2))) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (4 / Real.sqrt Real.pi) * ∫⁻ t in Ioi (0 : ℝ), ∑' p : ℤ × ℤ,
          ENNReal.ofReal (t ^ 2 * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
            t ^ 2))) := by
        rw [lintegral_tsum hm1]
    _ = ENNReal.ofReal (4 / Real.sqrt Real.pi) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal Real.pi *
          ∑' q : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 +
            (Real.pi * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t ^ 2))) := by
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioi
          (fun t ht => theta_product (a := a) (Set.mem_Ioi.mp ht))
    _ = ENNReal.ofReal (4 / Real.sqrt Real.pi) * (ENNReal.ofReal Real.pi * ∑' q : ℤ × ℤ,
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a ^ 2 * t ^ 2 +
            (Real.pi * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t ^ 2)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hm2]
    _ = ENNReal.ofReal (4 / Real.sqrt Real.pi) * (ENNReal.ofReal Real.pi * ∑' q : ℤ × ℤ,
          ENNReal.ofReal (Real.sqrt Real.pi / (2 * a)) *
            ENNReal.ofReal (Real.exp (-(2 * Real.pi * a *
              Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))))) := by
        rw [tsum_congr step3]
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        congr 1
        field_simp
        ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_280055.main := by
  intro a ha
  have hg := Sol.summable_g ha
  have hE := Sol.main_ennreal ha
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hg,
    ← ENNReal.ofReal_mul (by positivity)] at hE
  have hf_nonneg : ∀ p : ℤ × ℤ, 0 ≤ ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ :=
    fun p => by positivity
  have hf : Summable (fun p : ℤ × ℤ => ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) := by
    have hfin : ∑' p : ℤ × ℤ, ENNReal.ofReal (((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^
        (3 / 2 : ℝ))⁻¹) ≠ ⊤ := by
      rw [hE]
      exact ENNReal.ofReal_ne_top
    refine (ENNReal.summable_toReal hfin).congr (fun p => ?_)
    exact ENNReal.toReal_ofReal (hf_nonneg p)
  refine ⟨hf, hg, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nonneg)
    (mul_nonneg (by positivity) (tsum_nonneg (fun _ => (Real.exp_pos _).le)))).mp hE
