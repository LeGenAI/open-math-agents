import OMAStatements.S_mo_62358

namespace Sol

open Complex Filter Topology

/-! Power series in one variable -/

noncomputable def F0 (f : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n : ℕ, f n * w ^ n

noncomputable def F1 (f : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n : ℕ, f n * (n : ℂ) * w ^ (n - 1)

noncomputable def F2 (f : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, f n * (n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1))

theorem powb {y r : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ r) (hr : r ≤ 1) (hr0 : 0 < r) (n j : ℕ) :
    y ^ (n - j) ≤ r ^ n / r ^ j := by
  rw [le_div_iff₀ (pow_pos hr0 j)]
  rcases le_or_gt j n with h | h
  · calc y ^ (n - j) * r ^ j ≤ r ^ (n - j) * r ^ j := by gcongr
      _ = r ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
  · have h0 : n - j = 0 := by omega
    rw [h0, pow_zero, one_mul]
    exact pow_le_pow_of_le_one hr0.le hr h.le

theorem summ_k (f : ℕ → ℂ) (hrad : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ f).radius)
    (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * ‖f n‖ * r ^ n) := by
  obtain ⟨s, hs0, hrs, hs1⟩ : ∃ s : ℝ, 0 < s ∧ r < s ∧ s < 1 :=
    ⟨(1 + r) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨s', hs'⟩ : ∃ s' : NNReal, (s' : ℝ) = s := ⟨⟨s, hs0.le⟩, rfl⟩
  have hlt : (s' : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ f).radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, hs']
    exact hs1
  have h2 := (FormalMultilinearSeries.ofScalars ℂ f).summable_norm_mul_pow hlt
  simp only [FormalMultilinearSeries.ofScalars_norm, hs'] at h2
  have hq : |r / s| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 hs0.le), div_lt_one hs0]
    exact hrs
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k hq
  refine Summable.of_norm_bounded_eventually_nat h2 ?_
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hnn : 0 ≤ (n : ℝ) ^ k * ‖f n‖ * r ^ n :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (norm_nonneg _)) (pow_nonneg hr0 n)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hpos : 0 ≤ ‖f n‖ * s ^ n := mul_nonneg (norm_nonneg _) (pow_nonneg hs0.le n)
  calc (n : ℝ) ^ k * ‖f n‖ * r ^ n = ‖f n‖ * s ^ n * ((n : ℝ) ^ k * (r / s) ^ n) := by
        have h := mul_inv_cancel₀ (pow_ne_zero n hs0.ne' : s ^ n ≠ 0)
        rw [div_pow]
        linear_combination (-(‖f n‖ * (n : ℝ) ^ k * r ^ n)) * h
    _ ≤ ‖f n‖ * s ^ n * 1 := mul_le_mul_of_nonneg_left hn.le hpos
    _ = ‖f n‖ * s ^ n := mul_one _

theorem hasDeriv_gen (c : ℕ → ℂ)
    (hc : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (n : ℝ) ^ k * ‖c n‖ * r ^ n))
    (j : ℕ) (w : ℂ) (hw : ‖w‖ < 1) :
    HasDerivAt (fun v : ℂ => ∑' n : ℕ, c n * v ^ (n - j))
      (∑' n : ℕ, c n * (((n - j : ℕ) : ℂ) * w ^ (n - j - 1))) w := by
  obtain ⟨r, hr0, hr1, hwr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ‖w‖ < r :=
    ⟨(1 + ‖w‖) / 2, by have := norm_nonneg w; linarith, by linarith, by linarith⟩
  have hu : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ‖c n‖ * r ^ n / r ^ (j + 1)) :=
    (hc 1 r hr0.le hr1).div_const _
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun v : ℂ => c n * v ^ (n - j)) (c n * (((n - j : ℕ) : ℂ) * y ^ (n - j - 1))) y :=
    fun n y _ => (hasDerivAt_pow (n - j) y).const_mul (c n)
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖c n * (((n - j : ℕ) : ℂ) * y ^ (n - j - 1))‖ ≤ (n : ℝ) ^ 1 * ‖c n‖ * r ^ n / r ^ (j + 1) := by
    intro n y hy
    have hy' : ‖y‖ < r := mem_ball_zero_iff.mp hy
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : ((n - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
    have h2 : ‖y‖ ^ (n - j - 1) ≤ r ^ n / r ^ (j + 1) := by
      rw [Nat.sub_sub]
      exact powb (norm_nonneg y) hy'.le hr1.le hr0 n (j + 1)
    calc ‖c n‖ * (((n - j : ℕ) : ℝ) * ‖y‖ ^ (n - j - 1))
        ≤ ‖c n‖ * ((n : ℝ) * (r ^ n / r ^ (j + 1))) := by gcongr
      _ = (n : ℝ) ^ 1 * ‖c n‖ * r ^ n / r ^ (j + 1) := by ring
  have hw0 : w ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hwr
  have hs0 : Summable (fun n : ℕ => c n * w ^ (n - j)) := by
    refine Summable.of_norm_bounded ((hc 0 r hr0.le hr1).div_const (r ^ j)) (fun n => ?_)
    rw [norm_mul, norm_pow]
    have h2 : ‖w‖ ^ (n - j) ≤ r ^ n / r ^ j := powb (norm_nonneg w) hwr.le hr1.le hr0 n j
    calc ‖c n‖ * ‖w‖ ^ (n - j) ≤ ‖c n‖ * (r ^ n / r ^ j) := by gcongr
      _ = (n : ℝ) ^ 0 * ‖c n‖ * r ^ n / r ^ j := by ring
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n v => c n * v ^ (n - j))
    (g' := fun n v => c n * (((n - j : ℕ) : ℂ) * v ^ (n - j - 1))) (t := Metric.ball (0 : ℂ) r)
    (y₀ := w) (y := w) hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hg hg' hw0 hs0 hw0
  exact key

theorem hasDeriv_F0 (f : ℕ → ℂ)
    (hf : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (n : ℝ) ^ k * ‖f n‖ * r ^ n))
    (w : ℂ) (hw : ‖w‖ < 1) : HasDerivAt (F0 f) (F1 f w) w := by
  have h := hasDeriv_gen f hf 0 w hw
  simp only [Nat.sub_zero] at h
  have e : F1 f w = ∑' n : ℕ, f n * ((n : ℂ) * w ^ (n - 1)) := tsum_congr (fun n => by ring)
  rw [e]
  exact h

theorem hasDeriv_F1 (f : ℕ → ℂ)
    (hf : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (n : ℝ) ^ k * ‖f n‖ * r ^ n))
    (w : ℂ) (hw : ‖w‖ < 1) : HasDerivAt (F1 f) (F2 f w) w := by
  have hc : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => (n : ℝ) ^ k * ‖f n * (n : ℂ)‖ * r ^ n) := by
    intro k r h0 h1
    refine (hf (k + 1) r h0 h1).congr (fun n => ?_)
    rw [norm_mul, Complex.norm_natCast]
    ring
  exact hasDeriv_gen (fun n => f n * (n : ℂ)) hc 1 w hw

/-! The hypergeometric differential equation, coefficientwise -/

theorem ode_series (f : ℕ → ℂ)
    (hf : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (n : ℝ) ^ k * ‖f n‖ * r ^ n))
    (a b c : ℂ)
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * ((n : ℂ) + c) * f (n + 1) = ((n : ℂ) + a) * ((n : ℂ) + b) * f n)
    (w : ℂ) (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    w * (1 - w) * F2 f w + (c - (a + b + 1) * w) * F1 f w - a * b * F0 f w = 0 := by
  have s0 : Summable (fun n : ℕ => f n * w ^ n) := by
    refine Summable.of_norm_bounded (hf 0 ‖w‖ (norm_nonneg w) hw) (fun n => ?_)
    rw [norm_mul, norm_pow]
    simp
  have s1 : Summable (fun n : ℕ => f n * (n : ℂ) * w ^ n) := by
    refine Summable.of_norm_bounded (hf 1 ‖w‖ (norm_nonneg w) hw) (fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    apply le_of_eq
    ring
  have s2 : Summable (fun n : ℕ => f n * (n : ℂ) * ((n : ℂ) - 1) * w ^ n) := by
    have hs : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖f n‖ * ‖w‖ ^ n + (n : ℝ) ^ 1 * ‖f n‖ * ‖w‖ ^ n) :=
      (hf 2 ‖w‖ (norm_nonneg w) hw).add (hf 1 ‖w‖ (norm_nonneg w) hw)
    refine Summable.of_norm_bounded hs (fun n => ?_)
    have h1 : ‖(n : ℂ) - 1‖ ≤ (n : ℝ) + 1 := by
      calc ‖(n : ℂ) - 1‖ ≤ ‖(n : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = (n : ℝ) + 1 := by rw [Complex.norm_natCast, norm_one]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖f n‖ * (n : ℝ) * ‖(n : ℂ) - 1‖ * ‖w‖ ^ n
        ≤ ‖f n‖ * (n : ℝ) * ((n : ℝ) + 1) * ‖w‖ ^ n := by gcongr
      _ = (n : ℝ) ^ 2 * ‖f n‖ * ‖w‖ ^ n + (n : ℝ) ^ 1 * ‖f n‖ * ‖w‖ ^ n := by ring
  have e0 : F0 f w = ∑' n : ℕ, f n * w ^ n := rfl
  have e1 : w * F1 f w = ∑' n : ℕ, f n * (n : ℂ) * w ^ n := by
    unfold F1
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel]
      ring
  have e2 : w * (w * F2 f w) = ∑' n : ℕ, f n * (n : ℂ) * ((n : ℂ) - 1) * w ^ n := by
    unfold F2
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have sA := s2.add (s1.mul_left c)
  have key : ∑' n : ℕ, (f n * (n : ℂ) * ((n : ℂ) - 1) * w ^ n + c * (f n * (n : ℂ) * w ^ n)) =
      w * ∑' n : ℕ, (f n * (n : ℂ) * ((n : ℂ) - 1) * w ^ n + (a + b + 1) * (f n * (n : ℂ) * w ^ n)
        + a * b * (f n * w ^ n)) := by
    rw [sA.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine tsum_congr (fun n => ?_)
    push_cast
    linear_combination w ^ (n + 1) * hrec n
  have hA : ∑' n : ℕ, (f n * (n : ℂ) * ((n : ℂ) - 1) * w ^ n + c * (f n * (n : ℂ) * w ^ n)) =
      w * (w * F2 f w) + c * (w * F1 f w) := by
    rw [s2.tsum_add (s1.mul_left c), tsum_mul_left, ← e1, ← e2]
  have hB : ∑' n : ℕ, (f n * (n : ℂ) * ((n : ℂ) - 1) * w ^ n + (a + b + 1) * (f n * (n : ℂ) * w ^ n)
        + a * b * (f n * w ^ n)) =
      w * (w * F2 f w) + (a + b + 1) * (w * F1 f w) + a * b * F0 f w := by
    rw [(s2.add (s1.mul_left (a + b + 1))).tsum_add (s0.mul_left (a * b)),
      s2.tsum_add (s1.mul_left (a + b + 1)), tsum_mul_left, tsum_mul_left, ← e1, ← e2, ← e0]
  rw [hA, hB] at key
  have hmul : w * (w * (1 - w) * F2 f w + (c - (a + b + 1) * w) * F1 f w - a * b * F0 f w) = 0 := by
    linear_combination key
  exact (mul_eq_zero.mp hmul).resolve_left hw0

/-! The regularized hypergeometric coefficients -/

theorem gamma_inv_rec (s : ℂ) : (Complex.Gamma s)⁻¹ = s * (Complex.Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · subst hs
    simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one s hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

theorem hrec_hyp (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * ((n : ℂ) + c) * OMA.S_mo_62358.hypCoeff a b c (n + 1) =
      ((n : ℂ) + a) * ((n : ℂ) + b) * OMA.S_mo_62358.hypCoeff a b c n := by
  have hG : (Complex.Gamma (c + (n : ℂ)))⁻¹ =
      (c + n) * (Complex.Gamma (c + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
    rw [show c + ((n + 1 : ℕ) : ℂ) = c + n + 1 by push_cast; ring]
    exact gamma_inv_rec (c + n)
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hinv : ((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn
  unfold OMA.S_mo_62358.hypCoeff
  rw [hG, ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv]
  push_cast
  linear_combination (((n : ℂ) + c) * (a + n) * (b + n) * Polynomial.eval a (ascPochhammer ℂ n)
    * Polynomial.eval b (ascPochhammer ℂ n) * (Complex.Gamma (c + ((n : ℂ) + 1)))⁻¹
    * ((n.factorial : ℂ))⁻¹) * hinv

theorem rad_hyp (a b c : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_62358.hypCoeff a b c)).radius := by
  have h : OMA.S_mo_62358.hypCoeff a b c = Complex.regularizedHGFunCoeff {a, b} {c} := by
    funext n
    simp only [Complex.regularizedHGFunCoeff, OMA.S_mo_62358.hypCoeff, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  rw [h]
  exact Complex.radius_regularizedGaussHGFunSeries_ge_one a b c

theorem hypQ (a b c : ℂ) : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 →
    Summable (fun n : ℕ => (n : ℝ) ^ k * ‖OMA.S_mo_62358.hypCoeff a b c n‖ * r ^ n) :=
  fun k _ h0 h1 => summ_k _ (rad_hyp a b c) k h0 h1

/-! From the hypergeometric equation to Legendre's equation -/

theorem legendre_gen (ν μ : ℂ) (f : ℕ → ℂ)
    (hQ : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (n : ℝ) ^ k * ‖f n‖ * r ^ n))
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * ((n : ℂ) + (1 - μ)) * f (n + 1) =
      ((n : ℂ) + -ν) * ((n : ℂ) + (ν + 1)) * f n)
    (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hUw : ∀ u ∈ U, ‖(1 - u) / 2‖ < 1) (hU1 : ∀ u ∈ U, u ≠ 1) (hUs : ∀ u ∈ U, 1 - u ^ 2 ≠ 0)
    (hg : ∀ u ∈ U, HasDerivAt g (g u * (μ * (1 - u ^ 2)⁻¹)) u) (z : ℂ) (hz : z ∈ U) :
    OMA.S_mo_62358.SolvesLegendreAt ν μ (fun u => g u * F0 f ((1 - u) / 2)) z := by
  have dF0 : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt (F0 f) (F1 f w) w := fun w hw => hasDeriv_F0 f hQ w hw
  have dF1 : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt (F1 f) (F2 f w) w := fun w hw => hasDeriv_F1 f hQ w hw
  have dw : ∀ u : ℂ, HasDerivAt (fun u : ℂ => (1 - u) / 2) (-1 / 2) u := fun u =>
    ((hasDerivAt_id' u).const_sub 1).div_const 2
  have dT : ∀ u : ℂ, 1 - u ^ 2 ≠ 0 →
      HasDerivAt (fun u : ℂ => μ * (1 - u ^ 2)⁻¹) (μ * (2 * u * ((1 - u ^ 2)⁻¹) ^ 2)) u := by
    intro u hs
    have h1 : HasDerivAt (fun u : ℂ => 1 - u ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 1
    have h3 : HasDerivAt (fun u : ℂ => (1 - u ^ 2)⁻¹) (2 * u * ((1 - u ^ 2)⁻¹) ^ 2) u := by
      refine (h1.inv hs).congr_deriv ?_
      show -(-(2 * u)) / (1 - u ^ 2) ^ 2 = 2 * u * ((1 - u ^ 2)⁻¹) ^ 2
      rw [div_eq_mul_inv, ← inv_pow]
      ring
    exact h3.const_mul μ
  have hc0 : ∀ u ∈ U, HasDerivAt (fun u => F0 f ((1 - u) / 2)) (F1 f ((1 - u) / 2) * (-1 / 2)) u :=
    fun u hu => by
      have h := (dF0 ((1 - u) / 2) (hUw u hu)).comp u (dw u)
      exact h
  have hc1 : ∀ u ∈ U, HasDerivAt (fun u => F1 f ((1 - u) / 2)) (F2 f ((1 - u) / 2) * (-1 / 2)) u :=
    fun u hu => by
      have h := (dF1 ((1 - u) / 2) (hUw u hu)).comp u (dw u)
      exact h
  have hy : ∀ u ∈ U, HasDerivAt (fun u => g u * F0 f ((1 - u) / 2))
      (g u * (μ * (1 - u ^ 2)⁻¹) * F0 f ((1 - u) / 2) + g u * (F1 f ((1 - u) / 2) * (-1 / 2))) u := by
    intro u hu
    exact (hg u hu).mul (hc0 u hu)
  have hy1 : HasDerivAt (fun u => g u * (μ * (1 - u ^ 2)⁻¹) * F0 f ((1 - u) / 2)
        + g u * (F1 f ((1 - u) / 2) * (-1 / 2)))
      ((g z * (μ * (1 - z ^ 2)⁻¹) * (μ * (1 - z ^ 2)⁻¹) + g z * (μ * (2 * z * ((1 - z ^ 2)⁻¹) ^ 2)))
          * F0 f ((1 - z) / 2)
        + g z * (μ * (1 - z ^ 2)⁻¹) * (F1 f ((1 - z) / 2) * (-1 / 2))
        + (g z * (μ * (1 - z ^ 2)⁻¹) * (F1 f ((1 - z) / 2) * (-1 / 2))
          + g z * (F2 f ((1 - z) / 2) * (-1 / 2) * (-1 / 2)))) z := by
    have hA := ((hg z hz).mul (dT z (hUs z hz))).mul (hc0 z hz)
    have hB := (hg z hz).mul ((hc1 z hz).mul_const (-1 / 2))
    exact hA.add hB
  have heq : deriv (fun u => g u * F0 f ((1 - u) / 2)) =ᶠ[𝓝 z]
      (fun u => g u * (μ * (1 - u ^ 2)⁻¹) * F0 f ((1 - u) / 2)
        + g u * (F1 f ((1 - u) / 2) * (-1 / 2))) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun u hu => (hy u hu).deriv)
  have hw0 : (1 - z) / 2 ≠ 0 := by
    intro h
    apply hU1 z hz
    linear_combination -2 * h
  have hode := ode_series f hQ (-ν) (ν + 1) (1 - μ) hrec ((1 - z) / 2) (hUw z hz) hw0
  have hst : (1 - z ^ 2) * (1 - z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (hUs z hz)
  unfold OMA.S_mo_62358.SolvesLegendreAt
  refine ⟨(hy z hz).differentiableAt, hy1.differentiableAt.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.deriv_eq, hy1.deriv, (hy z hz).deriv]
  beta_reduce
  linear_combination (g z) * hode + (g z) * (μ ^ 2 * F0 f ((1 - z) / 2) * (1 - z ^ 2)⁻¹
    + 2 * μ * z * F0 f ((1 - z) / 2) * (1 - z ^ 2)⁻¹ - μ * F1 f ((1 - z) / 2)) * hst

/-! Geometry of the two bases -/

theorem ball_facts (u : ℂ) (h : ‖u - 1‖ < 2) :
    -1 < u.re ∧ ‖(1 - u) / 2‖ < 1 ∧ 1 + u ≠ 0 ∧ u + 1 ≠ 0 := by
  have hre : |(u - 1).re| ≤ ‖u - 1‖ := Complex.abs_re_le_norm _
  have hre' : -1 < u.re := by
    simp only [Complex.sub_re, Complex.one_re] at hre
    have := neg_abs_le (u.re - 1)
    linarith
  refine ⟨hre', ?_, ?_, ?_⟩
  · rw [norm_div, norm_sub_rev]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    linarith
  · intro h0
    have h3 : (1 + u).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re, Complex.one_re] at h3
    linarith
  · intro h0
    have h3 : (u + 1).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re, Complex.one_re] at h3
    linarith

theorem one_sub_sq_ne (u : ℂ) (h1 : u ≠ 1) (h2 : 1 + u ≠ 0) : 1 - u ^ 2 ≠ 0 := by
  have e : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
  rw [e]
  exact mul_ne_zero (sub_ne_zero.mpr h1.symm) h2

theorem t2_re (u : ℂ) :
    ((1 + u) / (1 - u)).re = (1 - u.re ^ 2 - u.im ^ 2) / Complex.normSq (1 - u) := by
  rw [Complex.div_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im]
  ring

theorem t2_im (u : ℂ) : ((1 + u) / (1 - u)).im = 2 * u.im / Complex.normSq (1 - u) := by
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im]
  ring

theorem t3_eq (u : ℂ) : (u + 1) / (u - 1) = -((1 + u) / (1 - u)) := by
  have e : u - 1 = -(1 - u) := by ring
  rw [e, div_neg, add_comm]

theorem slit2 (u : ℂ) (hu : u ≠ 1) (h : u.im ≠ 0 ∨ (-1 < u.re ∧ u.re < 1)) :
    (1 + u) / (1 - u) ∈ Complex.slitPlane := by
  have hN : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hu.symm)
  rw [Complex.mem_slitPlane_iff]
  rcases h with h | ⟨h1, h2⟩
  · right
    rw [t2_im]
    exact div_ne_zero (mul_ne_zero two_ne_zero h) hN.ne'
  · by_cases him : u.im = 0
    · left
      rw [t2_re, him]
      apply div_pos _ hN
      nlinarith [mul_pos (sub_pos.mpr h2) (show (0 : ℝ) < 1 + u.re by linarith)]
    · right
      rw [t2_im]
      exact div_ne_zero (mul_ne_zero two_ne_zero him) hN.ne'

theorem slit3 (u : ℂ) (hu : u ≠ 1) (h : u.im ≠ 0 ∨ 1 < u.re) :
    (u + 1) / (u - 1) ∈ Complex.slitPlane := by
  have hN : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hu.symm)
  rw [t3_eq, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
  rcases h with h | h
  · right
    rw [t2_im, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero two_ne_zero h) hN.ne'
  · by_cases him : u.im = 0
    · left
      rw [t2_re, him, neg_pos]
      apply div_neg_of_neg_of_pos _ hN
      nlinarith
    · right
      rw [t2_im, neg_ne_zero]
      exact div_ne_zero (mul_ne_zero two_ne_zero him) hN.ne'

theorem dg2 (μ u : ℂ) (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0)
    (hs : (1 + u) / (1 - u) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => ((1 + u) / (1 - u)) ^ (μ / 2))
      (((1 + u) / (1 - u)) ^ (μ / 2) * (μ * (1 - u ^ 2)⁻¹)) u := by
  have hd : HasDerivAt (fun u : ℂ => (1 + u) / (1 - u)) (2 / (1 - u) ^ 2) u := by
    have := ((hasDerivAt_id' u).const_add 1).div ((hasDerivAt_id' u).const_sub 1) h1
    refine this.congr_deriv ?_
    ring
  have h3 : 1 - u ^ 2 ≠ 0 := by
    have e : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [e]
    exact mul_ne_zero h1 h2
  have ht : (1 + u) / (1 - u) ≠ 0 := div_ne_zero h2 h1
  refine (hd.cpow_const (c := μ / 2) hs).congr_deriv ?_
  rw [Complex.cpow_sub _ _ ht, Complex.cpow_one]
  generalize ((1 + u) / (1 - u)) ^ (μ / 2) = P
  field_simp
  ring

theorem dg3 (μ u : ℂ) (h1 : u - 1 ≠ 0) (h2 : u + 1 ≠ 0)
    (hs : (u + 1) / (u - 1) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => ((u + 1) / (u - 1)) ^ (μ / 2))
      (((u + 1) / (u - 1)) ^ (μ / 2) * (μ * (1 - u ^ 2)⁻¹)) u := by
  have hd : HasDerivAt (fun u : ℂ => (u + 1) / (u - 1)) (-2 / (u - 1) ^ 2) u := by
    have := ((hasDerivAt_id' u).add_const 1).div ((hasDerivAt_id' u).sub_const 1) h1
    refine this.congr_deriv ?_
    ring
  have h3 : 1 - u ^ 2 ≠ 0 := by
    have e : 1 - u ^ 2 = -((u - 1) * (u + 1)) := by ring
    rw [e, neg_ne_zero]
    exact mul_ne_zero h1 h2
  have ht : (u + 1) / (u - 1) ≠ 0 := div_ne_zero h2 h1
  refine (hd.cpow_const (c := μ / 2) hs).congr_deriv ?_
  rw [Complex.cpow_sub _ _ ht, Complex.cpow_one]
  generalize ((u + 1) / (u - 1)) ^ (μ / 2) = P
  field_simp
  ring

/-! Claims 1 and 2 -/

theorem claim1 (ν μ z : ℂ) (hz1 : ‖z - 1‖ < 2) (hz2 : ¬(z.im = 0 ∧ 1 ≤ z.re)) :
    OMA.S_mo_62358.SolvesLegendreAt ν μ (OMA.S_mo_62358.legendreP2 ν μ) z := by
  have hU : IsOpen (Metric.ball (1 : ℂ) 2 \ {u : ℂ | u.im = 0 ∧ 1 ≤ u.re}) :=
    Metric.isOpen_ball.sdiff ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))
  have mem : ∀ u ∈ Metric.ball (1 : ℂ) 2 \ {u : ℂ | u.im = 0 ∧ 1 ≤ u.re},
      ‖u - 1‖ < 2 ∧ u ≠ 1 ∧ (u.im ≠ 0 ∨ (-1 < u.re ∧ u.re < 1)) := by
    intro u hu
    rw [Set.mem_diff, Metric.mem_ball, dist_eq_norm, Set.mem_setOf_eq] at hu
    obtain ⟨h1, h2⟩ := hu
    refine ⟨h1, ?_, ?_⟩
    · rintro rfl
      apply h2
      simp
    · by_cases him : u.im = 0
      · exact Or.inr ⟨(ball_facts u h1).1, not_le.mp (fun h => h2 ⟨him, h⟩)⟩
      · exact Or.inl him
  have hzU : z ∈ Metric.ball (1 : ℂ) 2 \ {u : ℂ | u.im = 0 ∧ 1 ≤ u.re} := by
    rw [Set.mem_diff, Metric.mem_ball, dist_eq_norm, Set.mem_setOf_eq]
    exact ⟨hz1, hz2⟩
  exact legendre_gen ν μ _ (hypQ _ _ _) (fun n => hrec_hyp _ _ _ n)
    (fun u => ((1 + u) / (1 - u)) ^ (μ / 2)) _ hU
    (fun u hu => (ball_facts u (mem u hu).1).2.1)
    (fun u hu => (mem u hu).2.1)
    (fun u hu => one_sub_sq_ne u (mem u hu).2.1 (ball_facts u (mem u hu).1).2.2.1)
    (fun u hu => dg2 μ u (sub_ne_zero.mpr (mem u hu).2.1.symm) (ball_facts u (mem u hu).1).2.2.1
      (slit2 u (mem u hu).2.1 (mem u hu).2.2))
    z hzU

theorem claim2 (ν μ z : ℂ) (hz1 : ‖z - 1‖ < 2) (hz2 : ¬(z.im = 0 ∧ z.re ≤ 1)) :
    OMA.S_mo_62358.SolvesLegendreAt ν μ (OMA.S_mo_62358.legendreP3 ν μ) z := by
  have hU : IsOpen (Metric.ball (1 : ℂ) 2 \ {u : ℂ | u.im = 0 ∧ u.re ≤ 1}) :=
    Metric.isOpen_ball.sdiff ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const))
  have mem : ∀ u ∈ Metric.ball (1 : ℂ) 2 \ {u : ℂ | u.im = 0 ∧ u.re ≤ 1},
      ‖u - 1‖ < 2 ∧ u ≠ 1 ∧ (u.im ≠ 0 ∨ 1 < u.re) := by
    intro u hu
    rw [Set.mem_diff, Metric.mem_ball, dist_eq_norm, Set.mem_setOf_eq] at hu
    obtain ⟨h1, h2⟩ := hu
    refine ⟨h1, ?_, ?_⟩
    · rintro rfl
      apply h2
      simp
    · by_cases him : u.im = 0
      · exact Or.inr (not_le.mp (fun h => h2 ⟨him, h⟩))
      · exact Or.inl him
  have hzU : z ∈ Metric.ball (1 : ℂ) 2 \ {u : ℂ | u.im = 0 ∧ u.re ≤ 1} := by
    rw [Set.mem_diff, Metric.mem_ball, dist_eq_norm, Set.mem_setOf_eq]
    exact ⟨hz1, hz2⟩
  exact legendre_gen ν μ _ (hypQ _ _ _) (fun n => hrec_hyp _ _ _ n)
    (fun u => ((u + 1) / (u - 1)) ^ (μ / 2)) _ hU
    (fun u hu => (ball_facts u (mem u hu).1).2.1)
    (fun u hu => (mem u hu).2.1)
    (fun u hu => one_sub_sq_ne u (mem u hu).2.1 (ball_facts u (mem u hu).1).2.2.1)
    (fun u hu => dg3 μ u (sub_ne_zero.mpr (mem u hu).2.1) (ball_facts u (mem u hu).1).2.2.2
      (slit3 u (mem u hu).2.1 (mem u hu).2.2))
    z hzU

/-! Phases -/

theorem phase (t s : ℂ) (θ : ℝ) (ht : t ≠ 0) (harg : Complex.arg (-t) = Complex.arg t + θ) :
    (-t) ^ s = Complex.exp (θ * Complex.I * s) * t ^ s := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr ht), Complex.cpow_def_of_ne_zero ht,
    ← Complex.exp_add]
  congr 1
  simp only [Complex.log, norm_neg, harg]
  push_cast
  ring

theorem phase_up (ν μ z : ℂ) (h : 0 < z.im) :
    OMA.S_mo_62358.legendreP3 ν μ z =
      Complex.exp (-(Real.pi * Complex.I * μ / 2)) * OMA.S_mo_62358.legendreP2 ν μ z := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at h
  have hN : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)
  have him : 0 < ((1 + z) / (1 - z)).im := by
    rw [t2_im]
    exact div_pos (by linarith) hN
  have ht : (1 + z) / (1 - z) ≠ 0 := by
    intro h0
    rw [h0] at him
    simp at him
  have harg : Complex.arg (-((1 + z) / (1 - z))) = Complex.arg ((1 + z) / (1 - z)) + (-Real.pi) := by
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    ring
  unfold OMA.S_mo_62358.legendreP3 OMA.S_mo_62358.legendreP2
  rw [t3_eq, phase _ _ (-Real.pi) ht harg]
  have e : (((-Real.pi : ℝ)) : ℂ) * Complex.I * (μ / 2) = -(Real.pi * Complex.I * μ / 2) := by
    push_cast
    ring
  rw [e]
  ring

theorem phase_dn (ν μ z : ℂ) (h : z.im < 0) :
    OMA.S_mo_62358.legendreP3 ν μ z =
      Complex.exp (Real.pi * Complex.I * μ / 2) * OMA.S_mo_62358.legendreP2 ν μ z := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at h
  have hN : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)
  have him : ((1 + z) / (1 - z)).im < 0 := by
    rw [t2_im]
    exact div_neg_of_neg_of_pos (by linarith) hN
  have ht : (1 + z) / (1 - z) ≠ 0 := by
    intro h0
    rw [h0] at him
    simp at him
  have harg : Complex.arg (-((1 + z) / (1 - z))) = Complex.arg ((1 + z) / (1 - z)) + Real.pi :=
    Complex.arg_neg_eq_arg_add_pi_of_im_neg him
  unfold OMA.S_mo_62358.legendreP3 OMA.S_mo_62358.legendreP2
  rw [t3_eq, phase _ _ Real.pi ht harg]
  have e : ((Real.pi : ℝ) : ℂ) * Complex.I * (μ / 2) = Real.pi * Complex.I * μ / 2 := by
    ring
  rw [e]
  ring

theorem phase_real (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    OMA.S_mo_62358.legendreP3 ν μ x =
      Complex.exp (Real.pi * Complex.I * μ / 2) * OMA.S_mo_62358.legendreP2 ν μ x := by
  have hx1 : (x : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hN : 0 < Complex.normSq (1 - (x : ℂ)) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hx1.symm)
  have him : ((1 + (x : ℂ)) / (1 - (x : ℂ))).im = 0 := by
    rw [t2_im]
    simp
  have hre : 0 < ((1 + (x : ℂ)) / (1 - (x : ℂ))).re := by
    rw [t2_re]
    apply div_pos _ hN
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_pos (sub_pos.mpr h2) (show (0 : ℝ) < 1 + x by linarith)]
  have ht : (1 + (x : ℂ)) / (1 - (x : ℂ)) ≠ 0 := by
    intro h0
    rw [h0] at hre
    simp at hre
  have h0 : Complex.arg ((1 + (x : ℂ)) / (1 - (x : ℂ))) = 0 :=
    Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩
  have hpi : Complex.arg (-((1 + (x : ℂ)) / (1 - (x : ℂ)))) = Real.pi := by
    apply Complex.arg_eq_pi_iff.mpr
    rw [Complex.neg_re, Complex.neg_im, him]
    exact ⟨by linarith, by simp⟩
  have harg : Complex.arg (-((1 + (x : ℂ)) / (1 - (x : ℂ)))) =
      Complex.arg ((1 + (x : ℂ)) / (1 - (x : ℂ))) + Real.pi := by
    rw [hpi, h0, zero_add]
  unfold OMA.S_mo_62358.legendreP3 OMA.S_mo_62358.legendreP2
  rw [t3_eq, phase _ _ Real.pi ht harg]
  have e : ((Real.pi : ℝ) : ℂ) * Complex.I * (μ / 2) = Real.pi * Complex.I * μ / 2 := by
    ring
  rw [e]
  ring

/-! Boundary values -/

theorem real_in (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    ‖(x : ℂ) - 1‖ < 2 ∧ ¬((x : ℂ).im = 0 ∧ 1 ≤ (x : ℂ).re) := by
  constructor
  · have e : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, not_le]
    exact h2

theorem path_lim (x : ℝ) (l : Filter ℝ) (hl : l ≤ 𝓝 0) :
    Tendsto (fun ε : ℝ => (x : ℂ) + ε * Complex.I) l (𝓝 (x : ℂ)) := by
  have hcont : Continuous (fun ε : ℝ => (x : ℂ) + ε * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact (hcont.tendsto' 0 (x : ℂ) (by simp)).mono_left hl

theorem lim_up (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    Tendsto (fun ε : ℝ => OMA.S_mo_62358.legendreP3 ν μ (x + ε * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.exp (-(Real.pi * Complex.I * μ / 2)) * OMA.S_mo_62358.legendreP2 ν μ x)) := by
  have hc : ContinuousAt (OMA.S_mo_62358.legendreP2 ν μ) (x : ℂ) :=
    (claim1 ν μ x (real_in x h1 h2).1 (real_in x h1 h2).2).1.continuousAt
  have hl := (hc.tendsto.comp (path_lim x (𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds)).const_mul
    (Complex.exp (-(Real.pi * Complex.I * μ / 2)))
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ((x : ℂ) + ε * Complex.I).im := by
    simpa using hε
  exact (phase_up ν μ _ hε').symm

theorem lim_dn (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    Tendsto (fun ε : ℝ => OMA.S_mo_62358.legendreP3 ν μ (x + ε * Complex.I)) (𝓝[<] 0)
      (𝓝 (Complex.exp (Real.pi * Complex.I * μ / 2) * OMA.S_mo_62358.legendreP2 ν μ x)) := by
  have hc : ContinuousAt (OMA.S_mo_62358.legendreP2 ν μ) (x : ℂ) :=
    (claim1 ν μ x (real_in x h1 h2).1 (real_in x h1 h2).2).1.continuousAt
  have hl := (hc.tendsto.comp (path_lim x (𝓝[<] (0 : ℝ)) nhdsWithin_le_nhds)).const_mul
    (Complex.exp (Real.pi * Complex.I * μ / 2))
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ((x : ℂ) + ε * Complex.I).im < 0 := by
    simpa using hε
  exact (phase_dn ν μ _ hε').symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_62358.main := by
  intro ν μ
  exact ⟨fun z h1 h2 => Sol.claim1 ν μ z h1 h2, fun z h1 h2 => Sol.claim2 ν μ z h1 h2,
    fun z _ h => Sol.phase_up ν μ z h, fun z _ h => Sol.phase_dn ν μ z h,
    fun x h1 h2 => ⟨Sol.lim_up ν μ x h1 h2, Sol.lim_dn ν μ x h1 h2, Sol.phase_real ν μ x h1 h2⟩⟩
