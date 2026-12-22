import OMAStatements.S_mo_245739

namespace Sol

open MeasureTheory FourierTransform Real Set

/-! The Fejer kernel -/

/-- Fejer kernel of bandwidth `T`. -/
noncomputable def fej (T x : ℝ) : ℝ := T * Real.sinc (π * T * x) ^ 2

/-- Triangle function of half-width `T`. -/
noncomputable def tri (T t : ℝ) : ℝ := max 0 (1 - |t| / T)

theorem fej_nonneg {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : 0 ≤ fej T x :=
  mul_nonneg hT (sq_nonneg _)

theorem fej_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : fej T x ≤ T := by
  have h := Real.abs_sinc_le_one (π * T * x)
  have h2 : Real.sinc (π * T * x) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.sinc (π * T * x))]
  unfold fej
  nlinarith [mul_nonneg hT (sub_nonneg.2 h2)]

theorem fej_sq_le {T : ℝ} (hT : 0 < T) (x : ℝ) : π ^ 2 * T * (fej T x * x ^ 2) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hy : π * T * x ≠ 0 := mul_ne_zero (mul_ne_zero pi_ne_zero hT.ne') hx
    have e : π ^ 2 * T * (fej T x * x ^ 2) = Real.sin (π * T * x) ^ 2 := by
      unfold fej
      rw [Real.sinc_of_ne_zero hy]
      field_simp
    rw [e]
    exact Real.sin_sq_le_one _

theorem continuous_fej (T : ℝ) : Continuous (fej T) := by
  show Continuous (fun x => T * Real.sinc (π * T * x) ^ 2)
  exact continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

theorem integrable_fej {T : ℝ} (hT : 0 < T) : Integrable (fej T) := by
  refine ((integrable_inv_one_add_sq).const_mul (2 * (T + 1 / (π ^ 2 * T)))).mono'
    (continuous_fej T).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fej_nonneg hT.le x), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h1 := fej_le hT.le x
  have h2 := fej_sq_le hT x
  have h0 := fej_nonneg hT.le x
  have hc : 0 < π ^ 2 * T := by positivity
  have h3 : fej T x * x ^ 2 ≤ 1 / (π ^ 2 * T) := by
    rw [le_div_iff₀ hc]; linarith
  have h4 : 0 ≤ 1 / (π ^ 2 * T) := by positivity
  nlinarith

theorem tri_continuous (T : ℝ) : Continuous (tri T) := by
  show Continuous (fun t => max 0 (1 - |t| / T))
  exact continuous_const.max (continuous_const.sub (continuous_abs.div_const T))

theorem tri_eq_zero {T t : ℝ} (hT : 0 < T) (ht : T ≤ |t|) : tri T t = 0 := by
  unfold tri
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ hT]
  linarith

theorem tri_integrable {T : ℝ} (hT : 0 < T) : Integrable (fun t : ℝ => ((tri T t : ℝ) : ℂ)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact Complex.continuous_ofReal.comp (tri_continuous T)
  · apply HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T))
    intro t ht
    have h : T ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [tri_eq_zero hT h, Complex.ofReal_zero]

theorem hasDerivAt_lin_exp (w A B : ℂ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.exp (↑v * w) * (A + ↑v * B))
      (Complex.exp (↑v * w) * (w * (A + ↑v * B) + B)) v := by
  have he : HasDerivAt (fun z : ℂ => Complex.exp (z * w)) (Complex.exp (↑v * w) * w) (↑v : ℂ) :=
    (hasDerivAt_mul_const w).cexp
  have hl : HasDerivAt (fun z : ℂ => A + z * B) B (↑v : ℂ) := (hasDerivAt_mul_const B).const_add A
  exact (he.mul hl).comp_ofReal.congr_deriv (by ring)

theorem fourier_tri {T x : ℝ} (hT : 0 < T) (hx : x ≠ 0) :
    𝓕 (fun t : ℝ => ((tri T t : ℝ) : ℂ)) x = ((fej T x : ℝ) : ℂ) := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ((-2 * π * x : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    rw [hw]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hx)
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * x) * Complex.I) • ((tri T v : ℝ) : ℂ) =
      Complex.exp (↑v * w) * ((tri T v : ℝ) : ℂ) := by
    intro v
    rw [smul_eq_mul, hw]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  have hsupp : ∀ v, v ∉ Ioc (-T) T → Complex.exp (↑v * w) * ((tri T v : ℝ) : ℂ) = 0 := by
    intro v hv
    have h : T ≤ |v| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [tri_eq_zero hT h, Complex.ofReal_zero, mul_zero]
  have hcont : Continuous (fun v : ℝ => Complex.exp (↑v * w) * ((tri T v : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (tri_continuous T))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun v : ℝ => Complex.exp (↑v * w) * ((tri T v : ℝ) : ℂ)) hsupp,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-T) 0)
      (hcont.intervalIntegrable 0 T)]
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℂ, A = (1 - 1 / (↑T * w)) / w := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℂ, B = 1 / (↑T * w) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℂ, A = (1 + 1 / (↑T * w)) / w := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℂ, B = -1 / (↑T * w) := ⟨_, rfl⟩
  have hI1 : ∫ v in (-T)..0, Complex.exp (↑v * w) * ((tri T v : ℝ) : ℂ) =
      Complex.exp (↑(0:ℝ) * w) * (A₁ + ↑(0:ℝ) * B₁) -
        Complex.exp (↑(-T) * w) * (A₁ + ↑(-T) * B₁) := by
    rw [intervalIntegral.integral_congr
      (g := fun v : ℝ => Complex.exp (↑v * w) * (w * (A₁ + ↑v * B₁) + B₁)) ?_]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_lin_exp w A₁ B₁ v)
        ((by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (↑v * w) * (w * (A₁ + ↑v * B₁) + B₁)).intervalIntegrable _ _)
    · intro v hv
      rw [Set.uIcc_of_le (by linarith)] at hv
      have htv : tri T v = 1 + v / T := by
        unfold tri
        rw [abs_of_nonpos hv.2, max_eq_right]
        · ring
        · have : -1 ≤ v / T := by rw [le_div_iff₀ hT]; linarith [hv.1]
          linarith [neg_div T v]
      simp only [htv]
      congr 1
      rw [hA₁, hB₁]
      push_cast
      field_simp
      ring
  have hI2 : ∫ v in (0:ℝ)..T, Complex.exp (↑v * w) * ((tri T v : ℝ) : ℂ) =
      Complex.exp (↑T * w) * (A₂ + ↑T * B₂) -
        Complex.exp (↑(0:ℝ) * w) * (A₂ + ↑(0:ℝ) * B₂) := by
    rw [intervalIntegral.integral_congr
      (g := fun v : ℝ => Complex.exp (↑v * w) * (w * (A₂ + ↑v * B₂) + B₂)) ?_]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_lin_exp w A₂ B₂ v)
        ((by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (↑v * w) * (w * (A₂ + ↑v * B₂) + B₂)).intervalIntegrable _ _)
    · intro v hv
      rw [Set.uIcc_of_le hT.le] at hv
      have htv : tri T v = 1 - v / T := by
        unfold tri
        rw [abs_of_nonneg hv.1, max_eq_right]
        have : v / T ≤ 1 := (div_le_one hT).2 hv.2
        linarith
      simp only [htv]
      congr 1
      rw [hA₂, hB₂]
      push_cast
      field_simp
      ring
  rw [hI1, hI2]
  have hθ : π * T * x ≠ 0 := mul_ne_zero (mul_ne_zero pi_ne_zero hT.ne') hx
  have hcos : Complex.exp (↑T * w) + Complex.exp (-(↑T * w)) =
      ((2 * Real.cos (2 * (π * T * x)) : ℝ) : ℂ) := by
    have hTw : (↑T : ℂ) * w = -(((2 * (π * T * x) : ℝ) : ℂ) * Complex.I) := by
      rw [hw]; push_cast; ring
    rw [hTw, neg_neg, add_comm, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos]
    first
    | norm_num
    | simp
    | (push_cast; ring)
  have hw2 : w ^ 2 = -(((2 * π * x) ^ 2 : ℝ) : ℂ) := by
    rw [hw, mul_pow, Complex.I_sq]; push_cast; ring
  have hreal : fej T x = (2 * Real.cos (2 * (π * T * x)) - 2) / (T * -((2 * π * x) ^ 2)) := by
    unfold fej
    rw [Real.sinc_of_ne_zero hθ, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring
  have hfej : ((fej T x : ℝ) : ℂ) =
      (Complex.exp (↑T * w) + Complex.exp (-(↑T * w)) - 2) / (↑T * w ^ 2) := by
    rw [hcos, hw2, hreal]
    first
    | norm_cast
    | (push_cast; ring)
    | simp
  rw [hfej, hA₁, hB₁, hA₂, hB₂]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, add_zero, one_mul,
    Complex.ofReal_neg, neg_mul]
  field_simp
  ring

theorem fourier_zero_eq (f : ℝ → ℂ) : 𝓕 f 0 = ∫ v, f v := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp

theorem fourier_fej {T : ℝ} (hT : 0 < T) (t : ℝ) :
    𝓕 (fun x : ℝ => ((fej T x : ℝ) : ℂ)) t = ((tri T t : ℝ) : ℂ) := by
  have hae : (fun x : ℝ => ((fej T x : ℝ) : ℂ)) =ᵐ[volume]
      𝓕 (fun t : ℝ => ((tri T t : ℝ) : ℂ)) := by
    have h0 : ∀ᵐ x : ℝ ∂volume, x ∉ ({0} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
    filter_upwards [h0] with x hx
    exact (fourier_tri hT hx).symm
  have hFi : Integrable (𝓕 (fun t : ℝ => ((tri T t : ℝ) : ℂ))) :=
    (integrable_fej hT).ofReal.congr hae
  have hc : Continuous (fun t : ℝ => ((tri T t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (tri_continuous T)
  have hinv := Continuous.fourierInv_fourier_eq hc (tri_integrable hT) hFi
  rw [← neg_neg t, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_congr_ae hae, hinv]
  simp [tri, abs_neg]

theorem integral_fej {T : ℝ} (hT : 0 < T) : ∫ x, fej T x = 1 := by
  have h := fourier_fej hT 0
  rw [fourier_zero_eq, integral_complex_ofReal] at h
  have h0 : tri T 0 = 1 := by simp [tri]
  rw [h0] at h
  exact_mod_cast h

theorem fej_tail {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    1 - ∫ y in Icc (-δ) δ, fej T y ≤ 2 / (π * T * δ) := by
  have hint := integrable_fej hT
  rw [← integral_fej hT, ← setIntegral_compl measurableSet_Icc hint]
  have hg : Integrable (fun y : ℝ => 2 / (π ^ 2 * T * δ ^ 2) * (1 + (y / δ) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hδ.ne').const_mul _
  calc ∫ y in (Icc (-δ) δ)ᶜ, fej T y
      ≤ ∫ y in (Icc (-δ) δ)ᶜ, 2 / (π ^ 2 * T * δ ^ 2) * (1 + (y / δ) ^ 2)⁻¹ := by
        refine setIntegral_mono_on hint.integrableOn hg.integrableOn measurableSet_Icc.compl ?_
        intro y hy
        have hy' : δ < |y| := by
          rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le] at hy
          exact not_le.1 hy
        have hy2 : δ ^ 2 ≤ y ^ 2 := by
          have := mul_le_mul hy'.le hy'.le hδ.le (abs_nonneg y)
          nlinarith [sq_abs y]
        have key := fej_sq_le hT y
        have e : 2 / (π ^ 2 * T * δ ^ 2) * (1 + (y / δ) ^ 2)⁻¹ =
            2 / (π ^ 2 * T * (δ ^ 2 + y ^ 2)) := by
          field_simp
        rw [e, le_div_iff₀ (by positivity)]
        have h0 := fej_nonneg hT.le y
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ π ^ 2 * T) h0)
          (sub_nonneg.2 hy2)]
    _ ≤ ∫ y, 2 / (π ^ 2 * T * δ ^ 2) * (1 + (y / δ) ^ 2)⁻¹ :=
        setIntegral_le_integral hg (ae_of_all _ fun y => by positivity)
    _ = 2 / (π * T * δ) := by
        rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) δ,
          integral_univ_inv_one_add_sq, abs_of_pos hδ, smul_eq_mul]
        field_simp

/-! Convolution with the kernel -/

/-- `cv G K x = ∫ G (x - y) K y dy`. -/
noncomputable def cv (G K : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, G (x - y) * K y

theorem cv_eq (G K : ℝ → ℝ) :
    cv G K = MeasureTheory.convolution G K (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  rw [convolution_mul_swap]
  rfl

theorem cv_integrable {G K : ℝ → ℝ} (hG : Integrable G) (hK : Integrable K) :
    Integrable (cv G K) := by
  rw [cv_eq]
  exact hG.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hK

theorem integral_cv {G K : ℝ → ℝ} (hG : Integrable G) (hK : Integrable K) :
    ∫ x, cv G K x = (∫ x, G x) * ∫ x, K x := by
  rw [cv_eq, integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hG hK]
  simp

theorem cv_fourier {G K : ℝ → ℝ} (hG : Integrable G) (hK : Integrable K) (t : ℝ) :
    𝓕 (fun x : ℝ => ((cv G K x : ℝ) : ℂ)) t =
      𝓕 (fun x : ℝ => ((G x : ℝ) : ℂ)) t * 𝓕 (fun x : ℝ => ((K x : ℝ) : ℂ)) t := by
  have h : (fun x : ℝ => ((cv G K x : ℝ) : ℂ)) =
      MeasureTheory.convolution (fun x : ℝ => ((G x : ℝ) : ℂ)) (fun x : ℝ => ((K x : ℝ) : ℂ))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext x
    rw [convolution_mul_swap]
    unfold cv
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [h]
  exact Real.fourier_mul_convolution_eq hG.ofReal hK.ofReal t

theorem bl_cv {G : ℝ → ℝ} {T : ℝ} (hG : Integrable G) (hT : 0 < T) :
    ∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => ((cv G (fej T) x : ℝ) : ℂ)) t = 0 := by
  intro t ht
  rw [cv_fourier hG (integrable_fej hT), fourier_fej hT, tri_eq_zero hT ht]
  simp

theorem cv_integrand {G K : ℝ → ℝ} {B : ℝ} (hG : Integrable G)
    (hKi : Integrable K) (hK0 : ∀ y, 0 ≤ K y) (hKB : ∀ y, K y ≤ B) (x : ℝ) :
    Integrable (fun y => G (x - y) * K y) :=
  (hG.comp_sub_left x).mul_bdd hKi.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hK0 y)]; exact hKB y)

theorem cv_nonneg {G K : ℝ → ℝ} (hG0 : ∀ u, 0 ≤ G u) (hK0 : ∀ y, 0 ≤ K y) (x : ℝ) :
    0 ≤ cv G K x :=
  integral_nonneg fun y => mul_nonneg (hG0 _) (hK0 y)

theorem cv_sub {G₁ G₂ K : ℝ → ℝ} {B : ℝ} (h1 : Integrable G₁) (h2 : Integrable G₂)
    (hKi : Integrable K) (hK0 : ∀ y, 0 ≤ K y) (hKB : ∀ y, K y ≤ B) (x : ℝ) :
    cv (fun u => G₁ u - G₂ u) K x = cv G₁ K x - cv G₂ K x := by
  unfold cv
  rw [← integral_sub (cv_integrand h1 hKi hK0 hKB x) (cv_integrand h2 hKi hK0 hKB x)]
  congr 1
  funext y
  ring

theorem cv_mono {G₁ G₂ K : ℝ → ℝ} {B : ℝ} (h1 : Integrable G₁) (h2 : Integrable G₂)
    (hKi : Integrable K) (hK0 : ∀ y, 0 ≤ K y) (hKB : ∀ y, K y ≤ B) {x x' : ℝ}
    (h : ∀ z, G₁ (x - z) ≤ G₂ (x' - z)) : cv G₁ K x ≤ cv G₂ K x' :=
  integral_mono (cv_integrand h1 hKi hK0 hKB x) (cv_integrand h2 hKi hK0 hKB x')
    (fun z => mul_le_mul_of_nonneg_right (h z) (hK0 z))

theorem cv_lower {G K : ℝ → ℝ} {B : ℝ} (hG : Integrable G) (hG0 : ∀ u, 0 ≤ G u)
    (hKi : Integrable K) (hK0 : ∀ y, 0 ≤ K y) (hKB : ∀ y, K y ≤ B)
    {δ c x : ℝ} (hc : ∀ y ∈ Icc (-δ) δ, c ≤ G (x - y)) :
    c * (∫ y in Icc (-δ) δ, K y) ≤ cv G K x := by
  have hint := cv_integrand hG hKi hK0 hKB x
  rw [← integral_const_mul]
  calc ∫ y in Icc (-δ) δ, c * K y ≤ ∫ y in Icc (-δ) δ, G (x - y) * K y :=
        setIntegral_mono_on (hKi.integrableOn.const_mul c) hint.integrableOn measurableSet_Icc
          (fun y hy => mul_le_mul_of_nonneg_right (hc y hy) (hK0 y))
    _ ≤ ∫ y, G (x - y) * K y :=
        setIntegral_le_integral hint (ae_of_all _ fun y => mul_nonneg (hG0 _) (hK0 y))
    _ = cv G K x := rfl

theorem cv_upper {G K : ℝ → ℝ} {B : ℝ} (hG : Integrable G)
    (hKi : Integrable K) (hK0 : ∀ y, 0 ≤ K y) (hKB : ∀ y, K y ≤ B)
    {δ c x : ℝ} (hc : ∀ y ∈ Icc (-δ) δ, G (x - y) ≤ c) :
    cv G K x ≤ c * (∫ y in Icc (-δ) δ, K y) + cv G ((Icc (-δ) δ)ᶜ.indicator K) x := by
  have hint := cv_integrand hG hKi hK0 hKB x
  have e1 := integral_add_compl (μ := volume) (measurableSet_Icc (a := -δ) (b := δ)) hint
  have e2 : cv G ((Icc (-δ) δ)ᶜ.indicator K) x = ∫ y in (Icc (-δ) δ)ᶜ, G (x - y) * K y := by
    unfold cv
    rw [← integral_indicator measurableSet_Icc.compl]
    congr 1
    funext y
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  have h3 : ∫ y in Icc (-δ) δ, G (x - y) * K y ≤ c * ∫ y in Icc (-δ) δ, K y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint.integrableOn (hKi.integrableOn.const_mul c) measurableSet_Icc
      (fun y hy => mul_le_mul_of_nonneg_right (hc y hy) (hK0 y))
  have e3 : cv G K x = ∫ y, G (x - y) * K y := rfl
  linarith

/-! Exponential pieces -/

/-- `e^{-u}` on `[a, ∞)`, zero elsewhere. -/
noncomputable def ee (a u : ℝ) : ℝ := Set.indicator (Set.Ici a) (fun v => Real.exp (-v)) u

theorem ee_nonneg (a u : ℝ) : 0 ≤ ee a u :=
  Set.indicator_nonneg (fun v _ => (Real.exp_pos _).le) u

theorem ee_of_ge {a u : ℝ} (h : a ≤ u) : ee a u = Real.exp (-u) :=
  Set.indicator_of_mem (Set.mem_Ici.2 h) _

theorem ee_of_lt {a u : ℝ} (h : u < a) : ee a u = 0 :=
  Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)) _

theorem ee_integrable (a : ℝ) : Integrable (ee a) := by
  have h : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici a) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_Ioi a
  exact h.integrable_indicator measurableSet_Ici

theorem ee_integral (a : ℝ) : ∫ u, ee a u = Real.exp (-a) := by
  unfold ee
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]

theorem ee_shift {r v w : ℝ} (h1 : -r ≤ w - v) (h2 : w - v ≤ r) :
    ee 0 v ≤ Real.exp r * ee (-r) w := by
  by_cases hv : 0 ≤ v
  · rw [ee_of_ge hv, ee_of_ge (by linarith : -r ≤ w), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [ee_of_lt (not_le.1 hv)]
    exact mul_nonneg (Real.exp_pos r).le (ee_nonneg _ _)

/-- Local correction term. -/
noncomputable def Loc (a r u : ℝ) : ℝ :=
  (Icc (-2 * r) r).indicator (fun _ => a * a) u + (a - 1) * a * ee (-r) u

theorem Loc_nonneg {a r : ℝ} (ha1 : 1 ≤ a) (u : ℝ) : 0 ≤ Loc a r u :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => mul_self_nonneg a) _)
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (ee_nonneg _ _))

theorem Loc_integrable (a r : ℝ) : Integrable (Loc a r) := by
  have h1 : Integrable (fun u : ℝ => (Icc (-2 * r) r).indicator (fun _ => a * a) u) :=
    ((continuous_const : Continuous (fun _ : ℝ => a * a)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have h2 : Integrable (fun u : ℝ => (a - 1) * a * ee (-r) u) := (ee_integrable _).const_mul _
  exact h1.add h2

theorem Loc_integral {a r : ℝ} (hr : 0 < r) (ha : Real.exp r = a) :
    ∫ u, Loc a r u = 3 * r * (a * a) + (a - 1) * a * a := by
  have h1 : Integrable (fun u : ℝ => (Icc (-2 * r) r).indicator (fun _ => a * a) u) :=
    ((continuous_const : Continuous (fun _ : ℝ => a * a)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have h2 : Integrable (fun u : ℝ => (a - 1) * a * ee (-r) u) := (ee_integrable _).const_mul _
  unfold Loc
  rw [integral_add h1 h2, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), integral_const_mul, ee_integral, neg_neg, ha,
    smul_eq_mul]
  ring

theorem Loc_bound {r a x y : ℝ} (hr : 0 < r) (ha : Real.exp r = a) (hy : y ∈ Icc (-r) r) :
    a * ee (-r) x - OMA.S_mo_245739.expNegOpen x ≤ Loc a r (x - y) := by
  have ha1 : 1 ≤ a := ha ▸ Real.one_le_exp hr.le
  have hI0 : 0 ≤ (Icc (-2 * r) r).indicator (fun _ => a * a) (x - y) :=
    Set.indicator_nonneg (fun _ _ => mul_self_nonneg a) _
  have hE0 : 0 ≤ (a - 1) * a * ee (-r) (x - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (ee_nonneg _ _)
  unfold Loc
  rcases lt_or_ge 0 x with hx | hx
  · have hlo : OMA.S_mo_245739.expNegOpen x = Real.exp (-x) :=
      Set.indicator_of_mem (Set.mem_Ioi.2 hx) _
    rw [hlo, ee_of_ge (by linarith : -r ≤ x)]
    have hs := ee_shift (r := r) (v := x) (w := x - y) (by linarith [hy.2]) (by linarith [hy.1])
    rw [ee_of_ge hx.le, ha] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0:ℝ) ≤ a - 1)]
  · have hlo : OMA.S_mo_245739.expNegOpen x = 0 :=
      Set.indicator_of_notMem (fun h => absurd (Set.mem_Ioi.1 h) (not_lt.2 hx)) _
    rw [hlo]
    rcases lt_or_ge x (-r) with hx' | hx'
    · rw [ee_of_lt hx']
      nlinarith
    · rw [ee_of_ge hx', Set.indicator_of_mem
        (Set.mem_Icc.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩ : x - y ∈ Icc (-2 * r) r)]
      have : Real.exp (-x) ≤ a := by rw [← ha]; exact Real.exp_le_exp.2 (by linarith)
      nlinarith

/-! The outer part of the kernel -/

theorem kout_int {T : ℝ} (hT : 0 < T) (r : ℝ) :
    Integrable ((Icc (-r) r)ᶜ.indicator (fej T)) :=
  (integrable_fej hT).indicator measurableSet_Icc.compl

theorem kout_nonneg {T : ℝ} (hT : 0 < T) (r : ℝ) (y : ℝ) :
    0 ≤ (Icc (-r) r)ᶜ.indicator (fej T) y :=
  Set.indicator_nonneg (fun y _ => fej_nonneg hT.le y) y

theorem kout_le {T : ℝ} (hT : 0 < T) (r : ℝ) (y : ℝ) :
    (Icc (-r) r)ᶜ.indicator (fej T) y ≤ T :=
  Set.indicator_apply_le' (fun _ => fej_le hT.le y) (fun _ => hT.le)

theorem kout_integral {T r κ : ℝ} (hT : 0 < T) (hκ : ∫ y in Icc (-r) r, fej T y = κ) :
    ∫ y, (Icc (-r) r)ᶜ.indicator (fej T) y = 1 - κ := by
  rw [integral_indicator measurableSet_Icc.compl,
    setIntegral_compl measurableSet_Icc (integrable_fej hT), integral_fej hT, hκ]

/-- The function whose convolution is subtracted in the minorant. -/
noncomputable def GM (T r a κ u : ℝ) : ℝ :=
  (Loc a r u + cv (fun v => a * ee (-r) v) ((Icc (-r) r)ᶜ.indicator (fej T)) u) / κ

theorem GM_integrable {T r a κ : ℝ} (hT : 0 < T) : Integrable (GM T r a κ) := by
  have h := ((Loc_integrable a r).add
    (cv_integrable ((ee_integrable (-r)).const_mul a) (kout_int hT r))).div_const κ
  exact h

theorem GM_nonneg {T r a κ : ℝ} (hT : 0 < T) (ha1 : 1 ≤ a) (hκ0 : 0 < κ) (u : ℝ) :
    0 ≤ GM T r a κ u :=
  div_nonneg (add_nonneg (Loc_nonneg ha1 _)
    (cv_nonneg (fun v => mul_nonneg (by linarith) (ee_nonneg _ _)) (kout_nonneg hT r) _)) hκ0.le

theorem GM_integral {T r a κ : ℝ} (hT : 0 < T) (hr : 0 < r) (ha : Real.exp r = a)
    (hκ : ∫ y in Icc (-r) r, fej T y = κ) :
    ∫ u, GM T r a κ u = (3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ)) / κ := by
  have hHi : Integrable (fun v => a * ee (-r) v) := (ee_integrable _).const_mul a
  unfold GM
  rw [integral_div, integral_add (Loc_integrable a r) (cv_integrable hHi (kout_int hT r)),
    Loc_integral hr ha, integral_cv hHi (kout_int hT r), integral_const_mul, ee_integral, neg_neg, ha,
    kout_integral hT hκ]

/-! Pointwise inequalities -/

theorem fp_ge {T r a κ : ℝ} (hT : 0 < T) (hr : 0 < r) (ha : Real.exp r = a)
    (hκ : ∫ y in Icc (-r) r, fej T y = κ) (hκ0 : 0 < κ) (x : ℝ) :
    OMA.S_mo_245739.expNegClosed x ≤ cv (fun u => a / κ * ee (-r) u) (fej T) x := by
  have hGi : Integrable (fun u => a / κ * ee (-r) u) := (ee_integrable _).const_mul _
  have ha0 : 0 < a := ha ▸ Real.exp_pos r
  have hG0 : ∀ u, 0 ≤ a / κ * ee (-r) u := fun u => mul_nonneg (div_pos ha0 hκ0).le (ee_nonneg _ _)
  rcases lt_or_ge x 0 with hx | hx
  · have h : OMA.S_mo_245739.expNegClosed x = 0 :=
      Set.indicator_of_notMem (fun h => absurd (Set.mem_Ici.1 h) (not_le.2 hx)) _
    rw [h]
    exact cv_nonneg hG0 (fej_nonneg hT.le) x
  · have hlo : OMA.S_mo_245739.expNegClosed x = Real.exp (-x) :=
      Set.indicator_of_mem (Set.mem_Ici.2 hx) _
    have h := cv_lower hGi hG0 (integrable_fej hT) (fej_nonneg hT.le) (fej_le hT.le)
      (δ := r) (c := Real.exp (-x) / κ) (x := x) (fun y hy => by
        have hs := ee_shift (r := r) (v := x) (w := x - y) (by linarith [hy.2]) (by linarith [hy.1])
        rw [ee_of_ge hx, ha] at hs
        rw [div_mul_eq_mul_div]
        exact (div_le_div_iff_of_pos_right hκ0).2 hs)
    rw [hκ, div_mul_cancel₀ _ hκ0.ne'] at h
    rw [hlo]
    exact h

theorem fm_le {T r a κ : ℝ} (hT : 0 < T) (hr : 0 < r) (ha : Real.exp r = a)
    (hκ : ∫ y in Icc (-r) r, fej T y = κ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    cv (fun u => ee 0 u - GM T r a κ u) (fej T) x ≤ OMA.S_mo_245739.expNegOpen x := by
  have hKi := integrable_fej hT
  have hK0 := fej_nonneg hT.le
  have hKB := fej_le hT.le
  have ha1 : 1 ≤ a := ha ▸ Real.one_le_exp hr.le
  have hHi : Integrable (fun v => a * ee (-r) v) := (ee_integrable _).const_mul a
  have hGMi : Integrable (GM T r a κ) := GM_integrable hT
  have hGM0 := GM_nonneg (r := r) hT ha1 hκ0
  rw [cv_sub (ee_integrable 0) hGMi hKi hK0 hKB]
  have hU := cv_upper (ee_integrable 0) hKi hK0 hKB (δ := r) (c := a * ee (-r) x) (x := x)
    (fun y hy => by
      rw [← ha]
      exact ee_shift (by linarith [hy.1]) (by linarith [hy.2]))
  rw [hκ] at hU
  have hL := cv_lower hGMi hGM0 hKi hK0 hKB (δ := r) (x := x)
    (c := (a * ee (-r) x - OMA.S_mo_245739.expNegOpen x +
      cv (ee 0) ((Icc (-r) r)ᶜ.indicator (fej T)) x) / κ)
    (fun y hy => by
      unfold GM
      rw [div_le_div_iff_of_pos_right hκ0]
      have h1 := Loc_bound hr ha (x := x) hy
      have h2 := cv_mono (ee_integrable 0) hHi (kout_int hT r) (kout_nonneg hT r) (kout_le hT r)
        (x := x) (x' := x - y) (fun z => by
          have := ee_shift (r := r) (v := x - z) (w := x - y - z) (by linarith [hy.2])
            (by linarith [hy.1])
          rw [ha] at this
          exact this)
      linarith)
  rw [hκ, div_mul_cancel₀ _ hκ0.ne'] at hL
  have hE : 0 ≤ a * ee (-r) x := mul_nonneg (by linarith) (ee_nonneg _ _)
  nlinarith [mul_nonneg hE (sub_nonneg.2 hκ1)]

/-! Numerics -/

theorem numeric {ε r a κ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 20) (hrε : 20 * r ≤ ε)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 1 + 2 * r) (hκ1 : κ ≤ 1) (hκr : 1 - r ≤ κ) :
    1 - ε < 1 - (3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ)) / κ ∧
    1 - (3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ)) / κ < a / κ * a ∧
    a / κ * a < 1 + ε := by
  have hκ0 : 0 < κ := by linarith
  have hA : a * a ≤ 121 / 100 := by nlinarith
  have hA1 : 1 ≤ a * a := by nlinarith
  have hN : 3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ) =
      a * a * (3 * r + (a - 1) + (1 - κ)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hS0 : 0 ≤ 3 * r + (a - 1) + (1 - κ) := by linarith
    have hS : 3 * r + (a - 1) + (1 - κ) ≤ 6 * r := by linarith
    have h1 : a * a * (3 * r + (a - 1) + (1 - κ)) ≤ 121 / 100 * (6 * r) :=
      mul_le_mul hA hS hS0 (by norm_num)
    have hκ' : 19 / 20 ≤ κ := by linarith
    have h2 := mul_le_mul_of_nonneg_left hκ' (by linarith : (0:ℝ) ≤ ε)
    have h3 : (3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ)) / κ < ε := by
      rw [div_lt_iff₀ hκ0, hN]
      linarith
    linarith
  · have hpos : 0 < (3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ)) / κ := by
      apply div_pos _ hκ0
      rw [hN]
      exact mul_pos (by linarith) (by linarith)
    have h1 : 1 ≤ a / κ * a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
      linarith
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hκ0]
    have h4 : (1 + ε) * (1 - r) ≤ (1 + ε) * κ := mul_le_mul_of_nonneg_left hκr (by linarith)
    have h5 : (1 + 20 * r) * (1 - r) ≤ (1 + ε) * (1 - r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : a * a ≤ (1 + 2 * r) * (1 + 2 * r) := mul_le_mul ha2 ha2 (by linarith) (by linarith)
    have h7 : r * r ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hr1 hr0.le
    nlinarith

/-! Assembly -/

theorem part1 (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∃ fm fp : ℝ → ℝ, OMA.S_mo_245739.IsBandLimitedSandwich
      OMA.S_mo_245739.expNegOpen OMA.S_mo_245739.expNegClosed ε T fm fp := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min ε 1 / 20 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos (lt_min hε one_pos) (by norm_num)
  have hr1 : r ≤ 1 / 20 := by rw [hr]; have := min_le_right ε 1; linarith
  have hrε : 20 * r ≤ ε := by rw [hr]; have := min_le_left ε 1; linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 1 / r ^ 2 := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTdef]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, ∫ y in Icc (-r) r, fej T y = κ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, Real.exp r = a := ⟨_, rfl⟩
  have hκ1 : κ ≤ 1 := by
    rw [← hκ, ← integral_fej hT]
    exact setIntegral_le_integral (integrable_fej hT) (ae_of_all _ (fej_nonneg hT.le))
  have hκr : 1 - r ≤ κ := by
    have h := fej_tail hT hr0
    rw [hκ] at h
    have e : π * T * r = π / r := by
      rw [hTdef]; field_simp
    have h2 : 2 / (π * T * r) ≤ r := by
      rw [e, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    linarith
  have hκ0 : 0 < κ := by linarith
  have ha1 : 1 ≤ a := by rw [← ha]; exact Real.one_le_exp hr0.le
  have ha2 : a ≤ 1 + 2 * r := by
    rw [← ha]
    have h := Real.exp_bound_div_one_sub_of_interval' hr0 (by linarith)
    have h2 : 1 / (1 - r) ≤ 1 + 2 * r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hGMi : Integrable (GM T r a κ) := GM_integrable hT
  have hGi : Integrable (fun u => ee 0 u - GM T r a κ u) := (ee_integrable 0).sub hGMi
  have hPi : Integrable (fun u => a / κ * ee (-r) u) := (ee_integrable _).const_mul _
  obtain ⟨n1, n2, n3⟩ := numeric hr0 hr1 hrε ha1 ha2 hκ1 hκr
  have hIm : ∫ x, cv (fun u => ee 0 u - GM T r a κ u) (fej T) x =
      1 - (3 * r * (a * a) + (a - 1) * a * a + a * a * (1 - κ)) / κ := by
    rw [integral_cv hGi (integrable_fej hT), integral_fej hT, mul_one,
      integral_sub (ee_integrable 0) hGMi, ee_integral, GM_integral hT hr0 ha hκ, neg_zero,
      Real.exp_zero]
  have hIp : ∫ x, cv (fun u => a / κ * ee (-r) u) (fej T) x = a / κ * a := by
    rw [integral_cv hPi (integrable_fej hT), integral_fej hT, mul_one, integral_const_mul,
      ee_integral, neg_neg, ha]
  refine ⟨T, cv (fun u => ee 0 u - GM T r a κ u) (fej T), cv (fun u => a / κ * ee (-r) u) (fej T),
    ?_⟩
  refine ⟨cv_integrable hGi (integrable_fej hT), cv_integrable hPi (integrable_fej hT),
    bl_cv hGi hT, bl_cv hPi hT, fm_le hT hr0 ha hκ hκ0 hκ1, fp_ge hT hr0 ha hκ hκ0, ?_, ?_, ?_⟩
  · rw [hIm]; exact n1
  · rw [hIm, hIp]; exact n2
  · rw [hIp]; exact n3

/-! Mirror image -/

theorem expOpenNeg_eq (x : ℝ) :
    OMA.S_mo_245739.expOpenNeg x = OMA.S_mo_245739.expNegOpen (-x) := by
  unfold OMA.S_mo_245739.expOpenNeg OMA.S_mo_245739.expNegOpen
  by_cases hx : x < 0
  · rw [Set.indicator_of_mem (by simpa using hx), Set.indicator_of_mem (by simpa using hx), neg_neg]
  · rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_notMem (by simpa using hx)]

theorem expClosedNeg_eq (x : ℝ) :
    OMA.S_mo_245739.expClosedNeg x = OMA.S_mo_245739.expNegClosed (-x) := by
  unfold OMA.S_mo_245739.expClosedNeg OMA.S_mo_245739.expNegClosed
  by_cases hx : x ≤ 0
  · rw [Set.indicator_of_mem (by simpa using hx), Set.indicator_of_mem (by simpa using hx), neg_neg]
  · rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_notMem (by simpa using hx)]

theorem mirror {lo up lo' up' : ℝ → ℝ} {ε T : ℝ} {fm fp : ℝ → ℝ}
    (hlo : ∀ x, lo' x = lo (-x)) (hup : ∀ x, up' x = up (-x))
    (h : OMA.S_mo_245739.IsBandLimitedSandwich lo up ε T fm fp) :
    OMA.S_mo_245739.IsBandLimitedSandwich lo' up' ε T (fun x => fm (-x)) (fun x => fp (-x)) := by
  unfold OMA.S_mo_245739.IsBandLimitedSandwich at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hF : ∀ f : ℝ → ℝ, (∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => ((f x : ℝ) : ℂ)) t = 0) →
      ∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => ((f (-x) : ℝ) : ℂ)) t = 0 := by
    intro f hf t ht
    have e : 𝓕⁻ (fun x : ℝ => ((f x : ℝ) : ℂ)) t = 𝓕 (fun x : ℝ => ((f (-x) : ℝ) : ℂ)) t := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
    rw [← e, Real.fourierInv_eq_fourier_neg]
    exact hf (-t) (by rwa [abs_neg])
  have hI : ∀ f : ℝ → ℝ, ∫ x, f (-x) = ∫ x, f x := fun f => integral_neg_eq_self f volume
  refine ⟨h1.comp_neg, h2.comp_neg, hF fm h3, hF fp h4, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · rw [hlo]; exact h5 (-x)
  · rw [hup]; exact h6 (-x)
  · rw [hI fm]; exact h7
  · rw [hI fm, hI fp]; exact h8
  · rw [hI fp]; exact h9

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_245739.main := by
  intro ε hε
  obtain ⟨T, fm, fp, h⟩ := Sol.part1 ε hε
  exact ⟨⟨T, fm, fp, h⟩, ⟨T, _, _, Sol.mirror Sol.expOpenNeg_eq Sol.expClosedNeg_eq h⟩⟩
