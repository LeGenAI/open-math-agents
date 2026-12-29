import OMAStatements.S_mo_386737_c2

namespace OMA.S_mo_386737_c2

open MeasureTheory Filter Set
open scoped Topology

private lemma parameter_ne {p : ℂ} (hp : 0 < p.re) : p ≠ 0 := by
  intro h
  rw [h, Complex.zero_re] at hp
  linarith

private lemma cast_ne {x : ℝ} (hx : 0 < x) : (x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hx.ne'

-- The same kernels occur on the two half-lines, with different admissible exponents.
private noncomputable def K (m : ℤ) (p : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ m * Complex.exp (-p * x)

private lemma K_norm (m : ℤ) (p : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖K m p x‖ = x ^ m * Real.exp (-p.re * x) := by
  rw [K, norm_mul, norm_zpow, Complex.norm_of_nonneg hx, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma K_deriv (m : ℤ) (p : ℂ) (x : ℝ) (hx : (x : ℂ) ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (K m p) ((m : ℂ) * K (m - 1) p x - p * K m p x) x := by
  have h₁ := hasDerivAt_zpow m (x : ℂ) hx
  have h₂ := (hasDerivAt_const_mul (x := (x : ℂ)) (-p)).cexp
  refine (h₁.mul h₂).comp_ofReal.congr_deriv ?_
  unfold K
  ring

private lemma K_cont (m : ℤ) (p : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (K m p) (Ioi a) := by
  intro x hx
  exact (K_deriv m p x (Or.inl (cast_ne (lt_of_le_of_lt ha hx)))).continuousAt.continuousWithinAt

private lemma K_top (m : ℤ) {p : ℂ} (hp : 0 < p.re) :
    Tendsto (K m p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Tendsto.congr' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) p.re hp)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change x ^ (m : ℝ) * Real.exp (-p.re * x) = ‖K m p x‖
  rw [K_norm m p hx, Real.rpow_intCast]

private lemma K_int_zero (m : ℤ) (hm : 0 ≤ m) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (K m p) (Ioi 0) := by
  have hs : -1 < (m : ℝ) := lt_of_lt_of_le neg_one_lt_zero (Int.cast_nonneg hm)
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hp
  simp only [Real.rpow_one, Real.rpow_intCast] at h
  refine h.integrable.mono' ((K_cont m p le_rfl).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro x hx
  exact (K_norm m p (le_of_lt hx)).le

private lemma K_int_one (m : ℤ) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (K m p) (Ioi 1) := by
  have h : IntegrableOn (K (m.toNat : ℤ) p) (Ioi 1) :=
    (K_int_zero (m.toNat : ℤ) (by omega) hp).mono_set (Ioi_subset_Ioi zero_le_one)
  refine h.integrable.mono ((K_cont m p zero_le_one).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro x hx
  have hx₁ : 1 ≤ x := le_of_lt hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  rw [K_norm m p hx₀, K_norm _ p hx₀]
  have hm : m ≤ (m.toNat : ℤ) := by omega
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hx₁ hm) (Real.exp_pos _).le

private lemma K_step (a : ℝ) (m : ℤ) {p : ℂ} (hp : 0 < p.re)
    (hd : ∀ x ∈ Ici a, (x : ℂ) ≠ 0 ∨ 0 ≤ m)
    (hm : IntegrableOn (K m p) (Ioi a)) (hl : IntegrableOn (K (m - 1) p) (Ioi a)) :
    p * (∫ x in Ioi a, K m p x) =
      K m p a + (m : ℂ) * (∫ x in Ioi a, K (m - 1) p x) := by
  have h₁ := hl.integrable.const_mul (m : ℂ)
  have h₂ := hm.integrable.const_mul p
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (f := K m p)
    (f' := fun x => (m : ℂ) * K (m - 1) p x - p * K m p x)
    (fun x hx => K_deriv m p x (hd x hx)) (h₁.sub' h₂) (K_top m hp)
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at h
  linear_combination -h

private lemma moment_zero {p : ℂ} (hp : 0 < p.re) :
    (∫ x in Ioi 0, K 0 p x) = 1 / p := by
  have h : (-p).re < 0 := by
    rw [Complex.neg_re]
    linarith
  have he : K 0 p = fun x : ℝ => Complex.exp (-p * x) := by
    funext x
    rw [K, zpow_zero, one_mul]
  rw [he, integral_exp_mul_complex_Ioi h, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div_neg_eq]

private lemma moment_step (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    p * (∫ x in Ioi 0, K (↑(n + 1 : ℕ)) p x) =
      (↑(n + 1 : ℕ) : ℂ) * (∫ x in Ioi 0, K n p x) := by
  have h := K_step 0 (↑(n + 1 : ℕ)) hp (fun _ _ => Or.inr (by omega))
    (K_int_zero (↑(n + 1 : ℕ)) (by omega) hp)
    (K_int_zero ((↑(n + 1 : ℕ) : ℤ) - 1) (by omega) hp)
  have he : K (↑(n + 1 : ℕ)) p 0 = 0 := by
    rw [K, Complex.ofReal_zero, zpow_natCast, zero_pow (by omega : n + 1 ≠ 0), zero_mul]
  rw [he, zero_add, Int.cast_natCast, show (↑(n + 1 : ℕ) : ℤ) - 1 = n by omega] at h
  exact h

private lemma moment (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    (∫ x in Ioi 0, K n p x) = (n.factorial : ℂ) / p ^ (n + 1) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      using moment_zero hp
  | succ n ih =>
    apply mul_left_cancel₀ (parameter_ne hp)
    rw [moment_step n hp, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ p (n + 1)]
    have hp₀ := parameter_ne hp
    field_simp <;> ring

private lemma E_step (m : ℤ) {p : ℂ} (hp : 0 < p.re) :
    p * E m p = Complex.exp (-p) + (m : ℂ) * E (m - 1) p := by
  have h := K_step 1 m hp
    (fun _ hx => Or.inl (cast_ne (lt_of_lt_of_le zero_lt_one hx)))
    (K_int_one _ hp) (K_int_one _ hp)
  have he : K m p 1 = Complex.exp (-p) := by
    rw [K, Complex.ofReal_one, one_zpow, one_mul, mul_one]
  rw [he] at h
  exact h

private lemma fact_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private noncomputable def posSum (n : ℕ) (p : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), (n.factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 - r)

private lemma posSum_step (n : ℕ) {p : ℂ} (hp : p ≠ 0) :
    p * posSum (n + 1) p = (↑(n + 1 : ℕ) : ℂ) * posSum n p + 1 := by
  unfold posSum
  rw [Finset.sum_range_succ _ (n + 1), mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [show n + 1 + 1 - r = n + 1 - r + 1 by omega, pow_succ p (n + 1 - r),
      Nat.factorial_succ, Nat.cast_mul]
    have hf := fact_ne r
    field_simp <;> ring
  · rw [show n + 1 + 1 - (n + 1) = 1 by omega, pow_one, div_self (fact_ne (n + 1)),
      mul_div_cancel₀ _ hp]

private lemma E_pos (n : ℕ) (p : ℂ) (hp : 0 < p.re) :
    E n p = Complex.exp (-p) * posSum n p := by
  induction n with
  | zero =>
    apply mul_left_cancel₀ (parameter_ne hp)
    rw [Nat.cast_zero, E_step 0 hp, Int.cast_zero, zero_mul, add_zero]
    have h : posSum 0 p = 1 / p := by
      simp only [posSum, zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
        div_one, Nat.sub_zero, pow_one]
    rw [h, ← mul_assoc, mul_comm p, mul_assoc, mul_div_cancel₀ _ (parameter_ne hp), mul_one]
  | succ n ih =>
    apply mul_left_cancel₀ (parameter_ne hp)
    rw [E_step _ hp, show (↑(n + 1 : ℕ) : ℤ) - 1 = n by omega, Int.cast_natCast, ih]
    rw [← mul_assoc p, mul_comm p, mul_assoc _ p, posSum_step n (parameter_ne hp)]
    ring

private noncomputable def negSum (n : ℕ) (p : ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, (-p) ^ r * ((n - 1 - r).factorial : ℂ)

private lemma negSum_step (n : ℕ) (p : ℂ) :
    negSum (n + 1) p = (-p) * negSum n p + (n.factorial : ℂ) := by
  unfold negSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
  · intro r _
    rw [show n + 1 - 1 - (r + 1) = n - 1 - r by omega, pow_succ]
    ring
  · rw [pow_zero, one_mul, show n + 1 - 1 - 0 = n by omega]

private lemma E_down (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    E (-(↑(n + 1 : ℕ) : ℤ) - 1) p =
      (Complex.exp (-p) + (-p) * E (-(n : ℤ) - 1) p) / (↑(n + 1 : ℕ) : ℂ) := by
  have h := E_step (-(↑(n + 1 : ℕ) : ℤ)) hp
  rw [Int.cast_neg, Int.cast_natCast] at h
  rw [show -(n : ℤ) - 1 = -(↑(n + 1 : ℕ) : ℤ) by omega]
  have hn : (↑(n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply (eq_div_iff hn).mpr
  linear_combination h

private lemma E_neg (n : ℕ) (p : ℂ) (hp : 0 < p.re) :
    E (-(n : ℤ) - 1) p = (-p) ^ n / (n.factorial : ℂ) * E (-1) p +
      Complex.exp (-p) / (n.factorial : ℂ) * negSum n p := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_sub, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, negSum, Finset.sum_range_zero, mul_zero, add_zero]
  | succ n ih =>
    rw [E_down n hp, ih, negSum_step, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h₁ := fact_ne n
    have h₂ : (↑(n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp <;> ring

-- Integrate a finite expansion whose equality is only needed on the open half-line.
private lemma combine (t : ℝ) (f : ℝ → ℂ) (s : Finset ℕ) (u : ℕ → ℝ → ℂ)
    (he : ∀ x : ℝ, t < x → f x = ∑ i ∈ s, u i x)
    (hi : ∀ i, IntegrableOn (u i) (Ioi t)) :
    IntegrableOn f (Ioi t) ∧
      (∫ x in Ioi t, f x) = ∑ i ∈ s, ∫ x in Ioi t, u i x := by
  have h : IntegrableOn (fun x => ∑ i ∈ s, u i x) (Ioi t) :=
    integrable_finsetSum s (f := u) (fun i _ => (hi i).integrable)
  refine ⟨h.congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioi, ?_⟩
  exact (setIntegral_congr_fun measurableSet_Ioi
    (show EqOn f (fun x => ∑ i ∈ s, u i x) (Ioi t) from fun x hx => he x hx)).trans
    (integral_finsetSum s (f := u) (fun i _ => (hi i).integrable))

private noncomputable def coeff (u v : ℕ) (a b c d : ℂ) (i j : ℕ) : ℂ :=
  (u.choose i : ℂ) * (v.choose j : ℂ) * (b ^ (u - i) * d ^ (v - j)) * a ^ i * c ^ j

private noncomputable def polyK (u v : ℕ) (a b c d : ℂ) (m : ℤ) (p : ℂ) (x : ℝ) : ℂ :=
  (a * (x : ℂ) + b) ^ u * (c * (x : ℂ) + d) ^ v * K m p x

private lemma poly_expand (u v : ℕ) (a b c d : ℂ) (m : ℤ) (p : ℂ) (x : ℝ) (hx : 0 < x) :
    polyK u v a b c d m p x =
      ∑ i ∈ Finset.range (u + 1), ∑ j ∈ Finset.range (v + 1),
        coeff u v a b c d i j * K (m + i + j) p x := by
  rw [polyK, add_pow, add_pow, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff, K, mul_pow, zpow_add₀ (cast_ne hx), zpow_natCast]
  ring

private lemma poly_integral (t : ℝ) (ht : 0 ≤ t) (u v : ℕ) (a b c d : ℂ) (m : ℤ) (p : ℂ)
    (hi : ∀ i j : ℕ, IntegrableOn (K (m + i + j) p) (Ioi t)) :
    IntegrableOn (polyK u v a b c d m p) (Ioi t) ∧
      (∫ x in Ioi t, polyK u v a b c d m p x) =
        ∑ i ∈ Finset.range (u + 1), ∑ j ∈ Finset.range (v + 1),
          coeff u v a b c d i j * (∫ x in Ioi t, K (m + i + j) p x) := by
  let f (i j : ℕ) (x : ℝ) := coeff u v a b c d i j * K (m + i + j) p x
  have hf (i j : ℕ) : IntegrableOn (f i j) (Ioi t) :=
    (hi i j).integrable.const_mul (coeff u v a b c d i j)
  have h := combine t (polyK u v a b c d m p) (Finset.range (u + 1))
    (fun i x => ∑ j ∈ Finset.range (v + 1), f i j x)
    (fun x hx => poly_expand u v a b c d m p x (lt_of_le_of_lt ht hx))
    (fun i => integrable_finsetSum (Finset.range (v + 1)) (f := f i)
      (fun j _ => (hf i j).integrable))
  refine ⟨h.1, h.2.trans (Finset.sum_congr rfl ?_)⟩
  intro i _
  refine (integral_finsetSum (Finset.range (v + 1)) (f := f i)
    (fun j _ => (hf i j).integrable)).trans (Finset.sum_congr rfl ?_)
  intro j _
  exact integral_const_mul (coeff u v a b c d i j) (K (m + i + j) p)

private lemma g_poly (ν k α : ℕ) (p : ℂ) :
    g ν k α p = polyK ν k 1 1 2 1 α p := by
  funext x
  simp only [g, polyK, K, one_mul, zpow_natCast, mul_assoc]

private lemma basic_expansion (ν k α : ℕ) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (g ν k α p) (Ioi 0) ∧
      L ν k α p = ∑ i ∈ Finset.range (ν + 1), ∑ j ∈ Finset.range (k + 1),
        (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
          ((i + j + α).factorial : ℂ) / p ^ (i + j + α + 1) := by
  have h := poly_integral 0 le_rfl ν k 1 1 2 1 α p
    (fun i j => K_int_zero ((α : ℤ) + i + j) (by omega) hp)
  unfold L
  rw [g_poly]
  refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [show (α : ℤ) + i + j = ↑(i + j + α : ℕ) by omega, moment _ hp]
  simp only [coeff, one_pow, mul_one, mul_div_assoc]

private lemma shift_cast (x : ℝ) : (↑(x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by
  rw [Complex.ofReal_add, Complex.ofReal_one]

private lemma twice_cast (x : ℝ) : (↑(2 * x + 1 : ℝ) : ℂ) = 2 * (x : ℂ) + 1 := by
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma shift_ne {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + 1 ≠ 0 := by
  rw [← shift_cast]
  exact cast_ne (by linarith)

private lemma twice_ne {x : ℝ} (hx : 0 ≤ x) : 2 * (x : ℂ) + 1 ≠ 0 := by
  rw [← twice_cast]
  exact cast_ne (by linarith)

private noncomputable def factor (ν k : ℤ) (p : ℂ) (x : ℝ) : ℂ :=
  ((x : ℂ) + 1) ^ ν * (2 * (x : ℂ) + 1) ^ k * Complex.exp (-p * x)

private lemma factor_ne (ν k : ℤ) (p : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    factor ν k p x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero ν (shift_ne hx)) (zpow_ne_zero k (twice_ne hx)))
    (Complex.exp_ne_zero _)

private lemma factor_cont (ν k : ℤ) (p : ℂ) :
    ContinuousOn (factor ν k p) (Ici 0) := by
  have h₁ : ContinuousOn (fun x : ℝ => (x : ℂ) + 1) (Ici 0) := by fun_prop
  have h₂ : ContinuousOn (fun x : ℝ => 2 * (x : ℂ) + 1) (Ici 0) := by fun_prop
  have h₃ : ContinuousOn (fun x : ℝ => Complex.exp (-p * x)) (Ici 0) := by fun_prop
  exact ((h₁.zpow₀ ν (fun _ hx => Or.inl (shift_ne hx))).mul
    (h₂.zpow₀ k (fun _ hx => Or.inl (twice_ne hx)))).mul h₃

private lemma g_factor (ν k α : ℤ) (p : ℂ) (x : ℝ) :
    g ν k α p x = (x : ℂ) ^ α * factor ν k p x := by
  unfold g factor
  ring

private lemma g_cont (ν k α : ℤ) (p : ℂ) : ContinuousOn (g ν k α p) (Ioi 0) := by
  rw [show g ν k α p = (fun x : ℝ => (x : ℂ) ^ α * factor ν k p x) from
    funext (g_factor ν k α p)]
  have h : ContinuousOn (fun x : ℝ => (x : ℂ)) (Ioi 0) := Complex.continuous_ofReal.continuousOn
  exact (h.zpow₀ α (fun _ hx => Or.inl (cast_ne hx))).mul
    ((factor_cont ν k p).mono Ioi_subset_Ici_self)

private lemma power_bound (z : ℂ) (hz : 1 ≤ ‖z‖) (m : ℤ) :
    ‖z ^ m‖ ≤ ‖z ^ (m.toNat : ℤ)‖ := by
  rw [norm_zpow, norm_zpow]
  exact zpow_le_zpow_right₀ hz (by omega : m ≤ (m.toNat : ℤ))

private lemma g_bound (ν k α : ℤ) (p : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖g ν k α p x‖ ≤ ‖g ν.toNat k.toNat α p x‖ := by
  have h₁ : 1 ≤ ‖(x : ℂ) + 1‖ := by
    rw [← shift_cast, Complex.norm_of_nonneg (by linarith : 0 ≤ x + 1)]
    linarith
  have h₂ : 1 ≤ ‖2 * (x : ℂ) + 1‖ := by
    rw [← twice_cast, Complex.norm_of_nonneg (by linarith : 0 ≤ 2 * x + 1)]
    linarith
  simp only [g, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (power_bound _ h₁ ν) (power_bound _ h₂ k) (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)

private lemma g_integrable (ν k : ℤ) (α : ℕ) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (g ν k α p) (Ioi 0) := by
  have h := (basic_expansion ν.toNat k.toNat α hp).1
  refine h.integrable.mono ((g_cont ν k α p).aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx => g_bound ν k α p (le_of_lt hx)

-- Division by the continuous nonvanishing factor is harmless on this bounded interval.
private lemma exponent_nonneg (ν k α : ℤ) (p : ℂ)
    (h : IntegrableOn (g ν k α p) (Ioi 0)) : 0 ≤ α := by
  have h₀ : IntegrableOn (g ν k α p) (Ioo 0 1) := h.mono_set Ioo_subset_Ioi_self
  have hf : ContinuousOn (factor ν k p) (Icc 0 1) :=
    (factor_cont ν k p).mono Icc_subset_Ici_self
  have hc : ContinuousOn (fun x => (factor ν k p x)⁻¹) (Icc 0 1) :=
    hf.inv₀ (fun _ hx => factor_ne ν k p hx.1)
  have h₁ := h₀.mul_continuousOn_of_subset hc measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hn : IntegrableOn (fun x => ‖g ν k α p x * (factor ν k p x)⁻¹‖) (Ioo 0 1) :=
    h₁.integrable.norm
  have hi : IntegrableOn (fun x : ℝ => x ^ (α : ℝ)) (Ioo 0 1) := by
    refine hn.congr_fun ?_ measurableSet_Ioo
    intro x hx
    change ‖g ν k α p x * (factor ν k p x)⁻¹‖ = x ^ (α : ℝ)
    rw [g_factor, mul_inv_cancel_right₀ (factor_ne ν k p hx.1.le), norm_zpow,
      Complex.norm_of_nonneg hx.1.le, Real.rpow_intCast]
  have ht : (-1 : ℤ) < α := by
    apply (Int.cast_lt (R := ℝ)).mp
    rw [Int.cast_neg, Int.cast_one]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hi
  omega

private lemma g_iff (ν k α : ℤ) (p : ℂ) (hp : 0 < p.re) :
    IntegrableOn (g ν k α p) (Ioi 0) ↔ 0 ≤ α := by
  refine ⟨exponent_nonneg ν k α p, fun h => ?_⟩
  rw [show α = (α.toNat : ℤ) by omega]
  exact g_integrable ν k α.toNat hp

private lemma poly_one (u v : ℕ) (a b c d : ℂ) (m : ℤ) {p : ℂ} (hp : 0 < p.re) :
    (∫ x in Ioi 1, polyK u v a b c d m p x) =
      ∑ i ∈ Finset.range (u + 1), ∑ j ∈ Finset.range (v + 1),
        coeff u v a b c d i j * E (m + i + j) p :=
  (poly_integral 1 zero_le_one u v a b c d m p (fun _ _ => K_int_one _ hp)).2

private lemma shift_integral (f : ℝ → ℂ) :
    (∫ x : ℝ in Ioi 0, f (x + 1)) = ∫ x in Ioi 1, f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi (1 : ℝ)).indicator f) 1]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Ioi (0 : ℝ)
  · have h' : x + 1 ∈ Ioi (1 : ℝ) := by
      rw [mem_Ioi] at h ⊢
      linarith
    rw [indicator_of_mem h, indicator_of_mem h']
  · have h' : x + 1 ∉ Ioi (1 : ℝ) := by
      rw [notMem_Ioi] at h ⊢
      linarith
    rw [indicator_of_notMem h, indicator_of_notMem h']

private lemma twice_integral (f : ℝ → ℂ) :
    (∫ x : ℝ in Ioi 0, f (2 * x + 1)) = (2 : ℂ)⁻¹ * ∫ x in Ioi 1, f x := by
  have h := integral_comp_mul_left_Ioi (fun y => f (y + 1)) 0 (b := 2) zero_lt_two
  rw [mul_zero, shift_integral f, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at h
  exact h

private lemma g_shift (ν : ℤ) (k α : ℕ) (p : ℂ) :
    g ν k α p = fun x => Complex.exp p * polyK α k 1 (-1) 2 (-1) ν p (x + 1) := by
  funext x
  have he : Complex.exp (-p * (x : ℂ)) =
      Complex.exp p * Complex.exp (-p * ((x : ℂ) + 1)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [g, polyK, K, shift_cast, zpow_natCast, one_mul]
  rw [he, show (x : ℂ) + 1 + -1 = x by ring,
    show 2 * ((x : ℂ) + 1) + -1 = 2 * (x : ℂ) + 1 by ring]
  ring

private lemma formula_A (ν : ℤ) (k α : ℕ) (p : ℂ) (hp : 0 < p.re) :
    L ν k α p = A ν k α p := by
  rw [L, g_shift, integral_const_mul, shift_integral (polyK α k 1 (-1) 2 (-1) ν p),
    poly_one α k 1 (-1) 2 (-1) ν hp]
  simp only [A, coeff, one_pow, mul_one, pow_add]

private lemma g_twice (ν : ℕ) (k : ℤ) (α : ℕ) (p : ℂ) :
    g ν k α p = fun x => Complex.exp (p / 2) / 2 ^ (α + ν) *
      polyK α ν 1 (-1) 1 1 k (p / 2) (2 * x + 1) := by
  funext x
  have he : Complex.exp (-p * (x : ℂ)) =
      Complex.exp (p / 2) * Complex.exp (-(p / 2) * (2 * (x : ℂ) + 1)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [g, polyK, K, twice_cast, zpow_natCast, one_mul]
  rw [he, show 2 * (x : ℂ) + 1 + -1 = 2 * (x : ℂ) by ring,
    show 2 * (x : ℂ) + 1 + 1 = 2 * ((x : ℂ) + 1) by ring,
    mul_pow (2 : ℂ) (x : ℂ), mul_pow (2 : ℂ) ((x : ℂ) + 1), pow_add]
  field_simp <;> ring

private lemma formula_B (ν : ℕ) (k : ℤ) (α : ℕ) (p : ℂ) (hp : 0 < p.re) :
    L ν k α p = B ν k α p := by
  have hp' : 0 < (p / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hp zero_lt_two
  rw [L, g_twice, integral_const_mul, twice_integral (polyK α ν 1 (-1) 1 1 k (p / 2)),
    poly_one α ν 1 (-1) 1 1 k hp']
  simp only [B, coeff, one_pow, mul_one]
  rw [← mul_assoc, ← div_eq_mul_inv, div_div, pow_succ (2 : ℂ) (α + ν)]

-- Expand the identity 2(x+1) - (2x+1) = 1 before splitting the range.
private noncomputable def splitCoeff (a b m : ℕ) : ℂ :=
  ((a + b - 1).choose m : ℂ) * 2 ^ m * (-1) ^ (a + b - 1 - m)

private lemma split_term (a b α m : ℕ) (p : ℂ) (x : ℝ) (hx : 0 < x) (hm : m < a + b) :
    (2 * ((x : ℂ) + 1)) ^ m * ((-1) * (2 * (x : ℂ) + 1)) ^ (a + b - 1 - m) *
        ((a + b - 1).choose m : ℂ) * g (-(a : ℤ)) (-(b : ℤ)) α p x =
      splitCoeff a b m * g ((m : ℤ) - a) ((a : ℤ) - 1 - m) α p x := by
  have h₁ : (m : ℤ) - a = -(a : ℤ) + m := by omega
  have h₂ : (a : ℤ) - 1 - m = -(b : ℤ) + ↑(a + b - 1 - m : ℕ) := by omega
  unfold splitCoeff g
  rw [h₁, h₂, zpow_add₀ (shift_ne hx.le), zpow_add₀ (twice_ne hx.le),
    mul_pow (2 : ℂ), mul_pow (-1 : ℂ)]
  simp only [zpow_natCast]
  ring

private lemma split_pointwise (a b α : ℕ) (p : ℂ) (ha : 1 ≤ a) (x : ℝ) (hx : 0 < x) :
    g (-(a : ℤ)) (-(b : ℤ)) α p x =
      ∑ m ∈ Finset.range (a + b),
        splitCoeff a b m * g ((m : ℤ) - a) ((a : ℤ) - 1 - m) α p x := by
  calc
    _ = (2 * ((x : ℂ) + 1) + (-1) * (2 * (x : ℂ) + 1)) ^ (a + b - 1) *
        g (-(a : ℤ)) (-(b : ℤ)) α p x := by
      rw [show 2 * ((x : ℂ) + 1) + (-1) * (2 * (x : ℂ) + 1) = 1 by ring, one_pow, one_mul]
    _ = _ := by
      rw [add_pow, show a + b - 1 + 1 = a + b by omega, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm => split_term a b α m p x hx (Finset.mem_range.mp hm)

private lemma split_transform (a b α : ℕ) {p : ℂ} (ha : 1 ≤ a) (hp : 0 < p.re) :
    L (-(a : ℤ)) (-(b : ℤ)) α p =
      ∑ m ∈ Finset.range (a + b),
        splitCoeff a b m * L ((m : ℤ) - a) ((a : ℤ) - 1 - m) α p := by
  let f (m : ℕ) (x : ℝ) := splitCoeff a b m * g ((m : ℤ) - a) ((a : ℤ) - 1 - m) α p x
  have hi (m : ℕ) : IntegrableOn (f m) (Ioi 0) :=
    (g_integrable ((m : ℤ) - a) ((a : ℤ) - 1 - m) α hp).integrable.const_mul (splitCoeff a b m)
  have h := combine 0 (g (-(a : ℤ)) (-(b : ℤ)) α p) (Finset.range (a + b)) f
    (split_pointwise a b α p ha) hi
  refine h.2.trans (Finset.sum_congr rfl fun m _ => ?_)
  exact integral_const_mul (splitCoeff a b m) (g ((m : ℤ) - a) ((a : ℤ) - 1 - m) α p)

private lemma formula_mixed (a b α : ℕ) (p : ℂ) (ha : 1 ≤ a) (_hb : 1 ≤ b) (hp : 0 < p.re) :
    L (-(a : ℤ)) (-(b : ℤ)) α p =
      (∑ m ∈ Finset.range a, splitCoeff a b m * A ((m : ℤ) - a) (a - 1 - m) α p) +
      ∑ m ∈ Finset.Ico a (a + b), splitCoeff a b m * B (m - a) ((a : ℤ) - 1 - m) α p := by
  rw [split_transform a b α ha hp, ← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ a + b)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro m hm
    have h := Finset.mem_range.mp hm
    rw [show (a : ℤ) - 1 - m = ↑(a - 1 - m : ℕ) by omega, formula_A _ _ _ p hp]
  · intro m hm
    have h := (Finset.mem_Ico.mp hm).1
    rw [show (m : ℤ) - a = ↑(m - a : ℕ) by omega, formula_B _ _ _ p hp]

theorem main_proof :
    (∀ (ν k α : ℤ) (p : ℂ), 0 < p.re →
      (IntegrableOn (g ν k α p) (Set.Ioi 0) ↔ 0 ≤ α)) ∧
    (∀ (ν k α : ℕ) (p : ℂ), 0 < p.re →
      L ν k α p = ∑ i ∈ Finset.range (ν + 1), ∑ j ∈ Finset.range (k + 1),
        (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
          ((i + j + α).factorial : ℂ) / p ^ (i + j + α + 1)) ∧
    (∀ (ν : ℤ) (k α : ℕ) (p : ℂ), 0 < p.re → L ν k α p = A ν k α p) ∧
    (∀ (ν : ℕ) (k : ℤ) (α : ℕ) (p : ℂ), 0 < p.re → L ν k α p = B ν k α p) ∧
    (∀ (a b α : ℕ) (p : ℂ), 1 ≤ a → 1 ≤ b → 0 < p.re →
      L (-(a : ℤ)) (-(b : ℤ)) α p =
        (∑ m ∈ Finset.range a, ((a + b - 1).choose m : ℂ) * 2 ^ m * (-1) ^ (a + b - 1 - m) *
          A ((m : ℤ) - a) (a - 1 - m) α p) +
        ∑ m ∈ Finset.Ico a (a + b), ((a + b - 1).choose m : ℂ) * 2 ^ m *
          (-1) ^ (a + b - 1 - m) * B (m - a) ((a : ℤ) - 1 - m) α p) ∧
    (∀ (n : ℕ) (p : ℂ), 0 < p.re →
      E n p = Complex.exp (-p) *
        ∑ r ∈ Finset.range (n + 1), (n.factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 - r)) ∧
    (∀ (n : ℕ) (p : ℂ), 0 < p.re →
      E (-(n : ℤ) - 1) p = (-p) ^ n / (n.factorial : ℂ) * E (-1) p +
        Complex.exp (-p) / (n.factorial : ℂ) *
          ∑ r ∈ Finset.range n, (-p) ^ r * ((n - 1 - r).factorial : ℂ)) := by
  exact ⟨g_iff, fun ν k α _ hp => (basic_expansion ν k α hp).2, formula_A, formula_B,
    formula_mixed, E_pos, E_neg⟩

end OMA.S_mo_386737_c2

theorem OMA.solution : type_of% @OMA.S_mo_386737_c2.main := OMA.S_mo_386737_c2.main_proof
