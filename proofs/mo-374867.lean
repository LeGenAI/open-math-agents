import OMAStatements.S_mo_374867
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

namespace PeriodicSobolevProof

open OMA.S_mo_374867
open MeasureTheory Filter Set Topology
open scoped BigOperators

noncomputable section

private abbrev Domain (n : ℕ) := Fin n → ℝ
private abbrev Frequency (n : ℕ) := Fin n → ℤ

private def freqSq {n : ℕ} (k : Frequency n) : ℝ := ∑ i, (k i : ℝ) ^ 2

private theorem freqSq_nonneg {n : ℕ} (k : Frequency n) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem coord_sq_le {n : ℕ} (k : Frequency n) (i : Fin n) : (k i : ℝ) ^ 2 ≤ freqSq k :=
  Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

private theorem one_le_base {n : ℕ} (k : Frequency n) : 1 ≤ 1 + freqSq k := by
  linarith [freqSq_nonneg k]

private theorem weight_pos {n : ℕ} (j : ℕ) (k : Frequency n) : 0 < hsWeight n j k :=
  pow_pos ((zero_lt_one : (0 : ℝ) < 1).trans_le (one_le_base k)) _

private theorem weight_add {n : ℕ} (s d : ℕ) (k : Frequency n) :
    hsWeight n (s + d) k = hsWeight n s k * hsWeight n d k := by
  change (1 + freqSq k) ^ (s + d) = _
  exact pow_add _ _ _

private theorem summable_coordinate_prod (g : ℤ → ℝ) (hg : Summable g)
    (hg₀ : ∀ z, 0 ≤ g z) (n : ℕ) : Summable (fun k : Frequency n => ∏ i, g (k i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e : (Frequency (n + 1)) ≃ ℤ × (Frequency n) :=
      { toFun := fun k => (k 0, Fin.tail k)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail
        right_inv := fun p => by simp }
    have h := hg.mul_of_nonneg ih hg₀ (fun k => Finset.prod_nonneg fun _ _ => hg₀ _)
    simpa only [e, Function.comp_def, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.tail] using
      (e.summable_iff.mpr h)

private theorem lattice_summable (n : ℕ) (hn : 0 < n) :
    Summable (fun k : Frequency n => (hsWeight n (n / 2 + 1) k)⁻¹) := by
  let d := n / 2 + 1
  let b : ℝ := (d : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (n : ℝ) < 2 * (d : ℝ) := by
    have h : n < 2 * d := by dsimp [d]; omega
    exact_mod_cast h
  have hb : 1 < 2 * b := by
    have h : (1 / 2 : ℝ) < b := (lt_div_iff₀ hn').2 (by linarith)
    linarith
  have hb₀ : 0 ≤ b := by linarith
  let g : ℤ → ℝ := fun z => (1 + (z : ℝ) ^ 2) ^ (-b)
  let h : ℤ → ℝ := fun z => if z = 0 then 1 else |(z : ℝ)| ^ (-(2 * b))
  have hs : Summable h := by
    refine (Real.summable_abs_int_rpow hb).congr_cofinite ?_
    filter_upwards [eventually_cofinite_ne (0 : ℤ)] with z hz
    simp only [h, if_neg hz]
  have hg₀ (z : ℤ) : 0 ≤ g z := Real.rpow_nonneg (by positivity) _
  have hg : Summable g := by
    refine Summable.of_nonneg_of_le hg₀ (fun z => ?_) hs
    by_cases hz : z = 0
    · simp [hz, h, g]
    have hz' : 0 < |(z : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
    calc
      g z ≤ (|(z : ℝ)| ^ (2 : ℕ)) ^ (-b) := by
        apply Real.rpow_le_rpow_of_nonpos (pow_pos hz' _) ?_ (neg_nonpos.mpr hb₀)
        rw [sq_abs]
        linarith
      _ = h z := by
        change _ = if z = 0 then 1 else |(z : ℝ)| ^ (-(2 * b))
        rw [if_neg hz, ← Real.rpow_natCast_mul (abs_nonneg ((z : ℝ))) 2]
        congr 1 <;> norm_num <;> ring
  refine Summable.of_nonneg_of_le (fun k => (inv_pos.mpr (weight_pos d k)).le)
    (fun k => ?_) (summable_coordinate_prod g hg hg₀ n)
  change ((1 + freqSq k) ^ d)⁻¹ ≤ _
  have hbase : 0 < 1 + freqSq k := zero_lt_one.trans_le (one_le_base k)
  calc
    ((1 + freqSq k) ^ d)⁻¹ = ((1 + freqSq k) ^ (-b)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hbase.le, ← Real.rpow_mul_natCast hbase.le]
      congr 1
      dsimp [b]
      field_simp [hn'.ne'] <;> ring
    _ = ∏ _ : Fin n, (1 + freqSq k) ^ (-b) := by simp
    _ ≤ ∏ i : Fin n, g (k i) := by
      refine Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hbase.le _) (fun i _ => ?_)
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add (le_refl 1) (coord_sq_le k i)) (neg_nonpos.mpr hb₀)

private def phase {n : ℕ} (k : Frequency n) : Domain n →L[ℝ] ℂ :=
  ∑ i : Fin n, (Complex.I * (k i : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

private theorem phase_apply {n : ℕ} (k : Frequency n) (x : Domain n) :
    phase k x = Complex.I * ∑ i : Fin n, (k i : ℂ) * (x i : ℂ) := by
  simp only [phase, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem mode_eq_exp {n : ℕ} (k : Frequency n) (x : Domain n) :
    fourierMode n k x = Complex.exp (phase k x) := by
  rw [phase_apply, fourierMode]

private theorem mode_norm {n : ℕ} (k : Frequency n) (x : Domain n) : ‖fourierMode n k x‖ = 1 := by
  have hcast : (↑(∑ i : Fin n, (k i : ℝ) * x i) : ℂ) =
      ∑ i : Fin n, (k i : ℂ) * (x i : ℂ) := by push_cast <;> rfl
  rw [fourierMode, ← hcast, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem phase_bound {n : ℕ} (k : Frequency n) (v : Domain n) :
    ‖phase k v‖ ≤ ((n : ℝ) * Real.sqrt (1 + freqSq k)) * ‖v‖ := by
  rw [phase_apply, norm_mul, Complex.norm_I, one_mul]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i : Fin n, ‖(k i : ℂ) * (v i : ℂ)‖)
        ≤ ∑ _ : Fin n, Real.sqrt (1 + freqSq k) * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_intCast, Complex.norm_real]
      apply mul_le_mul
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [coord_sq_le k i])
      · exact norm_le_pi_norm v i
      · exact norm_nonneg _
      · exact Real.sqrt_nonneg _
    _ = _ := by simp [mul_assoc]

private theorem exp_smooth {n : ℕ} (L : Domain n →L[ℝ] ℂ) (a : ℂ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun x => a * Complex.exp (L x)) :=
  contDiff_const.mul L.contDiff.cexp

private theorem term_smooth {n : ℕ} (k : Frequency n) (a : ℂ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun x => a * fourierMode n k x) := by
  simp only [mode_eq_exp]
  exact exp_smooth (phase k) a r

private theorem exp_deriv_apply {n : ℕ} (L : Domain n →L[ℝ] ℂ) (a : ℂ) (j : ℕ)
    (x : Domain n) (v : Fin j → Domain n) :
    iteratedFDeriv ℝ j (fun y => a * Complex.exp (L y)) x v =
      (a * ∏ i, L (v i)) * Complex.exp (L x) := by
  induction j generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    have hd : DifferentiableAt ℝ
        (iteratedFDeriv ℝ j (fun y => a * Complex.exp (L y))) x :=
      (exp_smooth L a (⊤ : ℕ∞)).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply hd]
    have heq : (fun y => iteratedFDeriv ℝ j (fun z => a * Complex.exp (L z)) y (Fin.tail v)) =
        (fun y => (a * ∏ i, L (Fin.tail v i)) * Complex.exp (L y)) :=
      funext fun y => ih y (Fin.tail v)
    rw [heq, (L.hasFDerivAt.cexp.const_mul (a * ∏ i, L (Fin.tail v i))).fderiv]
    simp only [smul_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]
    ring

private theorem term_deriv_apply {n : ℕ} (k : Frequency n) (a : ℂ) (j : ℕ)
    (x : Domain n) (v : Fin j → Domain n) :
    iteratedFDeriv ℝ j (fun y => a * fourierMode n k y) x v =
      (a * ∏ i, phase k (v i)) * fourierMode n k x := by
  simp only [mode_eq_exp]
  exact exp_deriv_apply (phase k) a j x v

private theorem term_deriv_bound {n : ℕ} (hn : 0 < n) (k : Frequency n) (a : ℂ) {j s : ℕ}
    (hj : j ≤ s) (x : Domain n) :
    ‖iteratedFDeriv ℝ j (fun y => a * fourierMode n k y) x‖ ≤
      (n : ℝ) ^ s * (Real.sqrt (hsWeight n s k) * ‖a‖) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt : 1 ≤ Real.sqrt (1 + freqSq k) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_base k)
  let B := (n : ℝ) * Real.sqrt (1 + freqSq k)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hn₁ hsqrt
  have hjbound : ‖iteratedFDeriv ℝ j (fun y => a * fourierMode n k y) x‖ ≤
      ‖a‖ * B ^ j := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)) fun v => ?_
    rw [term_deriv_apply, norm_mul, mode_norm, mul_one, norm_mul, norm_prod]
    calc
      ‖a‖ * ∏ i, ‖phase k (v i)‖ ≤ ‖a‖ * ∏ i, B * ‖v i‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => phase_bound k (v i)))
          (norm_nonneg _)
      _ = _ := by rw [Finset.prod_mul_distrib, Fin.prod_const, mul_assoc]
  have hc : B ^ s = (n : ℝ) ^ s * Real.sqrt (hsWeight n s k) := by
    have hbase : 0 ≤ 1 + freqSq k := zero_le_one.trans (one_le_base k)
    have hsq : (Real.sqrt (1 + freqSq k) ^ s) ^ 2 = (1 + freqSq k) ^ s := by
      rw [← pow_mul, Nat.mul_comm s 2, pow_mul, Real.sq_sqrt hbase]
    have hroot : Real.sqrt (hsWeight n s k) = Real.sqrt (1 + freqSq k) ^ s := by
      change Real.sqrt ((1 + freqSq k) ^ s) = _
      rw [← hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
    change ((n : ℝ) * Real.sqrt (1 + freqSq k)) ^ s = _
    rw [mul_pow, hroot]
  calc
    _ ≤ ‖a‖ * B ^ j := hjbound
    _ ≤ ‖a‖ * B ^ s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) (norm_nonneg _)
    _ = _ := by rw [hc]; ring

private theorem weight_factor {n s d : ℕ} (u : Frequency n → ℂ) (k : Frequency n) :
    Real.sqrt (hsWeight n s k) * ‖u k‖ =
      Real.sqrt (hsWeight n (s + d) k * ‖u k‖ ^ 2) *
        Real.sqrt ((hsWeight n d k)⁻¹) := by
  rw [← Real.sqrt_mul (mul_nonneg (weight_pos _ _).le (sq_nonneg _)),
    weight_add]
  have he :
      hsWeight n s k * hsWeight n d k * ‖u k‖ ^ 2 * (hsWeight n d k)⁻¹ =
      hsWeight n s k * ‖u k‖ ^ 2 := by
    field_simp [(weight_pos d k).ne'] <;> ring
  rw [he, Real.sqrt_mul (weight_pos _ _).le, Real.sqrt_sq (norm_nonneg _)]

private theorem summable_weighted_norm {n s : ℕ} (hn : 0 < n) {u : Frequency n → ℂ}
    (hu : InHs n (s + n / 2 + 1) u) :
    Summable (fun k => Real.sqrt (hsWeight n s k) * ‖u k‖) := by
  let d := n / 2 + 1
  have hA : Summable (fun k => hsWeight n (s + d) k * ‖u k‖ ^ 2) := by
    simpa only [InHs, d, Nat.add_assoc] using hu
  have hB := lattice_summable n hn
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((hA.add hB).mul_left (1 / 2))
  rw [weight_factor (d := d)]
  have h₁ := Real.sq_sqrt (mul_nonneg (weight_pos (s + d) k).le (sq_nonneg ‖u k‖))
  have h₂ := Real.sq_sqrt (inv_nonneg.mpr (weight_pos d k).le)
  change _ ≤ (1 / 2 : ℝ) *
    (hsWeight n (s + d) k * ‖u k‖ ^ 2 + (hsWeight n d k)⁻¹)
  nlinarith [sq_nonneg (Real.sqrt (hsWeight n (s + d) k * ‖u k‖ ^ 2) -
    Real.sqrt ((hsWeight n d k)⁻¹))]

private theorem summable_norms {n s : ℕ} (hn : 0 < n) {u : Frequency n → ℂ}
    (hu : InHs n (s + n / 2 + 1) u) : Summable (fun k => ‖u k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_weighted_norm hn hu)
  have h : 1 ≤ Real.sqrt (hsWeight n s k) := by
    change 1 ≤ Real.sqrt ((1 + freqSq k) ^ s)
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (one_le_pow₀ (one_le_base k) (n := s))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg (u k))

private theorem series_smooth {n s : ℕ} (hn : 0 < n) {u : Frequency n → ℂ}
    (hu : InHs n (s + n / 2 + 1) u) : ContDiff ℝ s (fourierSeries n u) := by
  unfold fourierSeries
  refine contDiff_tsum (𝕜 := ℝ) (N := (s : ℕ∞))
    (v := fun (_ : ℕ) k => (n : ℝ) ^ s * (Real.sqrt (hsWeight n s k) * ‖u k‖))
    (fun k => term_smooth k (u k) s)
    (fun _ _ => (summable_weighted_norm hn hu).mul_left _) ?_
  intro j k x hj
  exact term_deriv_bound hn k (u k) (ENat.natCast_le_natCast.mp hj) x

open scoped ComplexConjugate

private def boxMass (n : ℕ) : ℝ := (2 * Real.pi) ^ n

private theorem boxMass_pos (n : ℕ) : 0 < boxMass n := pow_pos Real.two_pi_pos n

private theorem box_compact (n : ℕ) : IsCompact (torusBox n) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem box_integrable {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Domain n → E} (hf : Continuous f) : IntegrableOn f (torusBox n) volume :=
  hf.continuousOn.integrableOn_compact (box_compact n)

private theorem mode_continuous {n : ℕ} (k : Frequency n) : Continuous (fourierMode n k) := by
  simpa only [one_mul] using (term_smooth k 1 0).continuous

private theorem poly_smooth {n : ℕ} (S : Finset (Frequency n)) (u : Frequency n → ℂ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (trigPoly n S u) :=
  ContDiff.sum (fun k _ => term_smooth k (u k) r)

private theorem mode_zero (n : ℕ) (x : Domain n) : fourierMode n 0 x = 1 := by
  simp [fourierMode]

private theorem mode_mul {n : ℕ} (k l : Frequency n) (x : Domain n) :
    fourierMode n k x * fourierMode n l x = fourierMode n (k + l) x := by
  unfold fourierMode
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  apply congrArg Complex.exp
  apply congrArg (fun z : ℂ => Complex.I * z)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add, add_mul]

private theorem mode_conj {n : ℕ} (k : Frequency n) (x : Domain n) :
    conj (fourierMode n k x) = fourierMode n (-k) x := by
  refine mul_left_cancel₀ (a := fourierMode n k x) (Complex.exp_ne_zero _) ?_
  rw [Complex.mul_conj', mode_norm, mode_mul, add_neg_cancel, mode_zero] <;> norm_num

private theorem mode_prod {n : ℕ} (k : Frequency n) (x : Domain n) :
    fourierMode n k x =
      ∏ i : Fin n, Complex.exp ((Complex.I * (k i : ℂ)) * (x i : ℂ)) := by
  unfold fourierMode
  simp only [Finset.mul_sum, Complex.exp_sum, mul_assoc]

private theorem exp_period (z : ℤ) :
    Complex.exp ((Complex.I * (z : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  push_cast <;> ring

private theorem mode_periodic {n : ℕ} (k : Frequency n) : IsPeriodic2Pi n (fourierMode n k) := by
  intro x m
  simp only [mode_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have h : Complex.I * (k i : ℂ) * ((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) =
      Complex.I * ((k i * m i : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast <;> ring
  rw [h, exp_period, mul_one]

private theorem interval_mode_integral (z : ℤ) :
    (∫ x in Icc (0 : ℝ) (2 * Real.pi),
      Complex.exp ((Complex.I * (z : ℂ)) * (x : ℂ))) =
        if z = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hz : z = 0
  · simp only [hz, if_pos, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [setIntegral_const, Real.volume_real_Icc_of_le Real.two_pi_pos.le, sub_zero,
      Complex.real_smul, mul_one]
  · rw [if_neg hz, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hz)),
      exp_period, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private theorem box_mode_integral {n : ℕ} (k : Frequency n) :
    (∫ x in torusBox n, fourierMode n k x) = if k = 0 then (boxMass n : ℂ) else 0 := by
  simp only [torusBox, mode_prod]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 (2 * Real.pi)))
      (fun (i : Fin n) (x : ℝ) => Complex.exp ((Complex.I * (k i : ℂ)) * (x : ℂ)))]
  simp_rw [interval_mode_integral]
  by_cases hk : k = 0
  · simp [hk, boxMass]
  · rw [if_neg hk]
    have h : ∃ i, k i ≠ 0 := by
      by_contra h
      apply hk
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem term_test_integral {n : ℕ} (l k : Frequency n) (a : ℂ) :
    (∫ x in torusBox n, (a * fourierMode n l x) * fourierMode n (-k) x) =
      if l = k then (boxMass n : ℂ) * a else 0 := by
  simp_rw [mul_assoc, mode_mul, integral_const_mul, box_mode_integral, ← sub_eq_add_neg,
    sub_eq_zero]
  split <;> ring

private theorem poly_test_integral {n : ℕ} (S : Finset (Frequency n)) (u : Frequency n → ℂ) (k : Frequency n) :
    (∫ x in torusBox n, trigPoly n S u x * fourierMode n (-k) x) =
      if k ∈ S then (boxMass n : ℂ) * u k else 0 := by
  classical
  simp only [trigPoly, Finset.sum_mul]
  rw [integral_finsetSum S
    (f := fun l x => (u l * fourierMode n l x) * fourierMode n (-k) x)
    (fun l _ => box_integrable
      ((continuous_const.mul (mode_continuous l)).mul (mode_continuous (-k))))]
  simp_rw [term_test_integral]
  by_cases hk : k ∈ S
  · rw [if_pos hk, Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro l _ hl
      exact if_neg hl
    · exact fun h => (h hk).elim
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun l hl => if_neg (by rintro rfl; exact hk hl)

private theorem poly_parseval {n : ℕ} (S : Finset (Frequency n)) (u : Frequency n → ℂ) :
    (∫ x in torusBox n, ‖trigPoly n S u x‖ ^ 2) =
      boxMass n * ∑ k ∈ S, ‖u k‖ ^ 2 := by
  classical
  have hexp (x : Domain n) :
      ((‖trigPoly n S u x‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, conj (u k) * (trigPoly n S u x * fourierMode n (-k) x) := by
    have hc : conj (trigPoly n S u x) =
        ∑ k ∈ S, conj (u k) * fourierMode n (-k) x := by
      simp only [trigPoly, map_sum, map_mul, mode_conj]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul]
  have hInt (k : Frequency n) : IntegrableOn
      (fun x => conj (u k) * (trigPoly n S u x * fourierMode n (-k) x))
      (torusBox n) volume :=
    box_integrable (continuous_const.mul ((poly_smooth S u 0).continuous.mul (mode_continuous (-k))))
  simp_rw [hexp]
  rw [integral_finsetSum S (fun k _ => hInt k)]
  simp only [integral_const_mul, poly_test_integral, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [if_pos hk, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

private theorem series_test_integral {n : ℕ} {u : Frequency n → ℂ} (hu : Summable (fun k => ‖u k‖))
    (k : Frequency n) :
    (∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x) =
      (boxMass n : ℂ) * u k := by
  classical
  have hf (l : Frequency n) : IntegrableOn (fun x => (u l * fourierMode n l x) * fourierMode n (-k) x)
      (torusBox n) volume :=
    box_integrable ((continuous_const.mul (mode_continuous l)).mul (mode_continuous (-k)))
  have hg :
      Summable (fun l : Frequency n =>
        ∫ x in torusBox n, ‖(u l * fourierMode n l x) * fourierMode n (-k) x‖) := by
    simp only [norm_mul, mode_norm, mul_one, setIntegral_const, smul_eq_mul]
    exact hu.mul_left _
  unfold fourierSeries
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hf hg]
  simp_rw [term_test_integral]
  rw [tsum_eq_single k]
  · rw [if_pos rfl]
  · intro l hl
    exact if_neg hl

private theorem series_coefficient {n : ℕ} {u : Frequency n → ℂ}
    (hu : Summable (fun k => ‖u k‖)) (k : Frequency n) :
    (1 / (2 * Real.pi) ^ n : ℂ) *
          ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k := by
  have hmass : (boxMass n : ℂ) ≠ 0 := by exact_mod_cast (boxMass_pos n).ne'
  have hcast : (1 / (2 * Real.pi) ^ n : ℂ) = (boxMass n : ℂ)⁻¹ := by
    simp only [boxMass, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_one, one_div]
  rw [series_test_integral hu k, hcast, ← mul_assoc, inv_mul_cancel₀ hmass, one_mul]

private theorem series_uniform {n : ℕ} {u : Frequency n → ℂ} (hu : Summable (fun k => ‖u k‖)) :
    TendstoUniformly (fun S : Finset (Frequency n) => trigPoly n S u) (fourierSeries n u) atTop := by
  exact tendstoUniformly_tsum hu (fun k x => by rw [norm_mul, mode_norm, mul_one] <;> exact le_rfl)

private def basisVector {n : ℕ} (i : Fin n) : Domain n := Pi.single i 1

private theorem basis_norm {n : ℕ} (i : Fin n) : ‖basisVector i‖ = 1 := by
  rw [basisVector, Pi.norm_single, norm_one]

private theorem phase_basis {n : ℕ} (k : Frequency n) (i : Fin n) :
    phase k (basisVector i) = Complex.I * (k i : ℂ) := by
  rw [phase_apply, Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hj
    simp [basisVector, Pi.single_eq_of_ne hj]
  · simp

private def coefficientEnergy {n j : ℕ} (A : ContinuousMultilinearMap ℝ
    (fun _ : Fin j => Domain n) ℂ) : ℝ :=
  ∑ q : Fin j → Fin n, ‖A (fun i => basisVector (q i))‖ ^ 2

private theorem opNorm_le_coordinate_sum {n j : ℕ} (A : ContinuousMultilinearMap ℝ
    (fun _ : Fin j => Domain n) ℂ) :
    ‖A‖ ≤ ∑ q : Fin j → Fin n, ‖A (fun i => basisVector (q i))‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro v
  have hv (i : Fin j) : (∑ r : Fin n, v i r • basisVector r) = v i :=
    (pi_eq_sum_univ' (v i)).symm
  have hsum :
      A v = ∑ q : Fin j → Fin n, A (fun i => v i (q i) • basisVector (q i)) := by
    calc
      A v = A (fun i => ∑ r : Fin n, v i r • basisVector r) :=
        congrArg (fun w : Fin j → Domain n => A w) (funext fun i => (hv i).symm)
      _ = _ := A.toMultilinearMap.map_sum (fun i r => v i r • basisVector r)
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have h := A.toMultilinearMap.map_smul_univ (fun i => v i (q i))
    (fun i => basisVector (q i))
  change A (fun i => v i (q i) • basisVector (q i)) =
    (∏ i, v i (q i)) • A (fun i => basisVector (q i)) at h
  rw [h, norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (v i) (q i)))
    (norm_nonneg _)

private theorem coordinate_sq_comparison {n j : ℕ} (A : ContinuousMultilinearMap ℝ
    (fun _ : Fin j => Domain n) ℂ) :
    coefficientEnergy A ≤ (n : ℝ) ^ j * ‖A‖ ^ 2 ∧
      ‖A‖ ^ 2 ≤ (n : ℝ) ^ j * coefficientEnergy A := by
  classical
  have hc : (Fintype.card (Fin j → Fin n) : ℝ) = (n : ℝ) ^ j := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  constructor
  · calc
      coefficientEnergy A ≤ ∑ _ : Fin j → Fin n, ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
        simpa only [basis_norm, Finset.prod_const_one, mul_one] using
          A.le_opNorm (fun i => basisVector (q i))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  · have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin j → Fin n))
        (fun q => ‖A (fun i => basisVector (q i))‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at h
    apply (pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_coordinate_sum A) 2).trans
    simpa only [coefficientEnergy, mul_comm] using h

private theorem poly_deriv_sum {n : ℕ} (S : Finset (Frequency n)) (u : Frequency n → ℂ) (j : ℕ)
    (x : Domain n) :
    iteratedFDeriv ℝ j (trigPoly n S u) x =
      ∑ k ∈ S, iteratedFDeriv ℝ j (fun y => u k * fourierMode n k y) x :=
  iteratedFDeriv_fun_sum_apply (fun k _ => (term_smooth k (u k) j).contDiffAt)

private theorem poly_deriv_coordinate {n j : ℕ} (S : Finset (Frequency n)) (u : Frequency n → ℂ)
    (q : Fin j → Fin n) (x : Domain n) :
    iteratedFDeriv ℝ j (trigPoly n S u) x (fun i => basisVector (q i)) =
      trigPoly n S (fun k => u k * ∏ i, phase k (basisVector (q i))) x := by
  rw [poly_deriv_sum]
  simp only [sum_apply, term_deriv_apply, trigPoly]

private def orderEnergy {n : ℕ} (j : ℕ) (S : Finset (Frequency n)) (u : Frequency n → ℂ) : ℝ :=
  ∑ k ∈ S, freqSq k ^ j * ‖u k‖ ^ 2

private theorem coordinate_integral {n : ℕ} (S : Finset (Frequency n)) (u : Frequency n → ℂ) (j : ℕ) :
    (∫ x in torusBox n, coefficientEnergy (iteratedFDeriv ℝ j (trigPoly n S u) x)) =
      boxMass n * orderEnergy j S u := by
  classical
  have hnorm (q : Fin j → Fin n) (k : Frequency n) :
      ‖u k * ∏ i, phase k (basisVector (q i))‖ ^ 2 =
        (∏ i, (k (q i) : ℝ) ^ 2) * ‖u k‖ ^ 2 := by
    simp only [norm_mul, norm_prod, mul_pow, ← Finset.prod_pow, phase_basis, Complex.norm_I,
      one_mul, mul_one, one_pow, Complex.norm_intCast, sq_abs, mul_comm]
  simp only [coefficientEnergy, poly_deriv_coordinate]
  rw [integral_finsetSum Finset.univ
    (fun q _ => box_integrable ((poly_smooth S
      (fun k => u k * ∏ i, phase k (basisVector (q i))) 0).continuous.norm.pow 2))]
  simp only [poly_parseval, hnorm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin j) (i : Fin n) => (k i : ℝ) ^ 2),
    Fin.prod_const] <;> rfl

private def derivativeAverage {n : ℕ} (j : ℕ) (f : Domain n → ℂ) : ℝ :=
  (1 / boxMass n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ j f x‖ ^ 2

private theorem average_comparison {n s : ℕ} (hn : 0 < n)
    (S : Finset (Frequency n)) (u : Frequency n → ℂ) {j : ℕ} (hj : j ≤ s) :
    orderEnergy j S u ≤ (n : ℝ) ^ s * derivativeAverage j (trigPoly n S u) ∧
      derivativeAverage j (trigPoly n S u) ≤ (n : ℝ) ^ s * orderEnergy j S u := by
  let f := trigPoly n S u
  let D := (n : ℝ) ^ s
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hD : (n : ℝ) ^ j ≤ D := pow_le_pow_right₀ hn' hj
  let N (x : Domain n) : ℝ := ‖iteratedFDeriv ℝ j f x‖ ^ 2
  let E (x : Domain n) : ℝ := coefficientEnergy (iteratedFDeriv ℝ j f x)
  have hN : IntegrableOn N (torusBox n) volume :=
    box_integrable ((poly_smooth S u j).continuous_iteratedFDeriv'.norm.pow 2)
  have hE : IntegrableOn E (torusBox n) volume := by
    classical
    simp only [E, f, coefficientEnergy, poly_deriv_coordinate]
    apply box_integrable
    exact continuous_finsetSum _ (fun q _ =>
      (poly_smooth S (fun k => u k * ∏ i, phase k (basisVector (q i))) 0).continuous.norm.pow 2)
  have hE₀ (x) : 0 ≤ E x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : (∫ x in torusBox n, E x) ≤ D * ∫ x in torusBox n, N x := by
    rw [← integral_const_mul]
    refine integral_mono hE (hN.const_mul D) fun x => ?_
    exact (coordinate_sq_comparison (iteratedFDeriv ℝ j f x)).1.trans
      (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  have h₂ : (∫ x in torusBox n, N x) ≤ D * ∫ x in torusBox n, E x := by
    rw [← integral_const_mul]
    refine integral_mono hN (hE.const_mul D) fun x => ?_
    exact (coordinate_sq_comparison (iteratedFDeriv ℝ j f x)).2.trans
      (mul_le_mul_of_nonneg_right hD (hE₀ x))
  have heq : (1 / boxMass n) * (∫ x in torusBox n, E x) = orderEnergy j S u := by
    change (1 / boxMass n) *
      (∫ x in torusBox n, coefficientEnergy (iteratedFDeriv ℝ j (trigPoly n S u) x)) =
        orderEnergy j S u
    rw [coordinate_integral]
    field_simp [(boxMass_pos n).ne'] <;> ring
  have hnonneg : 0 ≤ 1 / boxMass n := (div_pos zero_lt_one (boxMass_pos n)).le
  constructor
  · calc
      orderEnergy j S u = (1 / boxMass n) * (∫ x in torusBox n, E x) := heq.symm
      _ ≤ (1 / boxMass n) * (D * ∫ x in torusBox n, N x) :=
        mul_le_mul_of_nonneg_left h₁ hnonneg
      _ = D * derivativeAverage j f := by
        change _ = D * ((1 / boxMass n) * ∫ x in torusBox n, N x)
        ring
  · calc
      derivativeAverage j f = (1 / boxMass n) * (∫ x in torusBox n, N x) := rfl
      _ ≤ (1 / boxMass n) * (D * ∫ x in torusBox n, E x) :=
        mul_le_mul_of_nonneg_left h₂ hnonneg
      _ = D * orderEnergy j S u := by rw [mul_left_comm (1 / boxMass n) D, heq]

private theorem power_weight_le (a : ℝ) (ha : 0 ≤ a) (s : ℕ) :
    (1 + a) ^ s ≤ (2 : ℝ) ^ s * ∑ j ∈ Finset.range (s + 1), a ^ j := by
  have hterm (j : ℕ) (hj : j ≤ s) :
      a ^ j ≤ ∑ l ∈ Finset.range (s + 1), a ^ l :=
    Finset.single_le_sum (f := fun l => a ^ l) (fun l _ => pow_nonneg ha l)
      (Finset.mem_range.mpr (by omega))
  by_cases h : a ≤ 1
  · calc
      (1 + a) ^ s ≤ (2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (2 : ℝ) ^ s * a ^ 0 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hterm 0 (Nat.zero_le _)) (by positivity)
  · calc
      (1 + a) ^ s ≤ (2 * a) ^ s :=
        pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge h]) _
      _ = (2 : ℝ) ^ s * a ^ s := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hterm s le_rfl) (by positivity)

private theorem order_energy_le {n j s : ℕ} (hj : j ≤ s)
    (S : Finset (Frequency n)) (u : Frequency n → ℂ) : orderEnergy j S u ≤ hsNormSqFin n s S u := by
  unfold orderEnergy hsNormSqFin
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (freqSq_nonneg k) (by linarith : freqSq k ≤ 1 + freqSq k) j).trans
    (pow_le_pow_right₀ (one_le_base k) hj)

private theorem hs_le_order_sum {n : ℕ} (s : ℕ) (S : Finset (Frequency n)) (u : Frequency n → ℂ) :
    hsNormSqFin n s S u ≤ (2 : ℝ) ^ s * ∑ j ∈ Finset.range (s + 1), orderEnergy j S u := by
  simp only [hsNormSqFin, orderEnergy]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_weight_le (freqSq k) (freqSq_nonneg k) s)
    (sq_nonneg _)

private theorem sobolev_equivalence (n s : ℕ) (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (S : Finset (Frequency n)) (u : Frequency n → ℂ),
        c * hsNormSqFin n s S u ≤ torusSobolevNormSq n s (trigPoly n S u) ∧
        torusSobolevNormSq n s (trigPoly n S u) ≤ C * hsNormSqFin n s S u := by
  let D := (n : ℝ) ^ s
  have hD : 0 < D := pow_pos (by exact_mod_cast hn) _
  have h₂ : 0 < (2 : ℝ) ^ s := by positivity
  refine ⟨((2 : ℝ) ^ s * D)⁻¹, D * ((s : ℝ) + 1), inv_pos.mpr (mul_pos h₂ hD),
    mul_pos hD (by positivity), fun S u => ?_⟩
  have hlo :
      (∑ j ∈ Finset.range (s + 1), orderEnergy j S u) ≤
        D * torusSobolevNormSq n s (trigPoly n S u) := by
    change _ ≤ D * ∑ j ∈ Finset.range (s + 1), derivativeAverage j (trigPoly n S u)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      (average_comparison hn S u (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1
  constructor
  · have h := (hs_le_order_sum s S u).trans (mul_le_mul_of_nonneg_left hlo h₂.le)
    rw [← mul_assoc] at h
    exact (inv_mul_le_iff₀ (mul_pos h₂ hD)).2 h
  · change (∑ j ∈ Finset.range (s + 1), derivativeAverage j (trigPoly n S u)) ≤ _
    calc
      _ ≤ ∑ j ∈ Finset.range (s + 1), D * hsNormSqFin n s S u := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact (average_comparison hn S u hj').2.trans
          (mul_le_mul_of_nonneg_left (order_energy_le hj' S u) hD.le)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring

private theorem poly_embedding (n s : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Frequency n)) (u : Frequency n → ℂ) (x : Domain n),
        ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
          C * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
  let d := n / 2 + 1
  let b : Frequency n → ℝ := fun k => (hsWeight n d k)⁻¹
  let T := ∑' k, b k
  have hb₀ (k : Frequency n) : 0 ≤ b k := inv_nonneg.mpr (weight_pos _ _).le
  have hb : Summable b := lattice_summable n hn
  have hD : 0 < (n : ℝ) ^ s := pow_pos (by exact_mod_cast hn) _
  refine ⟨((s : ℝ) + 1) * ((n : ℝ) ^ s * (Real.sqrt T + 1)),
    mul_pos (by positivity) (mul_pos hD (by linarith [Real.sqrt_nonneg T])),
    fun S u x => ?_⟩
  let a : Frequency n → ℝ := fun k => hsWeight n (s + d) k * ‖u k‖ ^ 2
  have ha₀ (k : Frequency n) : 0 ≤ a k := mul_nonneg (weight_pos _ _).le (sq_nonneg _)
  have hbound :
      (∑ k ∈ S, Real.sqrt (hsWeight n s k) * ‖u k‖) ≤
        (Real.sqrt T + 1) * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
    simp_rw [weight_factor (d := d)]
    change (∑ k ∈ S, Real.sqrt (a k) * Real.sqrt (b k)) ≤ _
    have ha : (∑ k ∈ S, a k) = hsNormSqFin n (s + n / 2 + 1) S u := by
      simp only [a, d, hsNormSqFin, Nat.add_assoc]
    have hb_le : (∑ k ∈ S, b k) ≤ T := hb.sum_le_tsum S (fun k _ => hb₀ k)
    refine (Real.sum_sqrt_mul_sqrt_le S ha₀ hb₀).trans ?_
    rw [ha, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt hb_le).trans (by linarith))
      (Real.sqrt_nonneg _)
  have hj (j : ℕ) (hjs : j ≤ s) :
      ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
        ((n : ℝ) ^ s * (Real.sqrt T + 1)) *
          Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
    rw [poly_deriv_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ S, (n : ℝ) ^ s * (Real.sqrt (hsWeight n s k) * ‖u k‖) :=
        Finset.sum_le_sum fun k _ => term_deriv_bound hn k (u k) hjs x
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left hbound hD.le
  calc
    _ ≤ ∑ _ ∈ Finset.range (s + 1), ((n : ℝ) ^ s * (Real.sqrt T + 1)) *
        Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) :=
      Finset.sum_le_sum fun j h => hj j (Nat.le_of_lt_succ (Finset.mem_range.mp h))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring

theorem main_proof :
    (∀ (n s : ℕ), 0 < n → ∀ (u : (Fin n → ℤ) → ℂ), InHs n (s + n / 2 + 1) u →
      ContDiff ℝ s (fourierSeries n u) ∧
      IsPeriodic2Pi n (fourierSeries n u) ∧
      TendstoUniformly (fun S : Finset (Fin n → ℤ) => trigPoly n S u)
        (fourierSeries n u) atTop ∧
      (∀ k : Fin n → ℤ,
        (1 / (2 * Real.pi) ^ n : ℂ) *
          ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k)) ∧
    (∀ (n s : ℕ), 0 < n →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
          c * hsNormSqFin n s S u ≤ torusSobolevNormSq n s (trigPoly n S u) ∧
          torusSobolevNormSq n s (trigPoly n S u) ≤ C * hsNormSqFin n s S u) ∧
    (∀ (n s : ℕ), 0 < n →
      (∃ C_sob : ℝ, 0 < C_sob ∧
        ∀ f : (Fin n → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
          ∀ x : Fin n → ℝ,
            ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j f x‖ ≤
              C_sob * Real.sqrt (euclideanSobolevNormSq n (s + n / 2 + 1) f)) →
      ∃ C_per : ℝ, 0 < C_per ∧
        ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ),
          ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
            C_per * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u)) := by
  refine ⟨?_, sobolev_equivalence, fun n s hn _ => poly_embedding n s hn⟩
  intro n s hn u hu
  have h := summable_norms hn hu
  refine ⟨series_smooth hn hu, ?_, series_uniform h, series_coefficient h⟩
  intro x m
  unfold fourierSeries
  exact tsum_congr fun k => congrArg (fun z => u k * z) (mode_periodic k x m)

end

end PeriodicSobolevProof

theorem OMA.solution : type_of% @OMA.S_mo_374867.main := PeriodicSobolevProof.main_proof
