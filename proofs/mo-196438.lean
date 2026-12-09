import OMAStatements.S_mo_196438

namespace CompoundPoissonApproximation

open OMA.S_mo_196438
open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal

private lemma exp_remainder_bound (w : ℂ) (hw : w.re ≤ 0) :
    ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 / 2 := by
  have he (s : ℝ) : HasDerivAt (fun u : ℝ => cexp (u • w)) (cexp (s • w) * w) s := by
    simpa only [← Complex.exp_eq_exp_ℂ] using hasDerivAt_exp_smul_const w s
  have hl (s : ℝ) : HasDerivAt (fun u : ℝ => u • w) w s := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const w
  have hspeed (s : ℝ) (hs : 0 ≤ s) : ‖cexp (s • w) * w‖ ≤ ‖w‖ := by
    rw [Complex.norm_mul, Complex.norm_exp, Complex.smul_re, smul_eq_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hs hw))
  have hfirst (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖cexp (s • w) - 1‖ ≤ s * ‖w‖ := by
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment
      (a := (0 : ℝ)) (b := 1) (C := ‖w‖)
      (f := fun u : ℝ => cexp (u • w)) (f' := fun u : ℝ => cexp (u • w) * w)
      (fun u _ => (he u).continuousAt.continuousWithinAt)
      (fun u _ => (he u).hasDerivWithinAt)
      (fun u hu => hspeed u hu.1) s hs
    simpa only [zero_smul, Complex.exp_zero, sub_zero, mul_comm ‖w‖ s] using h
  let g (s : ℝ) := cexp (s • w) - 1 - s • w
  let B (s : ℝ) := s ^ 2 * ‖w‖ ^ 2 / 2
  have hg (s : ℝ) : HasDerivAt g (cexp (s • w) * w - w) s :=
    ((he s).sub_const (1 : ℂ)).sub (hl s)
  have hB (s : ℝ) : HasDerivAt B (s * ‖w‖ ^ 2) s := by
    have hd : (2 : ℝ) * s ^ (2 - 1 : ℕ) * ‖w‖ ^ 2 / 2 = s * ‖w‖ ^ 2 := by
      norm_num <;> ring
    rw [← hd]
    simpa only [B, Nat.cast_ofNat] using
      (((hasDerivAt_pow 2 s).mul_const (‖w‖ ^ 2)).div_const 2)
  have hzero : ‖g 0‖ ≤ B 0 := by
    simp only [g, B, zero_smul, Complex.exp_zero, sub_self, sub_zero, norm_zero,
      zero_pow (M₀ := ℝ) (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div, le_rfl]
  have hbound (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖cexp (s • w) * w - w‖ ≤ s * ‖w‖ ^ 2 := by
    calc
      ‖cexp (s • w) * w - w‖ = ‖cexp (s • w) - 1‖ * ‖w‖ := by
        rw [← Complex.norm_mul, sub_mul, one_mul]
      _ ≤ (s * ‖w‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hfirst s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)
      _ = s * ‖w‖ ^ 2 := by ring
  have hlast : ‖g 1‖ ≤ B 1 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (a := 0) (b := 1)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).hasDerivWithinAt) hzero hB hbound ⟨zero_le_one, le_rfl⟩
  simpa only [g, B, one_smul, one_pow, one_mul] using hlast

private lemma norm_power_sub_power (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbn : ‖b ^ n‖ ≤ 1 := by
      rw [Complex.norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hb
    have hsplit : a ^ (n + 1) - b ^ (n + 1) =
        a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ a n, pow_succ b n]
      ring
    calc
      ‖a ^ (n + 1) - b ^ (n + 1)‖ =
          ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖ := congrArg norm hsplit
      _ ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ = ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ := by
        simp only [Complex.norm_mul]
      _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ :=
        add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans ih)
          (mul_le_of_le_one_right (norm_nonneg _) hbn)
      _ = (↑(Nat.succ n) : ℝ) * ‖a - b‖ := by rw [Nat.cast_succ]; ring

private lemma exp_power_bound (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖cexp (n * (z - 1)) - z ^ n‖ ≤ (n / 2 : ℝ) * ‖z - 1‖ ^ 2 := by
  have hre : (z - 1).re ≤ 0 := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_nonpos.mpr ((Complex.re_le_norm z).trans hz)
  have he : ‖cexp (z - 1)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hre
  have hdiff : cexp (z - 1) - z = cexp (z - 1) - 1 - (z - 1) := by ring
  rw [Complex.exp_nat_mul]
  calc
    _ ≤ (n : ℝ) * ‖cexp (z - 1) - z‖ := norm_power_sub_power _ _ he hz n
    _ ≤ (n : ℝ) * (‖z - 1‖ ^ 2 / 2) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left (exp_remainder_bound _ hre) (Nat.cast_nonneg n)
    _ = (n / 2 : ℝ) * ‖z - 1‖ ^ 2 := by ring

private lemma integrable_phase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (t : ℝ) :
    Integrable (fun ω => cexp (((t * X ω : ℝ) : ℂ) * I)) P := by
  have hcont : Continuous (fun x : ℝ => cexp (((t * x : ℝ) : ℂ) * I)) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I (t * X ω)).le

private noncomputable def convolutionPower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => Measure.conv (convolutionPower μ k) μ

private lemma convolutionPower_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (convolutionPower μ k) := by
  induction k with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac (0 : ℝ))
    infer_instance
  | succ k ih =>
    letI : IsProbabilityMeasure (convolutionPower μ k) := ih
    change IsProbabilityMeasure (Measure.conv (convolutionPower μ k) μ)
    infer_instance

private lemma convolutionPower_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ)
    (t : ℝ) : charFun (convolutionPower μ k) t = charFun μ t ^ k := by
  induction k with
  | zero =>
    simp only [convolutionPower, charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, pow_zero]
  | succ k ih =>
    letI : IsProbabilityMeasure (convolutionPower μ k) := convolutionPower_probability μ k
    change charFun (Measure.conv (convolutionPower μ k) μ) t = charFun μ t ^ (k + 1)
    rw [charFun_conv, ih, pow_succ]

private lemma compound_poisson_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ t : ℝ, charFun ρ t = cexp (((r : ℝ) : ℂ) * (charFun μ t - 1)) := by
  let q (k : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)
  have hq (k : ℕ) : 0 ≤ q k := by
    dsimp only [q]
    positivity
  have hqsum : HasSum q 1 := by
    simpa only [q, NNReal.coe_pow] using hasSum_one_poissonMeasure r
  let ν (k : ℕ) : Measure ℝ := ENNReal.ofReal (q k) • convolutionPower μ k
  have hν (k : ℕ) : ν k Set.univ = ENNReal.ofReal (q k) := by
    letI : IsProbabilityMeasure (convolutionPower μ k) := convolutionPower_probability μ k
    simp only [ν, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  let ρ := Measure.sum ν
  letI : IsProbabilityMeasure ρ := ⟨by
    change Measure.sum ν Set.univ = 1
    rw [Measure.sum_apply ν MeasurableSet.univ]
    simp only [hν]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq hqsum.summable, hqsum.tsum_eq, ENNReal.ofReal_one]⟩
  refine ⟨ρ, inferInstance, ?_⟩
  intro t
  let f (x : ℝ) := cexp ((t : ℂ) * (x : ℂ) * I)
  have hf : Integrable f (Measure.sum ν) := by
    simpa only [f, Complex.ofReal_mul] using
      (integrable_phase (P := ρ) aemeasurable_id' t)
  have hterm (k : ℕ) : (∫ x, f x ∂ν k) = (q k : ℂ) * charFun μ t ^ k := by
    have hk : (∫ x, f x ∂convolutionPower μ k) = charFun μ t ^ k := by
      calc
        _ = charFun (convolutionPower μ k) t := by
          simp only [charFun_apply_real, f, Complex.ofReal_mul]
        _ = _ := convolutionPower_charFun μ k t
    change (∫ x, f x ∂(ENNReal.ofReal (q k) • convolutionPower μ k)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hq k), hk, Complex.real_smul]
  let z := charFun μ t
  let c : ℂ := (r : ℝ)
  let d : ℂ := Real.exp (-(r : ℝ))
  calc
    charFun ρ t = ∫ x, f x ∂Measure.sum ν := by
      simp only [charFun_apply_real, f, ρ, Complex.ofReal_mul]
    _ = ∑' k, ∫ x, f x ∂ν k := integral_sum_measure hf
    _ = ∑' k, (q k : ℂ) * z ^ k := by simp only [hterm, z]
    _ = ∑' k : ℕ, d * ((c * z) ^ k / (k.factorial : ℂ)) := by
      apply tsum_congr
      intro k
      simp only [q, c, d, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_inv, mul_pow, div_eq_mul_inv]
      ring
    _ = d * ∑' k : ℕ, (c * z) ^ k / (k.factorial : ℂ) := tsum_mul_left
    _ = d * cexp (c * z) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp (c * z)).tsum_eq, ← Complex.exp_eq_exp_ℂ]
    _ = cexp (c * (z - 1)) := by
      have hd : d = cexp (-c) := by
        simp only [d, c, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [hd, ← Complex.exp_add]
      congr 1
      ring

private lemma charFun_sum_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ k ∈ Finset.range n, Y k ω)) t =
      charFun (P.map (Y 0)) t ^ n := by
  rw [(hind.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (hident i).aemeasurable_fst)]
  have hmap (i : ℕ) : P.map (Y i) = P.map (Y 0) := (hident i).map_eq
  simp only [Finset.prod_apply, hmap, Finset.prod_const, Finset.card_range]

private lemma charFun_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (t : ℝ) :
    ‖charFun (P.map X) t - 1‖ ≤
      |t| * |∫ ω, X ω ∂P| + t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
  let z (ω : Ω) := ((t * X ω : ℝ) : ℂ) * I
  let f (ω : Ω) := cexp (z ω)
  let g (ω : Ω) := f ω - 1 - z ω
  have hf : Integrable f P := integrable_phase hX.aemeasurable t
  have hz : Integrable z P := by
    have hcast : Integrable (fun ω => ((t * X ω : ℝ) : ℂ)) P :=
      ((hX.integrable one_le_two).const_mul t).ofReal
    exact hcast.mul_const I
  have hfsub : Integrable (fun ω => f ω - 1) P := hf.sub' (integrable_const (1 : ℂ))
  have hg : Integrable g P := hfsub.sub' hz
  have hchar : charFun (P.map X) t = ∫ ω, f ω ∂P := by
    have hcont : Continuous (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
    rw [charFun_apply_real]
    simpa only [f, z, Complex.ofReal_mul] using
      integral_map hX.aemeasurable hcont.aestronglyMeasurable
  have hdecomp : charFun (P.map X) t - 1 = (∫ ω, g ω ∂P) + (∫ ω, z ω ∂P) := by
    have hIg : (∫ ω, g ω ∂P) = (∫ ω, f ω ∂P) - 1 - (∫ ω, z ω ∂P) := by
      change (∫ ω, (f ω - 1) - z ω ∂P) = _
      rw [integral_sub hfsub hz, integral_sub hf (integrable_const (1 : ℂ))]
      simp only [integral_const, probReal_univ, one_smul]
    rw [hchar, hIg, sub_add_cancel]
  have hmean : (∫ ω, z ω ∂P) = ((t * (∫ ω, X ω ∂P) : ℝ) : ℂ) * I := by
    change (∫ ω, ((t * X ω : ℝ) : ℂ) * I ∂P) = _
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]
  have hpoint (ω : Ω) : ‖g ω‖ ≤ t ^ 2 * X ω ^ 2 / 2 := by
    have hre : (z ω).re = 0 := by
      simp only [z, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simpa only [g, f, z, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow] using exp_remainder_bound (z ω) hre.le
  have hgnorm : ‖∫ ω, g ω ∂P‖ ≤ t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
    calc
      _ ≤ ∫ ω, ‖g ω‖ ∂P := norm_integral_le_integral_norm g
      _ ≤ ∫ ω, t ^ 2 * X ω ^ 2 / 2 ∂P :=
        integral_mono hg.norm ((hX.integrable_sq.const_mul (t ^ 2)).div_const 2) hpoint
      _ = _ := by rw [integral_div, integral_const_mul]
  rw [hdecomp]
  calc
    _ ≤ ‖∫ ω, g ω ∂P‖ + ‖∫ ω, z ω ∂P‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [hmean, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul]
      linarith only [hgnorm]

private lemma sum_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) (hn : 1 ≤ n)
    (h0 : MemLp (Y 0) 2 P) :
    (∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P) = (n : ℝ) * (∫ ω, Y 0 ω ∂P) ∧
      (n : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂P) ≤ (∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P) := by
  let X (ω : Ω) := ∑ k ∈ Finset.range n, Y k ω
  have hLp (i : ℕ) : MemLp (Y i) 2 P := (hident i).symm.memLp_snd h0
  have hXLp : MemLp X 2 P := memLp_finsetSum (Finset.range n) (fun i _ => hLp i)
  have hmean : (∫ ω, X ω ∂P) = (n : ℝ) * (∫ ω, Y 0 ω ∂P) := by
    have hi (i : ℕ) : (∫ ω, Y i ω ∂P) = ∫ ω, Y 0 ω ∂P := (hident i).integral_eq
    change (∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P) = _
    rw [integral_finsetSum (Finset.range n) (fun i _ => (hLp i).integrable one_le_two)]
    simp only [hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨hmean, ?_⟩
  have hsum : X = ∑ i ∈ Finset.range n, Y i := by
    funext ω
    simp only [X, Finset.sum_apply]
  have hp : (↑(Finset.range n) : Set ℕ).Pairwise (fun i j => IndepFun (Y i) (Y j) P) := by
    intro i hi j hj hij
    exact hind.indepFun hij
  have hvar : variance X P = (n : ℝ) * variance (Y 0) P := by
    have hi (i : ℕ) : variance (Y i) P = variance (Y 0) P := (hident i).variance_eq
    rw [hsum, IndepFun.variance_sum (fun i _ => hLp i) hp]
    simp only [hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [variance_eq_sub hXLp, variance_eq_sub h0] at hvar
  change (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 =
    (n : ℝ) * ((∫ ω, Y 0 ω ^ 2 ∂P) - (∫ ω, Y 0 ω ∂P) ^ 2) at hvar
  rw [hmean] at hvar
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (∫ ω, Y 0 ω ∂P) ^ 2 :=
    mul_nonneg (mul_nonneg hn0 (sub_nonneg.mpr hnR)) (sq_nonneg _)
  change (n : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂P) ≤ (∫ ω, X ω ^ 2 ∂P)
  nlinarith only [hvar, hnonneg]

theorem main_proof : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ), iIndepFun Y P → (∀ i, IdentDistrib (Y i) (Y 0) P P) →
    ∀ n : ℕ, 1 ≤ n →
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      (∀ t : ℝ, charFun ρ t = cexp (n * (charFun (P.map (Y 0)) t - 1))) ∧
      ∀ t : ℝ,
        ‖charFun ρ t - charFun (P.map (fun ω => ∑ k ∈ Finset.range n, Y k ω)) t‖
          ≤ (n / 2 : ℝ) * ‖charFun (P.map (Y 0)) t - 1‖ ^ 2 ∧
        (MemLp (Y 0) 2 P →
          ‖charFun ρ t - charFun (P.map (fun ω => ∑ k ∈ Finset.range n, Y k ω)) t‖
            ≤ (|t| * |∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P|
                + t ^ 2 * (∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P) / 2) ^ 2 / (2 * n)) := by
  intro Ω _ P _ Y hind hident n hn
  letI : IsProbabilityMeasure (P.map (Y 0)) :=
    Measure.isProbabilityMeasure_map (hident 0).aemeasurable_fst
  obtain ⟨ρ, hρ, hchar⟩ := compound_poisson_charFun (P.map (Y 0)) (n : ℝ≥0)
  have hchar' (t : ℝ) : charFun ρ t = cexp (n * (charFun (P.map (Y 0)) t - 1)) := by
    simpa only [NNReal.coe_natCast, Complex.ofReal_natCast] using hchar t
  refine ⟨ρ, hρ, hchar', ?_⟩
  intro t
  rw [hchar' t, charFun_sum_law P Y hind hident n t]
  have hbase := exp_power_bound (charFun (P.map (Y 0)) t) (norm_charFun_le_one t) n
  refine ⟨hbase, ?_⟩
  intro h0
  obtain ⟨hmean, hsecond⟩ := sum_moments P Y hind hident n hn h0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have habs : (n : ℝ) * |∫ ω, Y 0 ω ∂P| = |∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P| := by
    rw [hmean, abs_mul, abs_of_nonneg hn0]
  let A := |t| * |∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P|
    + t ^ 2 * (∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P) / 2
  have hscale : (n : ℝ) * (|t| * |∫ ω, Y 0 ω ∂P| + t ^ 2 * (∫ ω, Y 0 ω ^ 2 ∂P) / 2)
      ≤ A := by
    calc
      _ = |t| * ((n : ℝ) * |∫ ω, Y 0 ω ∂P|)
          + t ^ 2 * ((n : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂P)) / 2 := by ring
      _ ≤ A := by
        rw [habs]
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsecond (sq_nonneg t))
            (by norm_num))
  have hsmall : (n : ℝ) * ‖charFun (P.map (Y 0)) t - 1‖ ≤ A :=
    (mul_le_mul_of_nonneg_left (charFun_moment_bound h0 t) hn0).trans hscale
  have hsquared := pow_le_pow_left₀ (mul_nonneg hn0 (norm_nonneg _)) hsmall 2
  refine hbase.trans ?_
  calc
    (n / 2 : ℝ) * ‖charFun (P.map (Y 0)) t - 1‖ ^ 2 =
        ((n : ℝ) * ‖charFun (P.map (Y 0)) t - 1‖) ^ 2 / (2 * n) := by
      field_simp [ne_of_gt hnpos] <;> ring
    _ ≤ A ^ 2 / (2 * n) := div_le_div_of_nonneg_right hsquared (by positivity)

end CompoundPoissonApproximation

theorem OMA.solution : type_of% @OMA.S_mo_196438.main := CompoundPoissonApproximation.main_proof
