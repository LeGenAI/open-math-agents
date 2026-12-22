import OMAStatements.S_mo_102857
import Mathlib

namespace Sol
open MeasureTheory Set Real OMA.S_mo_102857

theorem quadForm_continuous {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadForm M) := by
  unfold quadForm
  exact (PiLp.continuous_ofLp 2 _).dotProduct
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))

theorem sqrt_formula (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) * (1 - Real.exp (-(t * a)))) =
      ENNReal.ofReal (2 * √π * √a) := by
  have h1 : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) * (1 - Real.exp (-(t * a)))) =
      ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal (t ^ ((1:ℝ) / 2 - 1) * Real.exp (-(s * t))) := by
    intro t ht
    have ht : 0 < t := ht
    have hcont : Continuous fun s : ℝ => t ^ ((1:ℝ) / 2 - 1) * Real.exp (-(s * t)) := by
      fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun s =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    congr 1
    rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul]
    have hI : ∫ s in (0:ℝ)..a, Real.exp (-(s * t)) = (1 - Real.exp (-(t * a))) / t := by
      have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := a)
        (fun u => Real.exp u) (neg_ne_zero.2 ht.ne')
      simp only [integral_exp, zero_mul, neg_zero, Real.exp_zero, smul_eq_mul, mul_neg] at h
      rw [h, mul_comm a t, inv_neg]
      ring
    rw [hI]
    have h32 : t ^ (-(3:ℝ) / 2) = t ^ ((1:ℝ) / 2 - 1) / t := by
      rw [show (-(3:ℝ) / 2) = ((1:ℝ) / 2 - 1) + (-1) by norm_num, Real.rpow_add ht,
        Real.rpow_neg_one]
      exact (div_eq_mul_inv _ _).symm
    rw [h32]
    ring
  have h2 : ∀ s ∈ Ioc (0:ℝ) a, ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal (t ^ ((1:ℝ) / 2 - 1) * Real.exp (-(s * t))) =
        ENNReal.ofReal (√π * s ^ (-(1:ℝ) / 2)) := by
    intro s hs
    have hs : 0 < s := hs.1
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := s) (by norm_num) hs
    have hne : (1 / s) ^ ((1:ℝ) / 2) * Real.Gamma (1 / 2) ≠ 0 := by
      have : 0 < (1 / s) ^ ((1:ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    have hint := Integrable.of_integral_ne_zero (hval ▸ hne)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le), hval]
    congr 1
    rw [Real.Gamma_one_half_eq, one_div s, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_div,
      mul_comm]
  have hm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ ((1:ℝ) / 2 - 1) * Real.exp (-(p.2 * p.1))) := by
    fun_prop
  have hfin : ∫ s in (0:ℝ)..a, s ^ (-(1:ℝ) / 2) = 2 * √a := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [show -(1:ℝ) / 2 + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
    ring
  have hint2 : IntegrableOn (fun s : ℝ => √π * s ^ (-(1:ℝ) / 2)) (Ioc 0 a) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1:ℝ) / 2)
      (by norm_num)).1).const_mul _
  calc ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) * (1 - Real.exp (-(t * a))))
      = ∫⁻ t in Ioi (0:ℝ), ∫⁻ s in Ioc (0:ℝ) a,
          ENNReal.ofReal (t ^ ((1:ℝ) / 2 - 1) * Real.exp (-(s * t))) :=
        setLIntegral_congr_fun measurableSet_Ioi h1
    _ = ∫⁻ s in Ioc (0:ℝ) a, ∫⁻ t in Ioi (0:ℝ),
          ENNReal.ofReal (t ^ ((1:ℝ) / 2 - 1) * Real.exp (-(s * t))) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal (√π * s ^ (-(1:ℝ) / 2)) :=
        setLIntegral_congr_fun measurableSet_Ioc h2
    _ = ENNReal.ofReal (∫ s in Ioc (0:ℝ) a, √π * s ^ (-(1:ℝ) / 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint2
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
            mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt hs.1) _))).symm
    _ = ENNReal.ofReal (2 * √π * √a) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ha, hfin]
      ring_nf

theorem diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (d : Fin n → ℝ),
      (∀ i, 0 ≤ d i) ∧ (∀ x, quadForm M x = ∑ i, d i * (e x i) ^ 2) ∧
      (∀ t : ℝ, (1 + t • M).det = ∏ i, (1 + t * d i)) := by
  have hH : M.IsHermitian := hM.1
  have hspec : M = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hH.eigenvalues * star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    have h := hH.spectral_theorem
    have hd : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) = hH.eigenvalues := by
      funext i
      simp
    rw [hd, Unitary.conjStarAlgAut_apply] at h
    exact h
  have he : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n), hH.eigenvectorBasis.repr x i =
      Matrix.mulVec (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) (WithLp.ofLp x) i := by
    intro x i
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨U, d, hd, hUU', hdec, he'⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      (∀ i, 0 ≤ d i) ∧ U * star U = 1 ∧ M = U * Matrix.diagonal d * star U ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        hH.eigenvectorBasis.repr x i = Matrix.mulVec (star U) (WithLp.ofLp x) i :=
    ⟨_, _, hM.eigenvalues_nonneg, Unitary.coe_mul_star_self _, hspec, he⟩
  refine ⟨hH.eigenvectorBasis.repr, d, hd, fun x => ?_, fun t => ?_⟩
  · simp only [he']
    unfold quadForm
    conv_lhs => rw [hdec]
    have hv : Matrix.vecMul (WithLp.ofLp x) U = Matrix.mulVec (star U) (WithLp.ofLp x) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mulVec_transpose]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hv]
    generalize Matrix.mulVec (star U) (WithLp.ofLp x) = y
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hdiag : Matrix.diagonal (fun i => 1 + t * d i) = 1 + t • Matrix.diagonal d := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Matrix.one_apply_ne h]
    have hconj : 1 + t • M = U * Matrix.diagonal (fun i => 1 + t * d i) * star U := by
      conv_lhs => rw [hdec]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU', Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det U), mul_assoc,
      ← Matrix.det_mul, hUU', Matrix.det_one, mul_one, Matrix.det_diagonal]

theorem gauss {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-‖x‖ ^ 2 - t * quadForm M x)) ∧
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2 - t * quadForm M x) =
      π ^ ((n : ℝ) / 2) * (1 + t • M).det ^ (-(1:ℝ) / 2) := by
  obtain ⟨e, d, hd, hq, hdet⟩ := diag M hM
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, c = fun i => 1 + t * d i := ⟨_, rfl⟩
  have hcpos : ∀ i, 0 < c i := fun i => by
    rw [hc]
    have := mul_nonneg ht (hd i)
    linarith
  have hdet' : (1 + t • M).det = ∏ i, c i := by rw [hdet t, hc]
  have hfg : ∀ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2 - t * quadForm M x) =
      ∏ i, Real.exp (-c i * (WithLp.ofLp (e x)) i ^ 2) := by
    intro x
    have hn : ‖x‖ ^ 2 = ∑ i, (e x i) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map e x, EuclideanSpace.real_norm_sq_eq]
    rw [hn, hq x, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; ring
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => WithLp.ofLp (e x))
      volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp e.measurePreserving
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) => WithLp.ofLp (e x)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding.comp
      e.toHomeomorph.measurableEmbedding
  have hgi : Integrable (fun y : Fin n → ℝ => ∏ i, Real.exp (-c i * y i ^ 2)) :=
    Integrable.fintype_prod (f := fun i (s : ℝ) => Real.exp (-c i * s ^ 2))
      (μ := fun _ => volume) (fun i => integrable_exp_neg_mul_sq (hcpos i))
  refine ⟨?_, ?_⟩
  · have := (hmp.integrable_comp_emb hemb).2 hgi
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    exact (hfg x).symm
  · calc ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2 - t * quadForm M x)
        = ∫ x : EuclideanSpace ℝ (Fin n), (fun y : Fin n → ℝ => ∏ i, Real.exp (-c i * y i ^ 2))
            (WithLp.ofLp (e x)) := integral_congr_ae (Filter.Eventually.of_forall hfg)
      _ = ∫ y : Fin n → ℝ, ∏ i, Real.exp (-c i * y i ^ 2) :=
          hmp.integral_comp hemb (fun y : Fin n → ℝ => ∏ i, Real.exp (-c i * y i ^ 2))
      _ = ∏ i, ∫ s : ℝ, Real.exp (-c i * s ^ 2) :=
          integral_fintype_prod_volume_eq_prod (fun i (s : ℝ) => Real.exp (-c i * s ^ 2))
      _ = ∏ i, (π ^ ((1:ℝ) / 2) * (c i) ^ (-(1:ℝ) / 2)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [integral_gaussian, Real.sqrt_eq_rpow, Real.div_rpow Real.pi_pos.le (hcpos i).le,
            neg_div, Real.rpow_neg (hcpos i).le, div_eq_mul_inv]
      _ = π ^ ((n : ℝ) / 2) * (1 + t • M).det ^ (-(1:ℝ) / 2) := by
          rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ => (hcpos i).le), hdet',
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul Real.pi_pos.le]
          congr 2
          ring

theorem polar {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2)) =
      (∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n)) *
        ENNReal.ofReal (Real.Gamma (((n:ℝ) + 1) / 2) / 2) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hhom : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin n)),
      quadForm M (r • u) = r ^ 2 * quadForm M u := by
    intro r u
    simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    ring
  have hG : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0:ℝ),
      ENNReal.ofReal (√(quadForm M ((homeomorphUnitSphereProd _).symm p).1) *
        Real.exp (-‖((homeomorphUnitSphereProd _).symm p).1‖ ^ 2)) =
      ENNReal.ofReal (√(quadForm M p.1.1)) * ENNReal.ofReal (p.2.1 * Real.exp (-p.2.1 ^ 2)) := by
    rintro ⟨u, r, hr⟩
    have hr : 0 < r := hr
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    simp only [hhom, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.1 u.2,
      mul_one]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr.le]
    congr 1
    ring
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 + 1 = n := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hmom : ∫ r in Ioi (0:ℝ), r ^ n * Real.exp (-r ^ 2) =
      Real.Gamma (((n:ℝ) + 1) / 2) / 2 := by
    have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := n) two_pos
      (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    simp only [Real.rpow_natCast, Real.rpow_two] at h
    rw [h]
    ring
  have hGpos : 0 < Real.Gamma (((n:ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hmomint : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-r ^ 2)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hmom]; positivity)
  have hrad : ∫⁻ r, ENNReal.ofReal (r.1 * Real.exp (-r.1 ^ 2))
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) =
      ENNReal.ofReal (Real.Gamma (((n:ℝ) + 1) / 2) / 2) := by
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop)]
    simp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
        ENNReal.ofReal (r * Real.exp (-r ^ 2)))]
    rw [← hmom, ofReal_integral_eq_lintegral_ofReal hmomint
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
        mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_assoc, ← pow_succ, hk]
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hA : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ENNReal.ofReal (√(quadForm M u.1)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.comp ((quadForm_continuous M).comp continuous_subtype_val)).measurable)
  have hB : Measurable fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.1 * Real.exp (-r.1 ^ 2)) := by
    fun_prop
  calc ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2))
      = ∫⁻ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2)) := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (√(quadForm M x.1) * Real.exp (-‖x.1‖ ^ 2)) ∂(volume.comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton 0).compl
          (fun x => ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2)))).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          (fun p => ENNReal.ofReal (√(quadForm M ((homeomorphUnitSphereProd _).symm p).1) *
            Real.exp (-‖((homeomorphUnitSphereProd _).symm p).1‖ ^ 2)))
            (homeomorphUnitSphereProd _ x) ∂(volume.comap Subtype.val) := by
        simp only [Homeomorph.symm_apply_apply]
    _ = ∫⁻ p, ENNReal.ofReal (√(quadForm M ((homeomorphUnitSphereProd _).symm p).1) *
            Real.exp (-‖((homeomorphUnitSphereProd _).symm p).1‖ ^ 2))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) :=
        hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
          (fun p => ENNReal.ofReal (√(quadForm M ((homeomorphUnitSphereProd _).symm p).1) *
            Real.exp (-‖((homeomorphUnitSphereProd _).symm p).1‖ ^ 2)))
    _ = ∫⁻ p, ENNReal.ofReal (√(quadForm M p.1.1)) * ENNReal.ofReal (p.2.1 * Real.exp (-p.2.1 ^ 2))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) :=
        lintegral_congr hG
    _ = _ := by
        rw [lintegral_prod_mul hA.aemeasurable hB.aemeasurable, hrad]
        rfl

theorem tonelli {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    ENNReal.ofReal (π ^ ((n : ℝ) / 2)) *
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radialIntegrand M t) =
      ENNReal.ofReal (2 * √π) *
        ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2)) := by
  have hqm : Measurable (quadForm M) := (quadForm_continuous M).measurable
  have hq0 : ∀ x, 0 ≤ quadForm M x := fun x => by
    have := hM.dotProduct_mulVec_nonneg (WithLp.ofLp x)
    simpa [quadForm] using this
  have hψm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (p.1 ^ (-(3:ℝ) / 2) *
        (Real.exp (-‖p.2‖ ^ 2) - Real.exp (-‖p.2‖ ^ 2 - p.1 * quadForm M p.2))) := by
    fun_prop
  have hi : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (π ^ ((n:ℝ) / 2)) *
      ENNReal.ofReal (radialIntegrand M t) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) *
        (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖x‖ ^ 2 - t * quadForm M x))) := by
    intro t ht
    have ht : 0 < t := ht
    obtain ⟨hI1, hE1⟩ := gauss M hM t ht.le
    obtain ⟨hI0, hE0⟩ := gauss M hM 0 le_rfl
    simp only [zero_mul, sub_zero, zero_smul, add_zero, Matrix.det_one, Real.one_rpow,
      mul_one] at hI0 hE0
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) => t ^ (-(3:ℝ) / 2) *
        (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖x‖ ^ 2 - t * quadForm M x))) :=
      (hI0.sub hI1).const_mul _
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _),
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => ?_)]
    · congr 1
      rw [integral_const_mul, integral_sub hI0 hI1, hE0, hE1]
      unfold radialIntegrand
      ring
    · apply mul_nonneg (Real.rpow_nonneg ht.le _)
      have : Real.exp (-‖x‖ ^ 2 - t * quadForm M x) ≤ Real.exp (-‖x‖ ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [hq0 x])
      linarith
  have hii : ∀ x : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) *
        (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖x‖ ^ 2 - t * quadForm M x))) =
      ENNReal.ofReal (2 * √π) * ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2)) := by
    intro x
    have hfx : ∀ t : ℝ, ENNReal.ofReal (t ^ (-(3:ℝ) / 2) *
        (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖x‖ ^ 2 - t * quadForm M x))) =
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) *
          ENNReal.ofReal (t ^ (-(3:ℝ) / 2) * (1 - Real.exp (-(t * quadForm M x)))) := by
      intro t
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [sub_eq_add_neg (-‖x‖ ^ 2), Real.exp_add]
      ring
    simp_rw [hfx]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sqrt_formula _ (hq0 x),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * √π)]
    congr 1
    ring
  calc ENNReal.ofReal (π ^ ((n:ℝ) / 2)) * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radialIntegrand M t)
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (π ^ ((n:ℝ) / 2)) *
          ENNReal.ofReal (radialIntegrand M t) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖x‖ ^ 2 - t * quadForm M x))) :=
        setLIntegral_congr_fun measurableSet_Ioi hi
    _ = ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (-(3:ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2) - Real.exp (-‖x‖ ^ 2 - t * quadForm M x))) :=
        lintegral_lintegral_swap hψm.aemeasurable
    _ = ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (2 * √π) *
          ENNReal.ofReal (√(quadForm M x) * Real.exp (-‖x‖ ^ 2)) := lintegral_congr hii
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem sphere_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    ∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n) < ⊤ := by
  obtain ⟨e, d, hd, hq, -⟩ := diag M hM
  have hbound : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      √(quadForm M u.1) ≤ √(∑ i, d i) := by
    intro u
    apply Real.sqrt_le_sqrt
    rw [hq]
    have hnorm : ∑ i, (e u.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map,
        mem_sphere_zero_iff_norm.1 u.2, one_pow]
    calc ∑ i, d i * (e u.1 i) ^ 2 ≤ ∑ i, (∑ j, d j) * (e u.1 i) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)) (sq_nonneg _)
      _ = ∑ j, d j := by rw [← Finset.mul_sum, hnorm, mul_one]
  haveI : IsFiniteMeasure (sphereMeasure n) := by
    unfold sphereMeasure
    infer_instance
  calc ∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n)
      ≤ ∫⁻ _u, ENNReal.ofReal (√(∑ i, d i)) ∂(sphereMeasure n) :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hbound u)
    _ = ENNReal.ofReal (√(∑ i, d i)) * sphereMeasure n univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem radial_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (t : ℝ)
    (ht : 0 < t) : 0 ≤ radialIntegrand M t := by
  obtain ⟨e, d, hd, -, hdet⟩ := diag M hM
  have h1 : 1 ≤ (1 + t • M).det := by
    rw [hdet]
    calc (1:ℝ) = ∏ _i : Fin n, (1:ℝ) := by simp
      _ ≤ ∏ i, (1 + t * d i) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun i _ => le_add_of_nonneg_right (mul_nonneg ht.le (hd i)))
  unfold radialIntegrand
  apply mul_nonneg (Real.rpow_nonneg ht.le _)
  have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(1:ℝ) / 2 ≤ 0)
  linarith

theorem radial_measurable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (radialIntegrand M) := by
  have hdet : Continuous fun t : ℝ => (1 + t • M).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  unfold radialIntegrand
  exact (measurable_id.pow_const _).mul (measurable_const.sub (hdet.measurable.pow_const _))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_102857.main := by
  open MeasureTheory Set Real OMA.S_mo_102857 in
  intro n M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hr : radialIntegrand M = fun _ => 0 := by
      funext t
      simp [radialIntegrand, Matrix.det_isEmpty]
    have hs : sphereMeasure 0 = 0 := by
      unfold sphereMeasure
      exact (Measure.toSphere_eq_zero_iff_finrank _).2 (by simp)
    refine ⟨by rw [hr]; exact integrableOn_zero, ?_⟩
    simp [sphereIntegral, hs, hr]
  · set S := ∫⁻ u, ENNReal.ofReal (√(quadForm M u.1)) ∂(sphereMeasure n) with hSdef
    set J := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radialIntegrand M t) with hJdef
    have hT := Sol.tonelli M hM
    rw [Sol.polar hn M] at hT
    have hSf : S < ⊤ := Sol.sphere_fin M hM
    have hpi : 0 < π ^ ((n:ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have hJf : J < ⊤ := by
      have h1 : ENNReal.ofReal (π ^ ((n:ℝ) / 2)) * J < ⊤ := by
        rw [hT]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hSf ENNReal.ofReal_lt_top)
      rcases ENNReal.mul_lt_top_iff.1 h1 with h | h | h
      · exact h.2
      · exact absurd h (ENNReal.ofReal_pos.2 hpi).ne'
      · rw [h]; exact ENNReal.zero_lt_top
    have hnn' : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] radialIntegrand M :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => Sol.radial_nonneg M hM t ht
    have hmeas : AEStronglyMeasurable (radialIntegrand M) (volume.restrict (Ioi (0:ℝ))) :=
      (Sol.radial_measurable M).aestronglyMeasurable
    have hint : IntegrableOn (radialIntegrand M) (Ioi 0) :=
      ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn').2 hJf⟩
    refine ⟨hint, ?_⟩
    have hS : sphereIntegral n M = S.toReal := by
      unfold sphereIntegral
      exact integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun u => Real.sqrt_nonneg _)
        ((Real.continuous_sqrt.comp (Sol.quadForm_continuous M)).comp
          continuous_subtype_val).aestronglyMeasurable
    have hJ : ∫ t in Ioi (0:ℝ), radialIntegrand M t = J.toReal :=
      integral_eq_lintegral_of_nonneg_ae hnn' hmeas
    rw [hS, hJ]
    have hG : 0 < Real.Gamma (((n:ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have hT' := congrArg ENNReal.toReal hT
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi.le,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 * √π),
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ Real.Gamma (((n:ℝ) + 1) / 2) / 2)] at hT'
    have hpow : π ^ (((n:ℝ) - 1) / 2) = π ^ ((n:ℝ) / 2) / √π := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]
      congr 1
      ring
    rw [hpow, div_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination (-1 : ℝ) * hT'
