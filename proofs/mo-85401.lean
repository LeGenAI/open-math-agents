import OMAStatements.S_mo_85401

namespace HalfSpacePoincareProof

open OMA.S_mo_85401
open MeasureTheory

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def unitBump (d : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem unitBump_sq_integral_pos (d : ℕ) :
    0 < ∫ x : Space d, unitBump d x ^ 2 := by
  let φ := unitBump d
  have hcompact : HasCompactSupport (fun x : Space d => φ x ^ 2) := by
    change HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ (φ : Space d → ℝ))
    exact HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2)
      φ.hasCompactSupport (by norm_num)
  have hcont : Continuous (fun x : Space d => φ x ^ 2) := φ.continuous.pow 2
  have hzero : φ (0 : Space d) = 1 :=
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hne : φ (0 : Space d) ^ 2 ≠ 0 := by
    rw [hzero, one_pow]
    exact one_ne_zero
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) hcompact (fun x => sq_nonneg (φ x)) hne

private noncomputable def rescale {d : ℕ} (R : ℝ) (c x : Space d) : Space d :=
  R⁻¹ • (x - c)

private theorem rescale_contDiff {d : ℕ} (R : ℝ) (c : Space d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rescale R c) := by
  have hsub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Space d => x - c) :=
    contDiff_id.sub contDiff_const
  exact hsub.const_smul R⁻¹

private theorem rescale_support {d : ℕ} {R : ℝ} (hR : 0 < R) (c : Space d) :
    tsupport ((unitBump d : Space d → ℝ) ∘ rescale R c) ⊆ Metric.closedBall c R := by
  change closure _ ⊆ Metric.closedBall c R
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change rescale R c x ∈ Function.support (unitBump d : Space d → ℝ) at hx
  rw [(unitBump d).support_eq] at hx
  change rescale R c x ∈ Metric.ball (0 : Space d) 1 at hx
  have hnorm := mem_ball_iff_norm.mp hx
  rw [sub_zero, rescale, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul] at hnorm
  exact mem_closedBall_iff_norm.mpr ((div_lt_one hR).mp hnorm).le

private theorem integral_rescale {d : ℕ} (f : Space d → ℝ) (c : Space d)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, f (rescale R c x)) = R ^ d * (∫ x, f x) := by
  calc
    (∫ x, f (rescale R c x)) = ∫ x : Space d, f (R⁻¹ • x) :=
      integral_sub_right_eq_self (μ := volume) (fun x : Space d => f (R⁻¹ • x)) c
    _ = R ^ d * (∫ x, f x) := by
      simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
        (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space d)) f hR)

private theorem rescale_fderiv {d : ℕ} {f : Space d → ℝ} (hf : Differentiable ℝ f)
    (R : ℝ) (c x : Space d) :
    fderiv ℝ (f ∘ rescale R c) x = R⁻¹ • fderiv ℝ f (rescale R c x) := by
  have ha : HasFDerivAt (rescale R c) (R⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) c).const_smul R⁻¹
  calc
    fderiv ℝ (f ∘ rescale R c) x =
        (fderiv ℝ f (rescale R c x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Space d)) :=
      ((hf (rescale R c x)).hasFDerivAt.comp x ha).fderiv
    _ = _ := by rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

private theorem integral_rescale_fderiv {d : ℕ} {f : Space d → ℝ} (hf : Differentiable ℝ f)
    {R : ℝ} (hR : 0 ≤ R) (c : Space d) :
    (∫ x, ‖fderiv ℝ (f ∘ rescale R c) x‖ ^ 2) =
      (R⁻¹) ^ 2 * (R ^ d * (∫ x, ‖fderiv ℝ f x‖ ^ 2)) := by
  calc
    (∫ x, ‖fderiv ℝ (f ∘ rescale R c) x‖ ^ 2) =
        ∫ x, (R⁻¹) ^ 2 * ‖fderiv ℝ f (rescale R c x)‖ ^ 2 := by
      simp only [rescale_fderiv hf R c, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hR), mul_pow]
    _ = (R⁻¹) ^ 2 * (∫ x, ‖fderiv ℝ f (rescale R c x)‖ ^ 2) := integral_const_mul _ _
    _ = _ := by rw [integral_rescale (fun x => ‖fderiv ℝ f x‖ ^ 2) c hR]

private theorem exists_scale (A B : ℝ) (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ B < R ^ 2 * A := by
  let R : ℝ := 1 + |B| / A
  have hR₁ : 1 ≤ R := by
    dsimp only [R]
    linarith only [div_nonneg (abs_nonneg B) hA.le]
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hRA : R * A = A + |B| := by
    dsimp only [R]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hA.ne']
  refine ⟨R, hR, ?_⟩
  calc
    B ≤ |B| := le_abs_self B
    _ < R * A := by
      rw [hRA]
      linarith only [hA]
    _ ≤ R ^ 2 * A := by
      have h := mul_le_mul_of_nonneg_right hR₁ hR.le
      rw [one_mul, ← pow_two] at h
      exact mul_le_mul_of_nonneg_right h hA.le

theorem main_proof : ∀ d : ℕ, 2 ≤ d →
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
      IsOpen Ω ∧ v ≠ 0 ∧ volume {l : ℝ | l • v ∈ Ω} < ⊤ ∧
      ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u →
        tsupport u ⊆ Ω →
        ∫ x, u x ^ 2 ≤ C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  intro d hd
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have heq := congrArg Fin.val h
    change (0 : ℕ) = 1 at heq
    exact zero_ne_one heq
  let Ω : Set (Space d) := {x | 0 < x i}
  let v : Space d := EuclideanSpace.single j 1
  have hopen : IsOpen Ω :=
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  refine ⟨Ω, v, hopen, ?_, ?_, ?_⟩
  · intro hv
    have heq : (1 : ℝ) = 0 := by
      simpa only [v, EuclideanSpace.single, PiLp.single_eq_same, PiLp.zero_apply] using
        congrArg (fun x : Space d => x j) hv
    exact one_ne_zero heq
  · have hs : {l : ℝ | l • v ∈ Ω} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro l hl
      change 0 < (l • v) i at hl
      have hzero : (l • v) i = 0 := by
        simp only [v, EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, if_neg hij,
          smul_zero]
      rw [hzero] at hl
      exact (lt_irrefl (0 : ℝ)) hl
    rw [hs, measure_empty]
    exact ENNReal.zero_lt_top
  · rintro ⟨C, hC⟩
    let φ : Space d → ℝ := unitBump d
    let A : ℝ := ∫ x, φ x ^ 2
    let D : ℝ := ∫ x, ‖fderiv ℝ φ x‖ ^ 2
    have hA : 0 < A := unitBump_sq_integral_pos d
    obtain ⟨R, hR, hlarge⟩ := exists_scale A (C * D) hA
    let c : Space d := (2 * R) • EuclideanSpace.single i 1
    let u : Space d → ℝ := φ ∘ rescale R c
    have hu_ball : tsupport u ⊆ Metric.closedBall c R := rescale_support hR c
    have hu_compact : HasCompactSupport u :=
      (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport u) hu_ball
    have hball : Metric.closedBall c R ⊆ Ω := by
      intro x hx
      have hc : c i = 2 * R := by
        simp only [c, EuclideanSpace.single, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
          mul_one]
      have hbound : |x i - c i| ≤ R := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (x - c) i).trans (mem_closedBall_iff_norm.mp hx)
      have hcoord := (abs_le.mp hbound).1
      change 0 < x i
      linarith only [hcoord, hc, hR]
    have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := (unitBump d).contDiff
    have hf : Differentiable ℝ φ :=
      ((unitBump d).contDiff (n := 1)).differentiable_one
    have htest := hC u (hφ.comp (rescale_contDiff R c)) hu_compact (hu_ball.trans hball)
    have hmass : (∫ x, u x ^ 2) = R ^ d * A :=
      integral_rescale (fun x => φ x ^ 2) c hR.le
    have henergy : (∫ x, ‖fderiv ℝ u x‖ ^ 2) = (R⁻¹) ^ 2 * (R ^ d * D) :=
      integral_rescale_fderiv hf hR.le c
    rw [hmass, henergy] at htest
    have hscaled : R ^ d * A ≤ R ^ d * ((R⁻¹) ^ 2 * (C * D)) := calc
      R ^ d * A ≤ C * ((R⁻¹) ^ 2 * (R ^ d * D)) := htest
      _ = _ := by ring
    have hcancel : A ≤ (R⁻¹) ^ 2 * (C * D) :=
      (mul_le_mul_iff_of_pos_left (pow_pos hR d)).mp hscaled
    have hmul := mul_le_mul_of_nonneg_left hcancel (sq_nonneg R)
    have hinv : R ^ 2 * (R⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hlarge.not_ge hmul

end HalfSpacePoincareProof

theorem OMA.solution : type_of% @OMA.S_mo_85401.main := HalfSpacePoincareProof.main_proof
