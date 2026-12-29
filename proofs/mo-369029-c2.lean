import OMAStatements.S_mo_369029_c2

namespace OMA.S_mo_369029_c2

open MeasureTheory Filter
open scoped Topology

section Bumps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Cut off a linear form without changing its derivative at the origin.
private lemma bump_with_gradient (v : E) :
    ∃ h : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ z, 1 ≤ ‖z‖ → h z = 0) ∧ gradient h 0 = v := by
  let χ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E v
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun z => χ z) := χ.contDiff
  refine ⟨fun z => χ z * L z, hχ.mul L.contDiff, ?_, ?_⟩
  · intro z hz
    change χ z * L z = 0
    have he : χ z = 0 := by
      apply χ.zero_of_le_dist
      rw [dist_zero_right]
      exact hz
    rw [he, zero_mul]
  · have he : (fun z => χ z * L z) =ᶠ[𝓝 (0 : E)] (fun z => L z) := by
      filter_upwards [χ.eventuallyEq_one] with z hz
      change χ z = 1 at hz
      change χ z * L z = L z
      rw [hz, one_mul]
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    exact L.hasFDerivAt.congr_of_eventuallyEq he

private lemma smooth_rescaling {h : E → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (x : E) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E => r • h (r⁻¹ • (y - x))) := by
  have hid : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => y) := contDiff_id
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => r⁻¹ • (y - x)) :=
    (hid.sub (contDiff_const (c := x))).const_smul r⁻¹
  exact (hh.comp hu).const_smul r

-- The two scale factors cancel in the chain rule.
private lemma gradient_rescaling {h : E → ℝ} (hh : Differentiable ℝ h)
    (x y : E) {r : ℝ} (hr : 0 < r) :
    gradient (fun z : E => r • h (r⁻¹ • (z - x))) y = gradient h (r⁻¹ • (y - x)) := by
  let u : E → E := fun z => r⁻¹ • (z - x)
  have ht : HasFDerivAt (fun z : E => z - x) (ContinuousLinearMap.id ℝ E) y :=
    hasFDerivAt_sub_const x
  have hu : HasFDerivAt u (r⁻¹ • ContinuousLinearMap.id ℝ E) y := ht.const_smul r⁻¹
  have hc := ((hh (u y)).hasFDerivAt.comp y hu).const_smul r
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_inv_smul₀ hr.ne'] at hc
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, toDual_gradient]
  exact hc

private lemma support_rescaling {h : E → ℝ} (hh : ∀ z, 1 ≤ ‖z‖ → h z = 0)
    (x : E) {r : ℝ} (hr : 0 < r) :
    tsupport (fun y : E => r • h (r⁻¹ • (y - x))) ⊆ Metric.closedBall x r := by
  unfold tsupport
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  rw [mem_closedBall_iff_norm]
  by_contra hn
  have hlarge : 1 ≤ ‖r⁻¹ • (y - x)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr, mul_one]
    exact le_of_not_ge hn
  apply (Function.mem_support.mp hy)
  change r • h (r⁻¹ • (y - x)) = 0
  rw [hh _ hlarge, smul_zero]

private lemma gradient_integral_eq [MeasurableSpace E] {μ : Measure E}
    {Ω : Set E} {f : E → ℝ} (hs : tsupport f ⊆ Ω) :
    (∫ y in Ω, ‖gradient f y‖ ^ 2 ∂μ) = ∫ y, ‖gradient f y‖ ^ 2 ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hzero : y ∉ tsupport f := fun h => hy (hs h)
  change ‖gradient f y‖ ^ 2 = 0
  rw [gradient, fderiv_of_notMem_tsupport ℝ hzero, map_zero, norm_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0)]

end Bumps

set_option maxHeartbeats 400000 in
private lemma integral_rescaling {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (∫ y : EuclideanSpace ℝ (Fin d), g (r⁻¹ • (y - x))) = r ^ d * ∫ z, g z := by
  calc
    _ = ∫ y : EuclideanSpace ℝ (Fin d), g (r⁻¹ • y) :=
      integral_sub_right_eq_self (μ := volume)
        (fun y : EuclideanSpace ℝ (Fin d) => g (r⁻¹ • y)) x
    _ = r ^ d * ∫ z, g z := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume g hr.le,
        finrank_euclideanSpace_fin, smul_eq_mul]

private lemma small_radius {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {x : X}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) {d : ℕ} (hd : 0 < d) (M A : ℝ) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Ω ∧ M * Real.sqrt (r ^ d * A) < 1 := by
  have hc : ContinuousAt (fun r : ℝ => M * Real.sqrt (r ^ d * A)) 0 := by fun_prop
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), M * Real.sqrt (r ^ d * A) < 1 := by
    apply hc.eventually_lt (continuousAt_const (y := (1 : ℝ)))
    simp only [zero_pow hd.ne', zero_mul, Real.sqrt_zero, mul_zero, zero_lt_one]
  have hs := eventually_closedBall_subset (hΩ.mem_nhds hx)
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hs.and he)
  refine ⟨r, hr, h ?_⟩
  rw [Real.closedBall_eq_Icc]
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 400000 in
private lemma point_counterexample {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (M : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
        M * Real.sqrt (∫ y in Ω, ‖gradient f y‖ ^ 2) < ‖gradient f x‖ := by
  let v := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp only [v, EuclideanSpace.single, PiLp.norm_single, norm_one]
  obtain ⟨h, hh, hz, h0⟩ := bump_with_gradient v
  obtain ⟨r, hr, hball, hsmall⟩ :=
    small_radius hΩ hx hd M (∫ z, ‖gradient h z‖ ^ 2)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => r • h (r⁻¹ • (y - x))
  have hs : tsupport f ⊆ Metric.closedBall x r := support_rescaling hz x hr
  have hsub : tsupport f ⊆ Ω := hs.trans hball
  have hcompact : HasCompactSupport f :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport f) hs
  refine ⟨f, smooth_rescaling hh x r, hcompact, hsub, ?_⟩
  have hg (y) : gradient f y = gradient h (r⁻¹ • (y - x)) :=
    gradient_rescaling (hh.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) x y hr
  have henergy : (∫ y in Ω, ‖gradient f y‖ ^ 2) = r ^ d * ∫ z, ‖gradient h z‖ ^ 2 := by
    rw [gradient_integral_eq hsub]
    simp only [hg]
    exact integral_rescaling (fun z => ‖gradient h z‖ ^ 2) x hr
  rw [henergy, hg x, sub_self, smul_zero, h0, hv]
  exact hsmall

section Intervals

variable {Ω : Set ℝ}

private lemma square_integral_mono {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {s : Set ℝ} (hs : s ⊆ Ω) :
    (∫ t in s, g t ^ 2) ≤ ∫ t in Ω, g t ^ 2 :=
  integral_mono_measure (f := fun t => g t ^ 2) (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall fun t => sq_nonneg (g t)) hg.integrable_sq

-- With B the integral of g, integrate the inequality 2 B g ≤ B² + g².
private lemma short_integral_sq {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {u v : ℝ} (huv : u ≤ v) (hlen : v - u ≤ 1) (hs : Set.Ioc u v ⊆ Ω) :
    (∫ t in Set.Ioc u v, g t) ^ 2 ≤ ∫ t in Ω, g t ^ 2 := by
  have hl : MemLp g 2 (volume.restrict (Set.Ioc u v)) :=
    hg.mono_measure (Measure.restrict_mono hs le_rfl)
  have h1 : Integrable g (volume.restrict (Set.Ioc u v)) := hl.integrable one_le_two
  let B := ∫ t in Set.Ioc u v, g t
  have hc : Integrable (fun _ : ℝ => B ^ 2) (volume.restrict (Set.Ioc u v)) :=
    integrable_const _
  have hm : (∫ t in Set.Ioc u v, (2 * B) * g t) ≤
      ∫ t in Set.Ioc u v, B ^ 2 + g t ^ 2 := by
    refine integral_mono (h1.const_mul (2 * B)) (hc.add hl.integrable_sq) ?_
    intro t
    change 2 * B * g t ≤ B ^ 2 + g t ^ 2
    linarith only [sq_nonneg (g t - B)]
  rw [integral_const_mul, integral_add hc hl.integrable_sq, setIntegral_const,
    Real.volume_real_Ioc_of_le huv, smul_eq_mul] at hm
  change 2 * B * B ≤ (v - u) * B ^ 2 + (∫ t in Set.Ioc u v, g t ^ 2) at hm
  refine le_trans ?_ (square_integral_mono hg hs)
  change B ^ 2 ≤ ∫ t in Set.Ioc u v, g t ^ 2
  linarith only [hm, mul_le_mul_of_nonneg_right hlen (sq_nonneg B)]

private lemma variation_sq {f f' f'' : ℝ → ℝ} (hf : IsH2 Ω f f' f'')
    {a b x y : ℝ} (hs : Set.Icc a b ⊆ Ω) (hlen : b - a ≤ 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    (f' y - f' x) ^ 2 ≤ ∫ t in Ω, f'' t ^ 2 := by
  have hu : a ≤ min x y := le_min hx.1 hy.1
  have hv : max x y ≤ b := max_le hx.2 hy.2
  have hxy : Set.Icc (min x y) (max x y) ⊆ Ω := (Set.Icc_subset_Icc hu hv).trans hs
  have hshort : max x y - min x y ≤ 1 := by linarith only [hu, hv, hlen]
  have he := hf.integral_eq x (hs hx) y (hs hy) hxy
  rw [← sq_abs (f' y - f' x), he, intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    sq_abs]
  exact short_integral_sq hf.memLp'' min_le_max hshort
    (Set.Ioc_subset_Icc_self.trans hxy)

-- If a constant is bounded by twice the squared derivative, integrate over the interval.
private lemma average_lower_bound {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    {a b C : ℝ} (hab : a ≤ b) (hs : Set.Icc a b ⊆ Ω)
    (hC : ∀ y ∈ Set.Icc a b, C ≤ 2 * g y ^ 2) :
    (b - a) * C ≤ 2 * ∫ y in Ω, g y ^ 2 := by
  have hl : MemLp g 2 (volume.restrict (Set.Icc a b)) :=
    hg.mono_measure (Measure.restrict_mono hs le_rfl)
  have hm : (∫ _ in Set.Icc a b, C) ≤ ∫ y in Set.Icc a b, 2 * g y ^ 2 :=
    setIntegral_mono_on (μ := volume) (s := Set.Icc a b)
      (f := fun _ => C) (g := fun y => 2 * g y ^ 2)
      (integrable_const C) (hl.integrable_sq.const_mul 2) measurableSet_Icc hC
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul,
    integral_const_mul] at hm
  exact le_trans hm (mul_le_mul_of_nonneg_left (square_integral_mono hg hs) zero_le_two)

private lemma interval_bound {f f' f'' : ℝ → ℝ} (hf : IsH2 Ω f f' f'')
    {a b x ℓ : ℝ} (hpos : 0 < ℓ) (hle : ℓ ≤ 1) (hlen : b - a = ℓ)
    (hx : x ∈ Set.Icc a b) (hs : Set.Icc a b ⊆ Ω) :
    |f' x| ^ 2 ≤ Real.sqrt (2 / ℓ) ^ 2 *
      ((∫ y in Ω, |f' y| ^ 2) + ∫ y in Ω, |f'' y| ^ 2) := by
  let D := ∫ t in Ω, f'' t ^ 2
  have hD : 0 ≤ D := integral_nonneg (fun t => sq_nonneg (f'' t))
  have hC : ∀ y ∈ Set.Icc a b, f' x ^ 2 - 2 * D ≤ 2 * f' y ^ 2 := by
    intro y hy
    have hvar : (f' y - f' x) ^ 2 ≤ D :=
      variation_sq hf hs (by linarith only [hlen, hle]) hx hy
    linarith only [hvar, sq_nonneg (2 * f' y - f' x)]
  have hm := average_lower_bound hf.memLp' (le_trans hx.1 hx.2) hs hC
  rw [hlen] at hm
  simp only [sq_abs]
  rw [Real.sq_sqrt (div_pos zero_lt_two hpos).le, div_mul_eq_mul_div, le_div_iff₀ hpos]
  change f' x ^ 2 * ℓ ≤ 2 * ((∫ y in Ω, f' y ^ 2) + D)
  linarith only [hm, mul_le_mul_of_nonneg_right hle hD]

private lemma inner_interval (hΩ : IsOpen Ω) {c : ℝ} (hc : c ∈ Ω) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ Set.Icc (c - ℓ) (c + ℓ) ⊆ Ω := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hc)
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  rw [← Real.closedBall_eq_Icc]
  exact (Metric.closedBall_subset_closedBall (min_le_left r 1)).trans hs

private lemma interval_at_point (hconn : Ω.OrdConnected) {c ℓ : ℝ} (hp : 0 < ℓ)
    (hs : Set.Icc (c - ℓ) (c + ℓ) ⊆ Ω) {x : ℝ} (hx : x ∈ Ω) :
    ∃ a b : ℝ, b - a = ℓ ∧ x ∈ Set.Icc a b ∧ Set.Icc a b ⊆ Ω := by
  rcases le_total x c with h | h
  · have hright : c + ℓ ∈ Ω := hs ⟨by linarith, le_rfl⟩
    refine ⟨x, x + ℓ, by ring, ⟨le_rfl, by linarith⟩, ?_⟩
    exact (Set.Icc_subset_Icc le_rfl (by linarith : x + ℓ ≤ c + ℓ)).trans
      (hconn.out hx hright)
  · have hleft : c - ℓ ∈ Ω := hs ⟨le_rfl, by linarith⟩
    refine ⟨x - ℓ, x, by ring, ⟨by linarith, le_rfl⟩, ?_⟩
    exact (Set.Icc_subset_Icc (by linarith : c - ℓ ≤ x - ℓ) le_rfl).trans
      (hconn.out hleft hx)

end Intervals

theorem main_proof :
    (∀ d : ℕ, 0 < d → ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsOpen Ω → ∀ x ∈ Ω, ∀ M : ℝ,
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
          M * Real.sqrt (∫ y in Ω, ‖gradient f y‖ ^ 2) < ‖gradient f x‖) ∧
    (∀ Ω : Set ℝ, IsOpen Ω → ∀ x ∈ Ω, ∃ M : ℝ, 0 < M ∧
      ∀ f f' f'' : ℝ → ℝ, IsH2 Ω f f' f'' →
        |f' x| ^ 2 ≤ M ^ 2 * ((∫ y in Ω, |f' y| ^ 2) + ∫ y in Ω, |f'' y| ^ 2)) ∧
    (∀ Ω : Set ℝ, IsOpen Ω → Ω.OrdConnected → Ω.Nonempty → ∃ M : ℝ, 0 < M ∧
      ∀ f f' f'' : ℝ → ℝ, IsH2 Ω f f' f'' → ∀ x ∈ Ω,
        |f' x| ^ 2 ≤ M ^ 2 * ((∫ y in Ω, |f' y| ^ 2) + ∫ y in Ω, |f'' y| ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd Ω hΩ x hx M
    exact point_counterexample hd hΩ hx M
  · intro Ω hΩ x hx
    obtain ⟨ℓ, hp, hle, hs⟩ := inner_interval hΩ hx
    refine ⟨Real.sqrt (2 / ℓ), Real.sqrt_pos.mpr (div_pos zero_lt_two hp), ?_⟩
    intro f f' f'' hf
    have hsub : Set.Icc x (x + ℓ) ⊆ Ω :=
      (Set.Icc_subset_Icc (by linarith : x - ℓ ≤ x) le_rfl).trans hs
    exact interval_bound hf hp hle (by ring : x + ℓ - x = ℓ)
      ⟨le_rfl, by linarith⟩ hsub
  · intro Ω hΩ hconn hne
    obtain ⟨c, hc⟩ := hne
    obtain ⟨ℓ, hp, hle, hs⟩ := inner_interval hΩ hc
    refine ⟨Real.sqrt (2 / ℓ), Real.sqrt_pos.mpr (div_pos zero_lt_two hp), ?_⟩
    intro f f' f'' hf x hx
    obtain ⟨a, b, hlen, hmem, hsub⟩ := interval_at_point hconn hp hs hx
    exact interval_bound hf hp hle hlen hmem hsub

end OMA.S_mo_369029_c2

theorem OMA.solution : type_of% @OMA.S_mo_369029_c2.main := OMA.S_mo_369029_c2.main_proof
