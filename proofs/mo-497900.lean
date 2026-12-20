import OMAStatements.S_mo_497900
import Mathlib

open OMA.S_mo_497900
open Filter Asymptotics
open scoped ContDiff Topology

namespace Sol

noncomputable section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-! ## Vectors are determined by the continuous dual -/

theorem dual_ext [SeparatingDual ℝ E] {x y : E} (h : ∀ ℓ : E →L[ℝ] ℝ, ℓ x = ℓ y) : x = y :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr h

/-! ## Velocities from smooth secants -/

theorem plot_hasDerivAt {q : ℝ → E} (hq : WeakPlot q) (ℓ : E →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun s => ℓ (q s)) (deriv (fun s => ℓ (q s)) t) t :=
  (((hq ℓ).differentiable (by simp)) t).hasDerivAt

theorem secant_deriv {γ q : ℝ → E} (t : ℝ) (hq : WeakPlot q)
    (hγ : ∀ s : ℝ, γ (t + s) = γ t + s • q s) (ℓ : E →L[ℝ] ℝ) :
    HasDerivAt (fun s => ℓ (γ s)) (ℓ (q 0)) t := by
  have h1 : HasDerivAt (fun s => ℓ (γ t) + s * ℓ (q s)) (ℓ (q 0)) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).mul (plot_hasDerivAt hq ℓ 0)).const_add (ℓ (γ t))
    exact this.congr_deriv (by simp)
  have h2 : (fun s => ℓ (γ t) + s * ℓ (q s)) = fun s => ℓ (γ (t + s)) := by
    funext s
    rw [hγ s, map_add, map_smul, smul_eq_mul]
  rw [h2] at h1
  have h3 : HasDerivAt (fun s => ℓ (γ (t + s))) (ℓ (q 0)) (t - t) := by
    rw [sub_self]; exact h1
  have h4 := h3.comp_sub_const t t
  have h5 : (fun x => ℓ (γ (t + (x - t)))) = fun s => ℓ (γ s) := by
    funext x
    rw [add_sub_cancel]
  rw [h5] at h4
  exact h4

def dvec (hE : HasSmoothSecants E) (γ : ℝ → E) (hγ : WeakPlot γ) (t : ℝ) : E :=
  (Classical.choose (hE γ hγ t)) 0

theorem dvec_spec (hE : HasSmoothSecants E) (γ : ℝ → E) (hγ : WeakPlot γ) (t : ℝ)
    (ℓ : E →L[ℝ] ℝ) : HasDerivAt (fun s => ℓ (γ s)) (ℓ (dvec hE γ hγ t)) t := by
  obtain ⟨hq, hrel⟩ := Classical.choose_spec (hE γ hγ t)
  exact secant_deriv t hq hrel ℓ

theorem dvec_eq (hE : HasSmoothSecants E) (γ : ℝ → E) (hγ : WeakPlot γ) (ℓ : E →L[ℝ] ℝ) :
    (fun t => ℓ (dvec hE γ hγ t)) = deriv (fun s => ℓ (γ s)) := by
  funext t
  exact ((dvec_spec hE γ hγ t ℓ).deriv).symm

theorem dvec_plot (hE : HasSmoothSecants E) (γ : ℝ → E) (hγ : WeakPlot γ) :
    WeakPlot (dvec hE γ hγ) := by
  intro ℓ
  rw [dvec_eq hE γ hγ ℓ]
  exact (contDiff_infty_iff_deriv.mp (hγ ℓ)).2

theorem curveDeriv_iff [SeparatingDual ℝ E] (hE : HasSmoothSecants E) (γ : ℝ → E)
    (hγ : WeakPlot γ) (w : ℝ → E) : IsCurveDerivative γ w ↔ w = dvec hE γ hγ := by
  constructor
  · intro hw
    funext t
    exact dual_ext (fun ℓ => (hw t ℓ).unique (dvec_spec hE γ hγ t ℓ))
  · rintro rfl t ℓ
    exact dvec_spec hE γ hγ t ℓ

/-! ## Second-order expansion of the curve -/

theorem second_order [SeparatingDual ℝ E] (hE : HasSmoothSecants E) (c : ℝ → E)
    (hc : WeakPlot c) :
    ∃ ρ : ℝ → E, WeakPlot ρ ∧ ρ 0 = dvec hE (dvec hE c hc) (dvec_plot hE c hc) 0 ∧
      ∀ t : ℝ, c t = c 0 + t • dvec hE c hc 0 + (t ^ 2 / 2) • ρ t := by
  obtain ⟨q, hq, hcq⟩ := hE c hc 0
  obtain ⟨r, hr, hqr⟩ := hE q hq 0
  have hcq' : ∀ s, c s = c 0 + s • q s := fun s => by
    have := hcq s; rwa [zero_add] at this
  have hqr' : ∀ s, q s = q 0 + s • r s := fun s => by
    have := hqr s; rwa [zero_add] at this
  have hv0 : dvec hE c hc 0 = q 0 := dual_ext fun ℓ =>
    (dvec_spec hE c hc 0 ℓ).unique (secant_deriv 0 hq hcq ℓ)
  have hb0 : dvec hE (dvec hE c hc) (dvec_plot hE c hc) 0 = (2:ℝ) • r 0 := by
    apply dual_ext
    intro ℓ
    have hQ : ∀ s, HasDerivAt (fun s => ℓ (q s)) (deriv (fun s => ℓ (q s)) s) s :=
      plot_hasDerivAt hq ℓ
    have hQ0 : deriv (fun s => ℓ (q s)) 0 = ℓ (r 0) := (secant_deriv 0 hr hqr ℓ).deriv
    have hdc : ∀ s, ℓ (dvec hE c hc s) = ℓ (q s) + s * deriv (fun s => ℓ (q s)) s := by
      intro s
      have h1 : HasDerivAt (fun s => ℓ (c s)) (ℓ (q s) + s * deriv (fun s => ℓ (q s)) s) s := by
        have hfun : (fun s => ℓ (c s)) = fun s => ℓ (c 0) + s * ℓ (q s) := by
          funext s; rw [hcq' s, map_add, map_smul, smul_eq_mul]
        rw [hfun]
        have := ((hasDerivAt_id' s).mul (hQ s)).const_add (ℓ (c 0))
        exact this.congr_deriv (by simp)
      exact (dvec_spec hE c hc s ℓ).unique h1
    have hD2 : DifferentiableAt ℝ (deriv (fun s => ℓ (q s))) 0 :=
      ((contDiff_infty_iff_deriv.mp (hq ℓ)).2.differentiable (by simp)) 0
    have h2 : HasDerivAt (fun s => ℓ (dvec hE c hc s)) (2 * ℓ (r 0)) 0 := by
      have hfun : (fun s => ℓ (dvec hE c hc s))
          = fun s => ℓ (q s) + s * deriv (fun s => ℓ (q s)) s := funext hdc
      rw [hfun]
      have := (hQ 0).add ((hasDerivAt_id' (0:ℝ)).mul hD2.hasDerivAt)
      refine this.congr_deriv ?_
      simp only [hQ0, one_mul, zero_mul, add_zero]
      ring
    rw [map_smul, smul_eq_mul]
    exact (dvec_spec hE (dvec hE c hc) (dvec_plot hE c hc) 0 ℓ).unique h2
  refine ⟨fun s => (2:ℝ) • r s, ?_, hb0.symm, ?_⟩
  · intro ℓ
    have : (fun t => ℓ ((fun s => (2:ℝ) • r s) t)) = fun t => 2 * ℓ (r t) := by
      funext t; simp only [map_smul, smul_eq_mul]
    rw [this]
    exact contDiff_const.mul (hr ℓ)
  · intro t
    rw [hv0, hcq' t, hqr' t, smul_add, smul_smul, smul_smul, add_assoc,
      show t ^ 2 / 2 * 2 = t * t by ring]

/-! ## Additivity of the differential -/

theorem diff_add (U : Set E) (φ : E → ℝ) (hφ : PlotSmooth U φ) (p a b : E) (hp : p ∈ U) :
    differential φ p (a + b) = differential φ p a + differential φ p b := by
  let M : ℝ × ℝ → E := fun x => p + x.1 • a + x.2 • b
  have hM : WeakPlot M := by
    intro ℓ
    have : (fun x : ℝ × ℝ => ℓ (M x)) = fun x => ℓ p + x.1 * ℓ a + x.2 * ℓ b := by
      funext x; simp only [M, map_add, map_smul, smul_eq_mul]
    rw [this]
    exact (contDiff_const.add (contDiff_fst.mul contDiff_const)).add
      (contDiff_snd.mul contDiff_const)
  have hM0 : M 0 ∈ U := by
    show p + (0 : ℝ × ℝ).1 • a + (0 : ℝ × ℝ).2 • b ∈ U
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
    exact hp
  have hC : ContDiffAt ℝ ∞ (fun x => φ (M x)) 0 := hφ M hM 0 hM0
  have hF := (hC.differentiableAt (by simp)).hasFDerivAt
  have line : ∀ w : ℝ × ℝ, HasDerivAt (fun s : ℝ => φ (M (s • w)))
      (fderiv ℝ (fun x => φ (M x)) 0 w) 0 := by
    intro w
    have h1 : HasDerivAt (fun s : ℝ => s • w) ((1:ℝ) • w) 0 := (hasDerivAt_id' (0:ℝ)).smul_const w
    rw [one_smul] at h1
    exact hF.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have e1 : differential φ p (a + b) = fderiv ℝ (fun x => φ (M x)) 0 (1, 1) := by
    rw [← (line (1, 1)).deriv]
    show deriv (fun s : ℝ => φ (p + s • (a + b))) 0 = _
    congr 1
    funext s
    simp only [M, Prod.smul_mk, smul_eq_mul, mul_one, smul_add, add_assoc]
  have e2 : differential φ p a = fderiv ℝ (fun x => φ (M x)) 0 (1, 0) := by
    rw [← (line (1, 0)).deriv]
    show deriv (fun s : ℝ => φ (p + s • a)) 0 = _
    congr 1
    funext s
    simp only [M, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero]
  have e3 : differential φ p b = fderiv ℝ (fun x => φ (M x)) 0 (0, 1) := by
    rw [← (line (0, 1)).deriv]
    show deriv (fun s : ℝ => φ (p + s • b)) 0 = _
    congr 1
    funext s
    simp only [M, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero]
  rw [e1, e2, e3, ← map_add]
  congr 1
  ext <;> simp

/-! ## One-variable Taylor formula of order two -/

theorem taylor2 (h : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hd : ∀ x ∈ Metric.ball (0:ℝ) ε, DifferentiableAt ℝ h x)
    (hd2 : DifferentiableAt ℝ (deriv h) 0) :
    (fun t => h t - h 0 - t * deriv h 0 - t * t / 2 * deriv (deriv h) 0)
      =o[𝓝 0] (fun t => t ^ 2) := by
  have hs : 𝓝[Metric.ball (0:ℝ) ε] 0 = 𝓝 0 :=
    Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hε)
  have hder : ∀ x ∈ Metric.ball (0:ℝ) ε,
      HasDerivWithinAt (fun t => h t - h 0 - t * deriv h 0 - t * t / 2 * deriv (deriv h) 0)
        (deriv h x - deriv h 0 - x * deriv (deriv h) 0) (Metric.ball (0:ℝ) ε) x := by
    intro x hx
    have := ((((hd x hx).hasDerivAt.sub_const (h 0)).sub
      ((hasDerivAt_id' x).mul_const (deriv h 0))).sub
      ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).mul_const (deriv (deriv h) 0)))
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have hlo : (fun x => deriv h x - deriv h 0 - x * deriv (deriv h) 0)
      =o[𝓝[Metric.ball (0:ℝ) ε] 0] (fun x => (x - 0) ^ 1) := by
    rw [hs]
    have := hasDerivAt_iff_isLittleO.mp hd2.hasDerivAt
    refine this.congr (fun x => ?_) (fun x => ?_)
    · simp only [sub_zero, smul_eq_mul]
    · simp only [pow_one]
  have key := Convex.isLittleO_pow_succ_real (convex_ball (0:ℝ) ε) (Metric.mem_ball_self hε)
    hder hlo
  rw [hs] at key
  refine key.congr (fun x => ?_) (fun x => ?_)
  · ring
  · ring

/-! ## The Taylor expansion along the curve -/

theorem taylor_main (U : Set E) (hU : PlotOpen U) (φ : E → ℝ) (hφ : PlotSmooth U φ)
    (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E) (c : ℝ → E) (p v0 b0 : E) (hp : p ∈ U)
    (ρ : ℝ → E) (hρ : WeakPlot ρ) (hρ0 : ρ 0 = b0)
    (hcρ : ∀ t : ℝ, c t = p + t • v0 + (t ^ 2 / 2) • ρ t) :
    (fun t : ℝ => φ (c t) -
        (φ p + t * differential φ p v0 +
          t ^ 2 / 2 * (covariantHessian Γ φ p v0 v0 +
            differential φ p (covariantAcceleration Γ p v0 b0))))
        =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  -- the straight line through `p` with velocity `v0`
  let ln : ℝ → E := fun a => p + a • v0
  have hln : WeakPlot ln := by
    intro ℓ
    have : (fun a => ℓ (ln a)) = fun a => ℓ p + a * ℓ v0 := by
      funext a; simp only [ln, map_add, map_smul, smul_eq_mul]
    rw [this]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  let h : ℝ → ℝ := fun a => φ (ln a)
  have hS : IsOpen (ln ⁻¹' U) := hU ln hln
  have h0S : (0:ℝ) ∈ ln ⁻¹' U := by
    show p + (0:ℝ) • v0 ∈ U
    rw [zero_smul, add_zero]; exact hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS 0 h0S
  have hcd : ∀ a ∈ ln ⁻¹' U, ContDiffAt ℝ ∞ h a := fun a ha => hφ ln hln a ha
  have hd : ∀ x ∈ Metric.ball (0:ℝ) ε, DifferentiableAt ℝ h x :=
    fun x hx => (hcd x (hball hx)).differentiableAt (by simp)
  have hon : ContDiffOn ℝ ∞ h (ln ⁻¹' U) := fun a ha => (hcd a ha).contDiffWithinAt
  have hd2 : DifferentiableAt ℝ (deriv h) 0 := by
    have := (hon.deriv_of_isOpen hS (m := ∞) (le_of_eq rfl)).contDiffAt (hS.mem_nhds h0S)
    exact this.differentiableAt (by simp)
  have E2 := taylor2 h ε hε hd hd2
  -- the three-parameter plot
  let Ψ : ℝ × ℝ × ℝ → E := fun x => p + x.2.1 • v0 + x.2.2 • ρ x.1
  have hΨ : WeakPlot Ψ := by
    intro ℓ
    have : (fun x : ℝ × ℝ × ℝ => ℓ (Ψ x))
        = fun x => ℓ p + x.2.1 * ℓ v0 + x.2.2 * ℓ (ρ x.1) := by
      funext x; simp only [Ψ, map_add, map_smul, smul_eq_mul]
    rw [this]
    have hr : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => ℓ (ρ x.1)) := (hρ ℓ).comp contDiff_fst
    exact (contDiff_const.add (contDiff_snd.fst.mul contDiff_const)).add
      (contDiff_snd.snd.mul hr)
  have hΨ0 : Ψ 0 ∈ U := by
    show p + (0 : ℝ × ℝ × ℝ).2.1 • v0 + (0 : ℝ × ℝ × ℝ).2.2 • ρ (0 : ℝ × ℝ × ℝ).1 ∈ U
    simp only [Prod.snd_zero, Prod.fst_zero, zero_smul, add_zero]
    exact hp
  let L : ℝ × ℝ × ℝ → ℝ := fun x => φ (Ψ x)
  have hLc : ContDiffAt ℝ ∞ L 0 := hφ Ψ hΨ 0 hΨ0
  have hstrict := hLc.hasStrictFDerivAt (by simp)
  -- the derivative of `L` in the last coordinate is the differential along `b0`
  have hL'e : fderiv ℝ L 0 ((0, 0, 1) : ℝ × ℝ × ℝ) = differential φ p b0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • ((0, 0, 1) : ℝ × ℝ × ℝ))
        ((1:ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ)) 0 := (hasDerivAt_id' (0:ℝ)).smul_const _
    rw [one_smul] at h1
    have h2 := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h3 : (L ∘ fun s : ℝ => s • ((0, 0, 1) : ℝ × ℝ × ℝ)) = fun s => φ (p + s • b0) := by
      funext s
      show φ (p + (s • ((0, 0, 1) : ℝ × ℝ × ℝ)).2.1 • v0
        + (s • ((0, 0, 1) : ℝ × ℝ × ℝ)).2.2 • ρ (s • ((0, 0, 1) : ℝ × ℝ × ℝ)).1) = φ (p + s • b0)
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, hρ0]
    rw [h3] at h2
    exact h2.deriv.symm
  -- strict differentiability along the pair of curves
  have hγ : Tendsto (fun t : ℝ => (((t, t, t ^ 2 / 2) : ℝ × ℝ × ℝ), ((t, t, 0) : ℝ × ℝ × ℝ)))
      (𝓝 0) (𝓝 ((0 : ℝ × ℝ × ℝ), (0 : ℝ × ℝ × ℝ))) := by
    have hcont : Continuous
        (fun t : ℝ => (((t, t, t ^ 2 / 2) : ℝ × ℝ × ℝ), ((t, t, 0) : ℝ × ℝ × ℝ))) := by
      fun_prop
    exact hcont.tendsto' 0 _ (by simp)
  have ho := hstrict.isLittleO.comp_tendsto hγ
  have hvec : ∀ t : ℝ, (((t, t, t ^ 2 / 2) : ℝ × ℝ × ℝ) - ((t, t, 0) : ℝ × ℝ × ℝ))
      = (t ^ 2 / 2) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    intro t
    ext <;> simp
  have hO : ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1 - q.2) ∘
      (fun t : ℝ => (((t, t, t ^ 2 / 2) : ℝ × ℝ × ℝ), ((t, t, 0) : ℝ × ℝ × ℝ))))
      =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
    show ‖((t, t, t ^ 2 / 2) : ℝ × ℝ × ℝ) - ((t, t, 0) : ℝ × ℝ × ℝ)‖ ≤ 1 * ‖t ^ 2‖
    rw [hvec t, norm_smul, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_one,
      max_eq_right zero_le_one, max_eq_right zero_le_one, mul_one, one_mul]
    have h2 : (0:ℝ) ≤ t ^ 2 := sq_nonneg t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg (by positivity)]
    linarith
  have E1 : (fun t : ℝ => φ (c t) - h t - t ^ 2 / 2 * differential φ p b0)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine (ho.trans_isBigO hO).congr (fun t => ?_) (fun t => rfl)
    show L (t, t, t ^ 2 / 2) - L (t, t, 0)
      - fderiv ℝ L 0 (((t, t, t ^ 2 / 2) : ℝ × ℝ × ℝ) - ((t, t, 0) : ℝ × ℝ × ℝ)) = _
    rw [hvec t, map_smul, hL'e, smul_eq_mul]
    show φ (p + t • v0 + (t ^ 2 / 2) • ρ t) - φ (p + t • v0 + (0:ℝ) • ρ t)
      - t ^ 2 / 2 * differential φ p b0 = φ (c t) - φ (p + t • v0) - t ^ 2 / 2 * differential φ p b0
    rw [zero_smul, add_zero, hcρ t]
  -- identification of the coefficients
  have e1 : h 0 = φ p := by
    show φ (p + (0:ℝ) • v0) = φ p
    rw [zero_smul, add_zero]
  have e2 : deriv h 0 = differential φ p v0 := rfl
  have e3 : deriv (deriv h) 0 = differential (fun x => differential φ x v0) p v0 := by
    have hfun : (fun s : ℝ => differential φ (p + s • v0) v0) = deriv h := by
      funext s
      have hh : (fun u : ℝ => φ (p + s • v0 + u • v0)) = fun u => h (s + u) := by
        funext u
        show φ (p + s • v0 + u • v0) = φ (p + (s + u) • v0)
        rw [add_smul, add_assoc]
      show deriv (fun u : ℝ => φ (p + s • v0 + u • v0)) 0 = deriv h s
      rw [hh, deriv_comp_const_add, add_zero]
    show deriv (deriv h) 0 = deriv (fun s : ℝ => differential φ (p + s • v0) v0) 0
    rw [hfun]
  have e4 : covariantHessian Γ φ p v0 v0
      = differential (fun x => differential φ x v0) p v0 - differential φ p (Γ p v0 v0) := rfl
  have e5 : differential φ p (covariantAcceleration Γ p v0 b0)
      = differential φ p b0 + differential φ p (Γ p v0 v0) := diff_add U φ hφ p b0 _ hp
  refine (E1.add E2).congr (fun t => ?_) (fun t => rfl)
  rw [e4, e5, e1, e2, e3]
  ring

/-! ## Assembly -/

theorem solve [SeparatingDual ℝ E] (hE : HasSmoothSecants E) (U : Set E) (hU : PlotOpen U)
    (φ : E → ℝ) (hφ : PlotSmooth U φ) (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E)
    (c : ℝ → E) (hc : WeakPlot c) (hp : c 0 ∈ U) :
    ∃ v b : ℝ → E,
      (∀ w, IsCurveDerivative c w ↔ w = v) ∧
      (∀ w, IsCurveDerivative v w ↔ w = b) ∧
      (fun t : ℝ => φ (c t) -
        (φ (c 0) + t * differential φ (c 0) (v 0) +
          t ^ 2 / 2 * (covariantHessian Γ φ (c 0) (v 0) (v 0) +
            differential φ (c 0) (covariantAcceleration Γ (c 0) (v 0) (b 0)))))
        =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  obtain ⟨ρ, hρ, hρ0, hcρ⟩ := second_order hE c hc
  exact ⟨dvec hE c hc, dvec hE (dvec hE c hc) (dvec_plot hE c hc), curveDeriv_iff hE c hc,
    curveDeriv_iff hE _ (dvec_plot hE c hc),
    taylor_main U hU φ hφ Γ c (c 0) _ _ hp ρ hρ hρ0 hcρ⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  intro E iA iM iT iS hE U hU φ hφ Γ c hc hp
  exact Sol.solve hE U hU φ hφ Γ c hc hp
