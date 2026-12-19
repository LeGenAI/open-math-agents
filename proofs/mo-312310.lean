import OMAStatements.S_mo_312310
import Mathlib

namespace Sol

open Complex Filter Topology

/-- A smooth bump on the real line: equal to `1` on `[-1, 1]`, zero outside `(-2, 2)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

/-- The initial datum: the bump, viewed as a complex-valued function. -/
noncomputable def psi0 : ℝ → ℂ := fun x => ((bump x : ℝ) : ℂ)

theorem psi0_contDiff : ContDiff ℝ (⊤ : ℕ∞) psi0 :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

theorem psi0_hasCompactSupport : HasCompactSupport psi0 :=
  bump.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero

theorem psi0_zero : psi0 0 = 1 := by
  have h : bump 0 = 1 :=
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  simp [psi0, h]

theorem psi0_far (r : ℝ) (hr : 2 ≤ r) : psi0 r = 0 := by
  have h : bump r = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact hr
  simp [psi0, h]

/-- The map `z ↦ (Im z, Re z)` as a real continuous linear map. -/
noncomputable def P : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod Complex.reCLM

theorem P_apply (w : ℂ) : P w = (w.im, w.re) := rfl

/-- Cauchy–Riemann: if `∂ₜψ = i ∂ₓψ`, then `z ↦ ψ (Im z) (Re z)` is complex differentiable. -/
theorem holo (ψ : ℝ → ℝ → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ))
    (hcr : ∀ t x, deriv (fun s => ψ s x) t = Complex.I * deriv (ψ t) x) :
    Differentiable ℂ (Function.uncurry ψ ∘ P) := by
  intro z
  have hd : Differentiable ℝ (Function.uncurry ψ) := hψ.differentiable (by simp)
  set L := fderiv ℝ (Function.uncurry ψ) (z.im, z.re) with hLdef
  have hL : HasFDerivAt (Function.uncurry ψ) L (z.im, z.re) := (hd _).hasFDerivAt
  have hpt : HasDerivAt (fun s : ℝ => (s, z.re)) ((1 : ℝ), (0 : ℝ)) z.im :=
    (hasDerivAt_id' z.im).prodMk (hasDerivAt_const z.im z.re)
  have hpx : HasDerivAt (fun y : ℝ => (z.im, y)) ((0 : ℝ), (1 : ℝ)) z.re :=
    (hasDerivAt_const z.re z.im).prodMk (hasDerivAt_id' z.re)
  have ht : HasDerivAt (fun s => ψ s z.re) (L (1, 0)) z.im :=
    hL.comp_hasDerivAt (f := fun s : ℝ => (s, z.re)) z.im hpt
  have hx : HasDerivAt (ψ z.im) (L (0, 1)) z.re :=
    hL.comp_hasDerivAt (f := fun y : ℝ => (z.im, y)) z.re hpx
  have hrel : L (1, 0) = Complex.I * L (0, 1) := by
    rw [← ht.deriv, ← hx.deriv]
    exact hcr z.im z.re
  have hdecomp : ∀ a b : ℝ, L (a, b) = (a : ℂ) * L (1, 0) + (b : ℂ) * L (0, 1) := by
    intro a b
    have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hL' : HasFDerivAt (Function.uncurry ψ) L (P z) := hL
  have hF : HasFDerivAt (Function.uncurry ψ ∘ P) (L.comp P) z :=
    hL'.comp z P.hasFDerivAt
  have H : (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (L (0, 1))).restrictScalars ℝ
      = L.comp P := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.comp_apply, P_apply, hdecomp w.im w.re, hrel,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination (-(L (0, 1))) * Complex.re_add_im w
  exact (hasFDerivAt_of_restrictScalars ℝ hF H).differentiableAt

theorem main_aux (ψ : ℝ → ℝ → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ))
    (h0 : ∀ x, ψ 0 x = psi0 x)
    (hcr : ∀ t x, deriv (fun s => ψ s x) t = Complex.I * deriv (ψ t) x) : False := by
  have hGd : Differentiable ℂ (Function.uncurry ψ ∘ P) := holo ψ hψ hcr
  have hGr : ∀ r : ℝ, (Function.uncurry ψ ∘ P) (r : ℂ) = psi0 r := by
    intro r
    rw [Function.comp_apply, P_apply, Complex.ofReal_im, Complex.ofReal_re,
      Function.uncurry_apply_pair, h0]
  have han : AnalyticOnNhd ℂ (Function.uncurry ψ ∘ P) Set.univ :=
    fun z _ => hGd.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] ((3 : ℝ) : ℂ), (Function.uncurry ψ ∘ P) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨((3 + ε / 2 : ℝ) : ℂ), hε ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · rw [Set.mem_compl_singleton_iff]
      intro h
      have := Complex.ofReal_injective h
      linarith
    · rw [hGr]
      exact psi0_far _ (by linarith)
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ _) hfreq
  have h1 : (Function.uncurry ψ ∘ P) ((0 : ℝ) : ℂ) = 0 := hzero (Set.mem_univ _)
  rw [hGr, psi0_zero] at h1
  exact one_ne_zero h1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_312310.main := by
  refine ⟨Sol.psi0, Sol.psi0_contDiff, Sol.psi0_hasCompactSupport, ?_⟩
  intro ψ hψ h0 hcr
  exact Sol.main_aux ψ hψ h0 hcr
