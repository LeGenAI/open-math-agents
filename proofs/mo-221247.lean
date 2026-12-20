import OMAStatements.S_mo_221247

namespace Sol

open Filter
open scoped Topology
open OMA.S_mo_221247

/-- A complex linear form on `ℂ^g` is determined by its values on the standard basis. -/
theorem lin_sum {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (v : Fin g → ℂ) :
    L v = ∑ i, v i * L (fun j => if i = j then 1 else 0) := by
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The differential of a local equation of `D` kills the initial velocity of every arc. -/
theorem key {g : ℕ} {P : Type} (W : P → ℝ → Fin g → ℂ) (D : Set (Fin g → ℂ))
    (hW : ∀ p, Continuous (W p))
    (hD : ∀ p, ∀ᶠ t in 𝓝 (0:ℝ), arc W p t ∈ D)
    (F : (Fin g → ℂ) → ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ)
    (hF : HasFDerivAt F L 0) (hFD : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), z ∈ D → F z = 0) (p : P) :
    L (W p 0) = 0 := by
  have hγ : HasDerivAt (arc W p) (W p 0) 0 :=
    ((hW p).integral_hasStrictDerivAt 0 0).hasDerivAt
  have hγ0 : arc W p 0 = 0 := by
    show ∫ x in (0:ℝ)..0, W p x = 0
    exact intervalIntegral.integral_same
  have hF' : HasFDerivAt F (L.restrictScalars ℝ) (arc W p 0) := by
    rw [hγ0]
    exact hF.restrictScalars ℝ
  have hcomp : HasDerivAt (F ∘ arc W p) ((L.restrictScalars ℝ) (W p 0)) 0 :=
    hF'.comp_hasDerivAt 0 hγ
  have htend : Tendsto (arc W p) (𝓝 0) (𝓝 0) := by
    have h := hγ.continuousAt.tendsto
    rwa [hγ0] at h
  have hev : (F ∘ arc W p) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [hD p, htend.eventually hFD] with t h1 h2
    exact h2 h1
  have hzero : HasDerivAt (F ∘ arc W p) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ))).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_221247.main := by
  intro g _ P W D hW hind hD F L hF hFD
  have hc : (fun i => L (fun j => if i = j then (1:ℂ) else 0)) = 0 := by
    apply hind
    intro p
    have h := Sol.key W D hW hD F L hF hFD p
    rw [Sol.lin_sum L (W p 0)] at h
    exact h
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Sol.lin_sum L v, ContinuousLinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := congrFun hc i
  simp only [Pi.zero_apply] at h
  rw [h, mul_zero]
