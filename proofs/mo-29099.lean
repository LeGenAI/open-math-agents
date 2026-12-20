import OMAStatements.S_mo_29099

open Real MeasureTheory Set

namespace Sol

/-- A pair of smooth periodic coefficients has zero total curvature over the unit square,
so a constant curvature density must vanish. -/
theorem curvature_const_eq_zero (f g : ℝ × ℝ → ℝ) (hf : OMA.S_mo_29099.Coefficient f)
    (hg : OMA.S_mo_29099.Coefficient g) (c : ℝ) (hc : OMA.S_mo_29099.HasCurvature f g c) :
    c = 0 := by
  obtain ⟨hf0, hf1, _hf2⟩ := hf
  obtain ⟨hg0, _hg1, hg2⟩ := hg
  have hdf : Differentiable ℝ f := hf0.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg0.differentiable (by simp)
  have hc' : ∀ p : ℝ × ℝ, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = c := hc
  have hfun : (fun x : ℝ × ℝ => fderiv ℝ f x (1, 0) + fderiv ℝ g x (0, 1)) = fun _ => c :=
    funext hc'
  have hint : IntegrableOn (fun x : ℝ × ℝ => fderiv ℝ f x (1, 0) + fderiv ℝ g x (0, 1))
      (Set.uIcc (0:ℝ) 1 ×ˢ Set.uIcc (0:ℝ) 1) := by
    rw [hfun]
    exact (continuousOn_const).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have key := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g)
    0 0 1 1 hdf.continuous.continuousOn hdg.continuous.continuousOn
    (fun x _ => (hdf x).hasFDerivAt) (fun x _ => (hdg x).hasFDerivAt) hint
  have e1 : ∀ x : ℝ, g (x, 1) = g (x, 0) := fun x => by
    have h := hg2 x 0
    rwa [zero_add] at h
  have e2 : ∀ y : ℝ, f (1, y) = f (0, y) := fun y => by
    have h := hf1 0 y
    rwa [zero_add] at h
  have lhs : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
      fderiv ℝ f (x, y) (1, 0) + fderiv ℝ g (x, y) (0, 1)) = c := by
    simp only [hc', intervalIntegral.integral_const, sub_zero, one_smul]
  have rhs : (((∫ x in (0:ℝ)..1, g (x, 1)) - ∫ x in (0:ℝ)..1, g (x, 0)) +
      ∫ y in (0:ℝ)..1, f (1, y)) - ∫ y in (0:ℝ)..1, f (0, y) = 0 := by
    simp only [e1, e2, sub_self, zero_add]
  rw [lhs, rhs] at key
  exact key

/-- The zero connection has trivial holonomy, which equals `exp (-2πi)`. -/
theorem zero_holonomy :
    OMA.S_mo_29099.holonomy (fun _ => 0) (fun _ => 0) =
      Complex.exp (-(2 * (π : ℂ)) * Complex.I) := by
  have h2 : Complex.exp (-(2 * (π : ℂ)) * Complex.I) = 1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h2]
  simp [OMA.S_mo_29099.holonomy]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_29099.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, g, hf, hg, hc⟩
    have h := Sol.curvature_const_eq_zero f g hf hg _ hc
    have hpi := Real.pi_pos
    linarith
  · refine ⟨fun _ => 0, fun _ => 0, ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, Sol.zero_holonomy⟩
    simp [OMA.S_mo_29099.HasCurvature]
