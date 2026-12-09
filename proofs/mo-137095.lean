import OMAStatements.S_mo_137095

namespace DilationModeProof

open OMA.S_mo_137095

/-- At a global maximum every coordinate derivative vanishes. -/
theorem coord_deriv_zero {N : ℕ} (w : Point N → ℝ) (hmax : ∀ x, w x ≤ w 0) (i : Fin N) :
    coordinateDeriv i w 0 = 0 := by
  unfold coordinateDeriv
  apply IsLocalMax.deriv_eq_zero
  refine Filter.Eventually.of_forall (fun t => ?_)
  show w (0 + t • Pi.single i (1 : ℝ)) ≤ w (0 + (0 : ℝ) • Pi.single i (1 : ℝ))
  rw [zero_smul, add_zero]
  exact hmax _

/-- At the origin the dilation mode equals `(N - 2) / 2`. -/
theorem dilation_at_zero {N : ℕ} (w : Point N → ℝ) (hw0 : w 0 = 1) :
    dilationMode w 0 = ((N : ℝ) - 2) / 2 := by
  have hfun : (fun scale : ℝ => dilated w scale 0) =
      fun s : ℝ => s ^ (((N : ℝ) - 2) / 2) := by
    funext s
    simp only [dilated, smul_zero, hw0, mul_one, Real.rpow_eq_pow]
  unfold dilationMode
  rw [hfun]
  have h := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := ((N : ℝ) - 2) / 2)
    (Or.inl one_ne_zero)
  rw [h.deriv, Real.one_rpow, mul_one]

theorem main_proof : ∀ (N : ℕ) (w : Point N → ℝ),
      3 ≤ N →
      ContDiff ℝ 2 w →
      (∀ x, 0 < w x) →
      radial w →
      (∀ x, w x ≤ w 0) →
      w 0 = 1 →
      (∀ x, -laplacian w x = Real.rpow (w x) (criticalExponent N)) →
      dilationMode w ∉ Submodule.span ℝ (Set.range (fun i : Fin N => coordinateDeriv i w)) := by
  intro N w hN _ _ _ hmax hw0 _ hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have h0 : (∑ i, c i • coordinateDeriv i w) 0 = dilationMode w 0 := congrFun hc 0
  rw [Finset.sum_apply] at h0
  simp only [Pi.smul_apply, smul_eq_mul, coord_deriv_zero w hmax, mul_zero,
    Finset.sum_const_zero] at h0
  rw [dilation_at_zero w hw0] at h0
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

end DilationModeProof

theorem OMA.solution : type_of% @OMA.S_mo_137095.main := DilationModeProof.main_proof
