import OMAStatements.S_mo_350885

open scoped ContDiff

namespace Sol

open OMA.S_mo_350885

/-- The shear `(x, y) ↦ (x, y * exp x)`; its Jacobian determinant is `exp x`. -/
noncomputable def E : Plane → Plane := fun p => (p.1, p.2 * Real.exp p.1)

/-- The inverse shear `(u, v) ↦ (u, v * exp (-u))`. -/
noncomputable def Einv : Plane → Plane := fun q => (q.1, q.2 * Real.exp (-q.1))

theorem Einv_E (p : Plane) : Einv (E p) = p := by
  have h : p.2 * Real.exp p.1 * Real.exp (-p.1) = p.2 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact Prod.ext rfl h

theorem E_Einv (q : Plane) : E (Einv q) = q := by
  have h : q.2 * Real.exp (-q.1) * Real.exp q.1 = q.2 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact Prod.ext rfl h

theorem contDiff_E : ContDiff ℝ ∞ E :=
  (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
    ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
      (Real.contDiff_exp.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))))

theorem contDiff_Einv : ContDiff ℝ ∞ Einv :=
  (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
    ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
      (Real.contDiff_exp.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).neg))

noncomputable def homeo : Plane ≃ₜ Plane where
  toFun := E
  invFun := Einv
  left_inv := Einv_E
  right_inv := E_Einv
  continuous_toFun := contDiff_E.continuous
  continuous_invFun := contDiff_Einv.continuous

noncomputable def eH : OpenPartialHomeomorph Plane Plane := homeo.toOpenPartialHomeomorph

theorem coe_eH : (eH : Plane → Plane) = E := rfl

theorem coe_eH_symm : (eH.symm : Plane → Plane) = Einv := rfl

theorem source_eH : eH.source = Set.univ := rfl

theorem target_eH : eH.target = Set.univ := rfl

/-- The derivative of the shear at `p`. -/
noncomputable def Lmap (p : Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem Lmap_apply (p v : Plane) :
    Lmap p v = (v.1, p.2 • (Real.exp p.1 • v.1) + Real.exp p.1 • v.2) := rfl

theorem hasFDerivAt_E (p : Plane) : HasFDerivAt E (Lmap p) p := by
  have h1 : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : Plane => Real.exp q.1)
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := h1.exp
  have h4 : HasFDerivAt (fun q : Plane => q.2 * Real.exp q.1)
      (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := h2.mul h3
  exact h1.prodMk h4

theorem fderiv_E (p : Plane) : fderiv ℝ E p = Lmap p := (hasFDerivAt_E p).fderiv

theorem area_E (p : Plane) : areaFactor (fderiv ℝ E p) = Real.exp p.1 := by
  rw [fderiv_E]
  simp only [areaFactor, Lmap_apply, smul_eq_mul]
  ring

theorem fderiv_c (q : Plane) :
    fderiv ℝ (fun r : Plane => Real.exp r.1) q =
      Real.exp q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have h1 : HasFDerivAt (fun r : Plane => r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  exact h1.exp.fderiv

theorem cd_eH : ContDiffOn ℝ ∞ eH eH.source := by
  rw [coe_eH]
  exact contDiff_E.contDiffOn

theorem cd_eH_symm : ContDiffOn ℝ ∞ eH.symm eH.target := by
  rw [coe_eH_symm]
  exact contDiff_Einv.contDiffOn

theorem cd_c : ContDiffOn ℝ ∞ (fun r : Plane => Real.exp r.1) eH.target :=
  (Real.contDiff_exp.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).contDiffOn

theorem rel_eH : ∀ p ∈ eH.source,
    (fun r : Plane => Real.exp r.1) (eH p) =
      areaFactor (fderiv ℝ eH p) * (fun _ : Plane => (1 : ℝ)) p := by
  intro p _
  rw [coe_eH, area_E, mul_one]
  rfl

theorem mem_src : ((0, 0) : Plane) ∈ eH.source := by
  rw [source_eH]
  exact Set.mem_univ _

theorem not_conclusion :
    ¬ ((fderiv ℝ (fun r : Plane => Real.exp r.1) (eH (0, 0))).comp (fderiv ℝ eH (0, 0)) =
      areaFactor (fderiv ℝ eH (0, 0)) • fderiv ℝ (fun _ : Plane => (1 : ℝ)) (0, 0)) := by
  intro key
  rw [coe_eH, fderiv_E, fderiv_c, fderiv_const_apply, smul_zero] at key
  have k2 := DFunLike.congr_fun key ((1, 0) : Plane)
  rw [ContinuousLinearMap.comp_apply, Lmap_apply] at k2
  have k3 : Real.exp (E (0, 0)).1 • (1 : ℝ) = 0 := k2
  have k4 : (E (0, 0)).1 = 0 := rfl
  rw [k4, Real.exp_zero, smul_eq_mul, mul_one] at k3
  exact one_ne_zero k3

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  exact Sol.not_conclusion
    (h Sol.eH (fun _ => (1 : ℝ)) (fun r => Real.exp r.1) Sol.cd_eH Sol.cd_eH_symm
      contDiffOn_const Sol.cd_c Sol.rel_eH (0, 0) Sol.mem_src)
