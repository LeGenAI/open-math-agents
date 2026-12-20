import OMAStatements.S_mo_359235
import Mathlib

open OMA.S_mo_359235

namespace Sol

theorem pne (p : Punctured) : p.val ≠ 0 := Set.mem_compl_singleton_iff.mp p.property

theorem sph_norm (u : Sphere3) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

theorem sph_ne (u : Sphere3) : u.val ≠ 0 := by
  intro h
  have h1 := sph_norm u
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

noncomputable def toSph (p : Punctured) : Sphere3 :=
  ⟨‖p.val‖⁻¹ • p.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pne p))]⟩

theorem toSph_cont : Continuous toSph := by
  have hc : Continuous (fun p : Punctured => ‖p.val‖⁻¹ • p.val) :=
    (continuous_subtype_val.norm.inv₀ fun p => norm_ne_zero_iff.mpr (pne p)).smul
      continuous_subtype_val
  exact Continuous.subtype_mk hc _

noncomputable def H : Punctured ≃ₜ Sphere3 × ℝ where
  toFun p := (toSph p, Real.log ‖p.val‖)
  invFun q := ⟨Real.exp q.2 • q.1.val, by
    rw [Set.mem_compl_singleton_iff]
    exact smul_ne_zero (Real.exp_pos q.2).ne' (sph_ne q.1)⟩
  left_inv p := by
    apply Subtype.ext
    show Real.exp (Real.log ‖p.val‖) • (‖p.val‖⁻¹ • p.val) = p.val
    rw [Real.exp_log (norm_pos_iff.mpr (pne p)), smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (pne p)), one_smul]
  right_inv q := by
    have hn : ‖Real.exp q.2 • q.1.val‖ = Real.exp q.2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos q.2), sph_norm q.1, mul_one]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ‖Real.exp q.2 • q.1.val‖⁻¹ • (Real.exp q.2 • q.1.val) = q.1.val
      rw [hn, smul_smul, inv_mul_cancel₀ (Real.exp_pos q.2).ne', one_smul]
    · show Real.log ‖Real.exp q.2 • q.1.val‖ = q.2
      rw [hn, Real.log_exp]
  continuous_toFun := by
    exact toSph_cont.prodMk (continuous_subtype_val.norm.log fun p => norm_ne_zero_iff.mpr (pne p))
  continuous_invFun := by
    have hc : Continuous (fun q : Sphere3 × ℝ => Real.exp q.2 • q.1.val) :=
      (Real.continuous_exp.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
    exact Continuous.subtype_mk hc _

noncomputable def F : Punctured → Sphere3 × AddCircle (1 : ℝ) :=
  Prod.map id (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ H

theorem F_open : IsOpenQuotientMap F :=
  (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).comp H.isOpenQuotientMap

theorem F_apply (p : Punctured) :
    F p = (toSph p, (QuotientAddGroup.mk (Real.log ‖p.val‖) : AddCircle (1 : ℝ))) := rfl

theorem F_eq (p q : Punctured) : F p = F q ↔ ∃ n : ℤ, p.val = Real.exp (n : ℝ) • q.val := by
  have hP : 0 < ‖p.val‖ := norm_pos_iff.mpr (pne p)
  have hQ : 0 < ‖q.val‖ := norm_pos_iff.mpr (pne q)
  rw [F_apply, F_apply]
  constructor
  · intro h
    have h1 : ‖p.val‖⁻¹ • p.val = ‖q.val‖⁻¹ • q.val :=
      congrArg Subtype.val (congrArg Prod.fst h)
    have h2 : (QuotientAddGroup.mk (Real.log ‖p.val‖) : AddCircle (1 : ℝ))
        = QuotientAddGroup.mk (Real.log ‖q.val‖) := congrArg Prod.snd h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp h2)
    have hk' : (k : ℝ) = Real.log ‖p.val‖ - Real.log ‖q.val‖ := by
      rw [← hk, zsmul_eq_mul, mul_one]
    have hexp : ‖p.val‖ * ‖q.val‖⁻¹ = Real.exp (k : ℝ) := by
      rw [hk', Real.exp_sub, Real.exp_log hP, Real.exp_log hQ, div_eq_mul_inv]
    refine ⟨k, ?_⟩
    calc p.val = ‖p.val‖ • (‖p.val‖⁻¹ • p.val) := by
          rw [smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
      _ = ‖p.val‖ • (‖q.val‖⁻¹ • q.val) := by rw [h1]
      _ = (‖p.val‖ * ‖q.val‖⁻¹) • q.val := smul_smul _ _ _
      _ = Real.exp (k : ℝ) • q.val := by rw [hexp]
  · rintro ⟨n, hn⟩
    have hnorm : ‖p.val‖ = Real.exp (n : ℝ) * ‖q.val‖ := by
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hc : (Real.exp (n : ℝ) * ‖q.val‖)⁻¹ * Real.exp (n : ℝ) = ‖q.val‖⁻¹ := by
      rw [mul_inv, mul_comm (Real.exp (n : ℝ))⁻¹, mul_assoc,
        inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ‖p.val‖⁻¹ • p.val = ‖q.val‖⁻¹ • q.val
      rw [hnorm, hn, smul_smul, hc]
    · show (QuotientAddGroup.mk (Real.log ‖p.val‖) : AddCircle (1 : ℝ))
        = QuotientAddGroup.mk (Real.log ‖q.val‖)
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      refine ⟨n, ?_⟩
      rw [hnorm, Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp, zsmul_eq_mul, mul_one]
      ring

noncomputable def eqv : (ℤ →+ ℚ) ≃ₗ[ℚ] ℚ where
  toFun f := f 1
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun q := zmultiplesHom ℚ q
  left_inv f := AddMonoidHom.ext_int (by simp)
  right_inv q := by simp

theorem finrank_one : Module.finrank ℚ (ℤ →+ ℚ) = 1 := by
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_self]

theorem dchart (p : Plane) (h1 : p.1 ≠ 0) : DifferentiableAt ℂ chartX p := by
  have hfst : DifferentiableAt ℂ (fun q : Plane => q.1) p := differentiableAt_fst
  have hsnd : DifferentiableAt ℂ (fun q : Plane => q.2) p := differentiableAt_snd
  have hd : DifferentiableAt ℂ (fun q : Plane => (q.2 * q.1⁻¹, q.1)) p :=
    (hsnd.fun_mul (hfst.fun_inv h1)).prodMk hfst
  have e : chartX = (fun q : Plane => (q.2 * q.1⁻¹, q.1)) := by
    funext q
    show (q.2 / q.1, q.1) = (q.2 * q.1⁻¹, q.1)
    rw [div_eq_mul_inv]
  rw [e]
  exact hd

theorem dswitch (q : Plane) (h : q.1 ≠ 0) : DifferentiableAt ℂ switchChart q := by
  have hfst : DifferentiableAt ℂ (fun x : Plane => x.1) q := differentiableAt_fst
  have hsnd : DifferentiableAt ℂ (fun x : Plane => x.2) q := differentiableAt_snd
  exact (hfst.fun_inv h).prodMk (hfst.fun_mul hsnd)

theorem dundo (p : Plane) : DifferentiableAt ℂ undoX p := by
  have hfst : DifferentiableAt ℂ (fun x : Plane => x.1) p := differentiableAt_fst
  have hsnd : DifferentiableAt ℂ (fun x : Plane => x.2) p := differentiableAt_snd
  exact hsnd.prodMk (hfst.fun_mul hsnd)

end Sol

open OMA.S_mo_359235 in
theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, ⟨Sol.F, Sol.F_open, Sol.F_eq⟩, ?_⟩
  · intro p
    by_contra h
    push_neg at h
    apply Sol.pne p
    exact Prod.ext h.1 h.2
  · intro p h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Sol.dchart p h1
    · exact Prod.ext rfl (div_mul_cancel₀ p.2 h1)
    · intro a ha
      refine Prod.ext ?_ rfl
      show (a • p).2 / (a • p).1 = p.2 / p.1
      rw [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.real_smul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha)]
    · intro h2
      refine ⟨Prod.ext ?_ ?_, ?_⟩
      · show p.1 / p.2 = (p.2 / p.1)⁻¹
        rw [inv_div]
      · show p.2 = p.2 / p.1 * p.1
        rw [div_mul_cancel₀ p.2 h1]
      · exact Sol.dswitch (chartX p) (div_ne_zero h2 h1)
  · intro p h2
    refine ⟨?_, ?_⟩
    · exact Sol.dundo p
    · refine Prod.ext ?_ rfl
      show p.1 * p.2 / p.2 = p.1
      exact mul_div_cancel_right₀ p.1 h2
  · rintro ⟨k, hk⟩
    rw [Sol.finrank_one] at hk
    omega
