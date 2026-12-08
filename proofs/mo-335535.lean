import OMAStatements.S_mo_335535

namespace S3NoDenseOrbitProof

open OMA.S_mo_335535
open scoped Quaternion RealInnerProductSpace

private lemma normSq_eq_sum_sq (a : ℍ[ℝ]) :
    Quaternion.normSq a = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [Quaternion.normSq_def']

private lemma imI_add_eq (a b : ℍ[ℝ]) : (a + b).imI = a.imI + b.imI := by simp
private lemma imJ_add_eq (a b : ℍ[ℝ]) : (a + b).imJ = a.imJ + b.imJ := by simp
private lemma imK_add_eq (a b : ℍ[ℝ]) : (a + b).imK = a.imK + b.imK := by simp

private lemma inner_eq_components (a b : ℍ[ℝ]) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  have h1 : ⟪a + b, a + b⟫ = ⟪a, a⟫ + 2 * ⟪a, b⟫ + ⟪b, b⟫ := by
    have hc : ⟪b, a⟫ = ⟪a, b⟫ := by rw [real_inner_comm]
    rw [inner_add_left, inner_add_right, inner_add_right, hc]
    ring
  have h2 : Quaternion.normSq (a + b) = Quaternion.normSq a + Quaternion.normSq b +
      2 * (a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK) := by
    rw [normSq_eq_sum_sq, normSq_eq_sum_sq, normSq_eq_sum_sq,
      Quaternion.re_add, imI_add_eq, imJ_add_eq, imK_add_eq]
    ring
  rw [Quaternion.inner_self, Quaternion.inner_self, Quaternion.inner_self] at h1
  linarith

private lemma sq_pos_of_ne_zero_real {x : ℝ} (hx : x ≠ 0) : 0 < x ^ 2 := by
  rw [sq]
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · have hpos : 0 < (-x) * (-x) := mul_pos (neg_pos.mpr hlt) (neg_pos.mpr hlt)
    rw [neg_mul_neg] at hpos
    exact hpos
  · exact absurd heq hx
  · exact mul_pos hgt hgt

private lemma sq_nonneg_real (x : ℝ) : 0 ≤ x ^ 2 := by
  by_cases hx : x = 0
  · rw [hx]
    norm_num
  · exact (sq_pos_of_ne_zero_real hx).le

private lemma eq_one_of_mul_self_eq_one {x : ℝ} (h0 : 0 ≤ x) (hsq : x * x = 1) : x = 1 := by
  have hfac : (x - 1) * (x + 1) = 0 := by
    have hpoly : (x - 1) * (x + 1) = x * x - 1 := by ring
    rw [hpoly, hsq]
    norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · linarith

private lemma exists_orth_unit_pure (v : ℍ[ℝ]) (hv : v.re = 0) :
    ∃ w : ℍ[ℝ], w.re = 0 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  by_cases h : v.imI = 0 ∧ v.imJ = 0
  · let w : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    have hw0 : w.re = 0 := rfl
    have hw1 : w.imI = 1 := rfl
    have hw2 : w.imJ = 0 := rfl
    have hw3 : w.imK = 0 := rfl
    refine ⟨w, hw0, ?_, ?_⟩
    · have hsq : ‖w‖ * ‖w‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, normSq_eq_sum_sq, hw0, hw1, hw2, hw3]
        norm_num
      exact eq_one_of_mul_self_eq_one (norm_nonneg w) hsq
    · rw [inner_eq_components, hv, h.1, h.2, hw0, hw1, hw2, hw3]
      ring
  · have hpos : 0 < v.imI ^ 2 + v.imJ ^ 2 := by
      by_cases hi : v.imI = 0
      · have hj : v.imJ ≠ 0 := fun hj => h ⟨hi, hj⟩
        have h1 : 0 ≤ v.imI ^ 2 := sq_nonneg_real v.imI
        have h2 : 0 < v.imJ ^ 2 := sq_pos_of_ne_zero_real hj
        linarith
      · have h1 : 0 < v.imI ^ 2 := sq_pos_of_ne_zero_real hi
        have h2 : 0 ≤ v.imJ ^ 2 := sq_nonneg_real v.imJ
        linarith
    let r : ℝ := Real.sqrt (v.imI ^ 2 + v.imJ ^ 2)
    have hr_sq : r ^ 2 = v.imI ^ 2 + v.imJ ^ 2 := Real.sq_sqrt hpos.le
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr_sq
      have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
      linarith
    let w : ℍ[ℝ] := ⟨0, -(r⁻¹ * v.imJ), r⁻¹ * v.imI, 0⟩
    have hw0 : w.re = 0 := rfl
    have hw1 : w.imI = -(r⁻¹ * v.imJ) := rfl
    have hw2 : w.imJ = r⁻¹ * v.imI := rfl
    have hw3 : w.imK = 0 := rfl
    refine ⟨w, hw0, ?_, ?_⟩
    · have hsq : ‖w‖ * ‖w‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, normSq_eq_sum_sq, hw0, hw1, hw2, hw3]
        have hpoly1 : (0 : ℝ) ^ 2 + (-(r⁻¹ * v.imJ)) ^ 2 + (r⁻¹ * v.imI) ^ 2 + 0 ^ 2 =
            (r⁻¹) ^ 2 * (v.imI ^ 2 + v.imJ ^ 2) := by ring
        rw [hpoly1, ← hr_sq]
        have hpoly2 : (r⁻¹) ^ 2 * r ^ 2 = (r⁻¹ * r) ^ 2 := by ring
        rw [hpoly2, inv_mul_cancel₀ hr_ne]
        norm_num
      exact eq_one_of_mul_self_eq_one (norm_nonneg w) hsq
    · rw [inner_eq_components, hv, hw0, hw1, hw2, hw3]
      ring

private lemma inner_exp_smul_eq_zero (v w : ℍ[ℝ]) (hv : v.re = 0) (hw : w.re = 0)
    (horth : ⟪v, w⟫ = 0) (t : ℝ) :
    ⟪NormedSpace.exp (t • v), w⟫ = 0 := by
  have htv : (t • v).re = 0 := by
    rw [Quaternion.re_smul, hv, smul_zero]
  rw [Quaternion.exp_of_re_eq_zero (t • v) htv, smul_smul]
  rw [Quaternion.inner_def, add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc,
    Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul,
    Quaternion.re_star, hw, smul_zero, zero_add, ← Quaternion.inner_def, horth, smul_zero]

theorem main_proof : ∀ (v : ℍ[ℝ]), v.re = 0 → ∀ q : ℍ[ℝ], ‖q‖ = 1 →
    ¬ (Metric.sphere (0 : ℍ[ℝ]) 1 ⊆
      closure (Set.range fun t : ℝ => q * NormedSpace.exp (t • v))) := by
  intro v hv q hq hdense
  obtain ⟨w, hw_re, hw_norm, hw_orth⟩ := exists_orth_unit_pure v hv
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, norm_zero] at hq
    norm_num at hq
  have hq_cancel : ∀ x : ℍ[ℝ], q⁻¹ * (q * x) = x := fun x => by
    rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
  let f : ℍ[ℝ] → ℝ := fun x => (q⁻¹ * x * star w).re
  have hf : Continuous f := by
    have hc1 : Continuous (fun _ : ℍ[ℝ] => q⁻¹) := continuous_const
    have hid : Continuous (fun x : ℍ[ℝ] => x) := continuous_id
    have hc2 : Continuous (fun _ : ℍ[ℝ] => star w) := continuous_const
    have h1 : Continuous (fun x : ℍ[ℝ] => q⁻¹ * x) := hc1.fun_mul hid
    have h2 : Continuous (fun x : ℍ[ℝ] => q⁻¹ * x * star w) := h1.fun_mul hc2
    exact Quaternion.continuous_re.comp h2
  have hc0 : Continuous (fun _ : ℍ[ℝ] => (0 : ℝ)) := continuous_const
  have hclosed : IsClosed {x : ℍ[ℝ] | f x = 0} := isClosed_eq hf hc0
  have hsub : Set.range (fun t : ℝ => q * NormedSpace.exp (t • v)) ⊆ {x : ℍ[ℝ] | f x = 0} := by
    rintro _ ⟨t, rfl⟩
    show (q⁻¹ * (q * NormedSpace.exp (t • v)) * star w).re = 0
    rw [hq_cancel, ← Quaternion.inner_def]
    exact inner_exp_smul_eq_zero v w hv hw_re hw_orth t
  have hcl : closure (Set.range fun t : ℝ => q * NormedSpace.exp (t • v)) ⊆
      {x : ℍ[ℝ] | f x = 0} :=
    closure_minimal hsub hclosed
  have hz_mem : q * w ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_mul, hq, hw_norm, one_mul]
  have hz_zero : f (q * w) = 0 := hcl (hdense hz_mem)
  have hz_one : f (q * w) = 1 := by
    show (q⁻¹ * (q * w) * star w).re = 1
    rw [hq_cancel, ← Quaternion.inner_def, Quaternion.inner_self,
      Quaternion.normSq_eq_norm_mul_self, hw_norm, one_mul]
  linarith

end S3NoDenseOrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_335535.main := S3NoDenseOrbitProof.main_proof
