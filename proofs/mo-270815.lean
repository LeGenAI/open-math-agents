import OMAStatements.S_mo_270815

open Metric Set Topology

namespace Sol
open OMA.S_mo_270815

theorem norm_link (z : Link) : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2

theorem norm_cone (a : Cylinder) : ‖a.2.val • a.1.val‖ = a.2.val := by
  rw [norm_smul, norm_link, mul_one, Real.norm_eq_abs, abs_of_nonneg a.2.2.1]

noncomputable def cone (a : Cylinder) : ↥Disk :=
  ⟨a.2.val • a.1.val, by
    rw [mem_closedBall_zero_iff, norm_cone]
    exact a.2.2.2⟩

theorem cone_val (a : Cylinder) : (cone a).val = a.2.val • a.1.val := rfl

theorem cone_continuous : Continuous cone := by
  unfold cone
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)

theorem cone_surjective : Function.Surjective cone := by
  rintro ⟨w, hw⟩
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  by_cases h0 : w = 0
  · refine ⟨(⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩, ⟨0, le_rfl, zero_le_one⟩), ?_⟩
    apply Subtype.ext
    show (0 : ℝ) • (1 : ℂ) = w
    rw [zero_smul, h0]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    refine ⟨(⟨‖w‖⁻¹ • w, ?_⟩, ⟨‖w‖, norm_nonneg w, hw'⟩), ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · apply Subtype.ext
      show ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem cone_zero_iff (a : Cylinder) : (cone a).val = 0 ↔ a.2.val = 0 := by
  rw [cone_val]
  constructor
  · intro h
    have h2 := congrArg norm h
    rw [norm_cone, norm_zero] at h2
    exact h2
  · intro h
    rw [h, zero_smul]

theorem cone_eq_iff (a b : Cylinder) :
    cone a = cone b ↔ a = b ∨ (a.2.val = 0 ∧ b.2.val = 0) := by
  constructor
  · intro h
    have hv : a.2.val • a.1.val = b.2.val • b.1.val := congrArg Subtype.val h
    have ht : a.2.val = b.2.val := by
      have h2 := congrArg norm hv
      rw [norm_cone, norm_cone] at h2
      exact h2
    by_cases h0 : a.2.val = 0
    · exact Or.inr ⟨h0, ht.symm.trans h0⟩
    · left
      rw [← ht] at hv
      have hz : a.1.val = b.1.val := (smul_right_inj h0).mp hv
      exact Prod.ext (Subtype.ext hz) (Subtype.ext ht)
  · rintro (h | ⟨ha, hb⟩)
    · rw [h]
    · apply Subtype.ext
      rw [cone_val, cone_val, ha, hb, zero_smul, zero_smul]

theorem cone_chart : ConeChart cone :=
  ⟨(cone_continuous.isClosedMap).isQuotientMap cone_continuous cone_surjective,
    cone_val, cone_zero_iff, cone_eq_iff⟩

theorem smooth_poly : Algebra.Smooth ℂ (MvPolynomial Unit ℂ) :=
  ⟨inferInstance, inferInstance⟩

theorem zero_not_mem_top : (0 : ℂ) ∉ TopLayer := by
  intro h
  exact h (Set.mem_singleton 0)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_270815.main :=
  ⟨Sol.smooth_poly, isOpen_compl_singleton, dense_compl_singleton 0, Sol.zero_not_mem_top,
    isCompact_sphere 0 1, closedBall_mem_nhds 0 one_pos, ⟨homeomorphUnitSphereProd ℂ⟩,
    Sol.cone, Sol.cone_chart⟩
