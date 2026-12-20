import OMAStatements.S_mo_511345

open OMA.S_mo_511345 Filter Topology Set
open scoped ContDiff

namespace Sol

theorem g_smooth (c : ℝ) : ContDiff ℝ ∞ (fun x => expNegInvGlue (c * x)) :=
  expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)

noncomputable def gk (c : ℝ) : A := ⟨fun x => expNegInvGlue (c * x), g_smooth c⟩

theorem gk_mem (c : ℝ) : gk c ∈ m := by
  show expNegInvGlue (c * 0) = 0
  rw [mul_zero]
  exact expNegInvGlue.zero

theorem pow_glue (k : ℕ) (hk : 0 < k) (x : ℝ) :
    expNegInvGlue ((k : ℝ) * x) ^ k = expNegInvGlue x := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases le_or_gt x 0 with hx | hx
  · have hkx : (k : ℝ) * x ≤ 0 := by nlinarith
    rw [expNegInvGlue.zero_of_nonpos hkx, expNegInvGlue.zero_of_nonpos hx, zero_pow hk.ne']
  · have hkx : 0 < (k : ℝ) * x := mul_pos hk' hx
    rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.mpr hkx), if_neg (not_le.mpr hx),
      ← Real.exp_nat_mul, mul_inv, mul_neg, ← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]

theorem gk_pow (k : ℕ) (hk : 0 < k) : gk (k : ℝ) ^ k = u := by
  apply Subtype.ext
  rw [Subring.coe_pow]
  funext x
  rw [Pi.pow_apply]
  exact pow_glue k hk x

theorem u_mem_pow (k : ℕ) : u ∈ m ^ k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · rw [← gk_pow k hk]
    exact Ideal.pow_mem_pow (gk_mem _) k

theorem u_mem_m : u ∈ m := by
  show u.val 0 = 0
  exact expNegInvGlue.zero

theorem u_not_mem : u ∉ germZero := by
  intro h
  change ∀ᶠ x in 𝓝 (0 : ℝ), u.val x = 0 at h
  obtain ⟨t, ht0, htpos⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  have h1 : expNegInvGlue t = 0 := ht0
  have h2 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < t from htpos)
  linarith

theorem vel_u : velocities u.val = Iic 0 := by
  ext v
  constructor
  · rintro ⟨γ, -, hγ0, hγd, hev⟩
    show v ≤ 0
    apply le_of_tendsto hγd.tendsto_slope_zero_right
    filter_upwards [hev, eventually_mem_nhdsWithin] with t ht htpos
    have htpos' : (0 : ℝ) < t := htpos
    have ht' : expNegInvGlue (γ t) = 0 := ht
    have hγt : γ t ≤ 0 := expNegInvGlue.zero_iff_nonpos.mp ht'
    show t⁻¹ • (γ (0 + t) - γ 0) ≤ 0
    rw [smul_eq_mul, zero_add, hγ0, sub_zero]
    have hinv : 0 < t⁻¹ := inv_pos.mpr htpos'
    nlinarith
  · intro hv
    have hv' : v ≤ 0 := hv
    refine Set.mem_ofPred.mpr ⟨fun t => t * v, by fun_prop, zero_mul v,
      hasDerivAt_mul_const v, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    show expNegInvGlue (t * v) = 0
    apply expNegInvGlue.zero_of_nonpos
    nlinarith

theorem vel_zero : velocities (fun _ => (0 : ℝ)) = univ := by
  apply eq_univ_of_forall
  intro v
  exact Set.mem_ofPred.mpr ⟨fun t => t * v, by fun_prop, zero_mul v,
    hasDerivAt_mul_const v, Eventually.of_forall fun _ => rfl⟩

end Sol

open Sol

theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  refine ⟨u_not_mem, u_mem_m, ?_, vel_u, vel_zero, ?_⟩
  · intro k
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) le_sup_right
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_sup_right (u_mem_pow k)
    · exact sup_le_sup_right le_sup_left _
  · rw [vel_u, vel_zero]
    intro h
    have h1 : (1 : ℝ) ∈ Iic (0 : ℝ) := by
      rw [h]
      exact mem_univ _
    have h2 : (1 : ℝ) ≤ 0 := h1
    linarith
