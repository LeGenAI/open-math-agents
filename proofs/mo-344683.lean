import OMAStatements.S_mo_344683

namespace TraceNormCompletion

open OMA.S_mo_344683
open scoped ComplexConjugate

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The vector functional -/

omit [CompleteSpace H] in
theorem vf_add (Ω : H) (x y : H →L[ℂ] H) :
    vectorFunctional Ω (x + y) = vectorFunctional Ω x + vectorFunctional Ω y := by
  simp [vectorFunctional]

omit [CompleteSpace H] in
theorem vf_sub (Ω : H) (x y : H →L[ℂ] H) :
    vectorFunctional Ω (x - y) = vectorFunctional Ω x - vectorFunctional Ω y := by
  simp [vectorFunctional]

omit [CompleteSpace H] in
theorem vf_smul (Ω : H) (c : ℂ) (x : H →L[ℂ] H) :
    vectorFunctional Ω (c • x) = c * vectorFunctional Ω x := by
  simp [vectorFunctional]

theorem vf_star_mul (Ω : H) (x y : H →L[ℂ] H) :
    vectorFunctional Ω (star x * y) = inner ℂ (x Ω) (y Ω) := by
  simp only [vectorFunctional, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right]

theorem vf_star (Ω : H) (x : H →L[ℂ] H) :
    vectorFunctional Ω (star x) = conj (vectorFunctional Ω x) := by
  simp only [vectorFunctional, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

omit [CompleteSpace H] in
theorem vf_one {Ω : H} (h : ‖Ω‖ = 1) : vectorFunctional Ω 1 = 1 := by
  simp [vectorFunctional, inner_self_eq_norm_sq_to_K, h]

omit [CompleteSpace H] in
theorem vf_nonneg (Ω : H) {x : H →L[ℂ] H} (hx : 0 ≤ x) : 0 ≤ (vectorFunctional Ω x).re :=
  ((ContinuousLinearMap.nonneg_iff_isPositive x).1 hx).re_inner_nonneg_right Ω

/-! ### Membership in a von Neumann algebra -/

theorem mem_of_commute (M : VonNeumannAlgebra H) {x : H →L[ℂ] H}
    (h : ∀ g ∈ M.commutant, Commute g x) : x ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  exact h

theorem commute_of_mem (M : VonNeumannAlgebra H) {x g : H →L[ℂ] H} (hx : x ∈ M)
    (hg : g ∈ M.commutant) : Commute g x :=
  (VonNeumannAlgebra.mem_commutant_iff.1 hg x hx).symm

theorem abs_mem (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M) : CFC.abs x ∈ M :=
  mem_of_commute M fun _ hg => Commute.cfcAbs_right (commute_of_mem M hx hg).symm
    (commute_of_mem M hx (star_mem hg)).symm

theorem sqrt_mem (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M) : CFC.sqrt x ∈ M :=
  mem_of_commute M fun _ hg => (Commute.cfcₙ_nnreal (commute_of_mem M hx hg).symm _).symm

/-! ### The trace norm -/

/-- The unnormalized trace norm. -/
noncomputable def N (Ω : H) (x : H →L[ℂ] H) : ℝ := (vectorFunctional Ω (CFC.abs x)).re

theorem N_nonneg (Ω : H) (x : H →L[ℂ] H) : 0 ≤ N Ω x := vf_nonneg Ω (CFC.abs_nonneg x)

theorem N_smul (Ω : H) (c : ℂ) (x : H →L[ℂ] H) : N Ω (c • x) = ‖c‖ * N Ω x := by
  unfold N
  rw [CFC.abs_smul, ← Complex.coe_smul, vf_smul, Complex.re_ofReal_mul]

theorem N_zero (Ω : H) : N Ω (0 : H →L[ℂ] H) = 0 := by
  simp [N, vectorFunctional]

theorem norm_abs_apply (x : H →L[ℂ] H) (v : H) : ‖CFC.abs x v‖ = ‖x v‖ := by
  have h1 : star (CFC.abs x) * CFC.abs x = star x * x := by
    rw [(CFC.abs_nonneg x).isSelfAdjoint.star_eq, CFC.abs_mul_abs]
  have h2 := congrArg (vectorFunctional v) h1
  rw [vf_star_mul, vf_star_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖CFC.abs x v‖ ^ 2 = ‖x v‖ ^ 2 := by exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- The regularized polar decomposition `x = v (|x| + ε)`. -/
theorem exists_polar (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ M, 0 ≤ c ∧ c * (CFC.abs x + (ε : ℂ) • 1) = 1 ∧ (CFC.abs x + (ε : ℂ) • 1) * c = 1 ∧
      x * c ∈ M ∧ ‖x * c‖ ≤ 1 := by
  set a := CFC.abs x with ha
  have ha0 : 0 ≤ a := CFC.abs_nonneg x
  have haM : a ∈ M := abs_mem M hx
  have hapos := (ContinuousLinearMap.nonneg_iff_isPositive a).1 ha0
  have hbM : a + (ε : ℂ) • 1 ∈ M :=
    add_mem haM (M.toStarSubalgebra.smul_mem (one_mem M) _)
  have hunit : IsUnit (a + (ε : ℂ) • (1 : H →L[ℂ] H)) := by
    have h1 : (-ε : ℝ) ∉ spectrum ℝ a := fun h => by
      have := spectrum_nonneg_of_nonneg ha0 h
      linarith
    rw [spectrum.notMem_iff] at h1
    have h2 : algebraMap ℝ (H →L[ℂ] H) (-ε) - a = -(a + (ε : ℂ) • 1) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_smul, Complex.coe_smul]
      abel
    rw [h2] at h1
    exact (IsUnit.neg_iff _).1 h1
  obtain ⟨b, hb⟩ := hunit
  have hcb : (↑b⁻¹ : H →L[ℂ] H) * (a + (ε : ℂ) • 1) = 1 := by rw [← hb]; exact b.inv_mul
  have hbc : (a + (ε : ℂ) • 1) * (↑b⁻¹ : H →L[ℂ] H) = 1 := by rw [← hb]; exact b.mul_inv
  have hcM : (↑b⁻¹ : H →L[ℂ] H) ∈ M := mem_of_commute M fun g hg =>
    Commute.units_inv_right (by rw [hb]; exact commute_of_mem M hbM hg)
  have hlow : ∀ w : H, 0 ≤ RCLike.re (inner ℂ w (a w)) := fun w =>
    hapos.re_inner_nonneg_right w
  refine ⟨↑b⁻¹, hcM, ?_, hcb, hbc, mul_mem hx hcM, ?_⟩
  · have hb0 : 0 ≤ (b : H →L[ℂ] H) := by
      rw [hb]
      refine add_nonneg ha0 ?_
      rw [Complex.coe_smul]
      exact smul_nonneg hε.le zero_le_one
    exact CFC.inv_nonneg_of_nonneg b hb0
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    set w := (↑b⁻¹ : H →L[ℂ] H) v with hw
    have hv : v = a w + (ε : ℂ) • w := by
      have := congrArg (fun T : H →L[ℂ] H => T v) hbc
      simpa [hw] using this.symm
    rw [mul_apply_eq_comp, ← hw, ← norm_abs_apply, ← ha, one_mul]
    have h1 : ‖v‖ ^ 2 = ‖a w‖ ^ 2 + 2 * RCLike.re (inner ℂ (a w) ((ε : ℂ) • w)) +
        ‖(ε : ℂ) • w‖ ^ 2 := by
      rw [hv]
      exact norm_add_sq (𝕜 := ℂ) _ _
    have h2 : 0 ≤ RCLike.re (inner ℂ (a w) ((ε : ℂ) • w)) := by
      rw [inner_smul_right, ← inner_conj_symm]
      have h3 := hlow w
      simp only [RCLike.re_to_complex] at h3 ⊢
      rw [Complex.re_ofReal_mul, Complex.conj_re]
      exact mul_nonneg hε.le h3
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg ‖(ε : ℂ) • w‖]

section Trace

variable {M : VonNeumannAlgebra H} {Ω : H} (hΩ : ‖Ω‖ = 1)
  (htr : ∀ x ∈ M, ∀ y ∈ M, vectorFunctional Ω (x * y) = vectorFunctional Ω (y * x))

include hΩ htr

theorem re_le_N {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) (hy1 : ‖y‖ ≤ 1) :
    (vectorFunctional Ω (y * x)).re ≤ N Ω x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hcM, hc0, hcb, hbc, hvM, hv1⟩ := exists_polar M hx hε
  set b := CFC.abs x + (ε : ℂ) • (1 : H →L[ℂ] H) with hb
  have hbM : b ∈ M := add_mem (abs_mem M hx) (M.toStarSubalgebra.smul_mem (one_mem M) _)
  have hb0 : 0 ≤ b := by
    refine add_nonneg (CFC.abs_nonneg x) ?_
    rw [Complex.coe_smul]
    exact smul_nonneg hε.le zero_le_one
  set s := CFC.sqrt b with hs
  have hss : s * s = b := CFC.sqrt_mul_sqrt_self b hb0
  have hsM : s ∈ M := sqrt_mem M hbM
  have hsa : star s = s := (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq
  have h1 : y * x = (y * (x * c) * s) * s := by
    rw [mul_assoc _ s s, hss, mul_assoc y, mul_assoc x, hcb, mul_one]
  have h2 : vectorFunctional Ω (y * x) = inner ℂ (s Ω) ((y * (x * c)) (s Ω)) := by
    rw [h1, htr _ (mul_mem (mul_mem hy hvM) hsM) _ hsM]
    conv_lhs => rw [← hsa]
    rw [vf_star_mul, hsa]
    rfl
  have h3 : ‖s Ω‖ ^ 2 = N Ω x + ε := by
    have h4 : vectorFunctional Ω b = inner ℂ (s Ω) (s Ω) := by
      rw [← vf_star_mul, hsa, hss]
    rw [inner_self_eq_norm_sq_to_K, hb, vf_add, vf_smul, vf_one hΩ, mul_one] at h4
    have h5 := congrArg Complex.re h4
    rw [Complex.add_re, Complex.ofReal_re] at h5
    unfold N
    rw [h5]
    norm_cast
  have h6 : ‖y * (x * c)‖ ≤ 1 :=
    (norm_mul_le _ _).trans (mul_le_one₀ hy1 (norm_nonneg _) hv1)
  calc (vectorFunctional Ω (y * x)).re ≤ ‖vectorFunctional Ω (y * x)‖ := Complex.re_le_norm _
    _ ≤ ‖s Ω‖ * ‖(y * (x * c)) (s Ω)‖ := by rw [h2]; exact norm_inner_le_norm _ _
    _ ≤ ‖s Ω‖ * (1 * ‖s Ω‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact ((y * (x * c)).le_opNorm _).trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    _ = ‖s Ω‖ ^ 2 := by ring
    _ = N Ω x + ε := h3

omit htr in
theorem N_le_re {x : H →L[ℂ] H} (hx : x ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ M, ‖y‖ ≤ 1 ∧ N Ω x ≤ (vectorFunctional Ω (y * x)).re + ε := by
  obtain ⟨c, hcM, hc0, hcb, hbc, hvM, hv1⟩ := exists_polar M hx hε
  refine ⟨star (x * c), star_mem hvM, by rw [norm_star]; exact hv1, ?_⟩
  have hcs : star c = c := hc0.isSelfAdjoint.star_eq
  set a := CFC.abs x with ha
  have e1 : c * a = 1 - (ε : ℂ) • c := by
    rw [mul_add, mul_smul_comm, mul_one] at hcb
    exact eq_sub_of_add_eq hcb
  have e2 : star (x * c) * x = a - (ε : ℂ) • 1 + ((ε : ℂ) * ε) • c := by
    rw [star_mul, hcs, mul_assoc, ← CFC.abs_mul_abs, ← ha, ← mul_assoc, e1, sub_mul, one_mul,
      smul_mul_assoc, e1, smul_sub, smul_smul]
    abel
  rw [e2, vf_add, vf_sub, vf_smul, vf_smul, vf_one hΩ, mul_one, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have h1 := mul_nonneg (mul_self_nonneg ε) (vf_nonneg Ω hc0)
  unfold N
  rw [← ha]
  linarith

theorem N_add {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : N Ω (x + y) ≤ N Ω x + N Ω y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, hz, hz1, hz2⟩ := N_le_re (M := M) hΩ (add_mem hx hy) hε
  rw [mul_add, vf_add, Complex.add_re] at hz2
  have h1 := re_le_N hΩ htr hx hz hz1
  have h2 := re_le_N hΩ htr hy hz hz1
  linarith

theorem N_star_le {x : H →L[ℂ] H} (hx : x ∈ M) : N Ω (star x) ≤ N Ω x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, hz, hz1, hz2⟩ := N_le_re (M := M) hΩ (star_mem hx) hε
  have h1 : z * star x = star (x * star z) := by rw [star_mul, star_star]
  rw [h1, vf_star, Complex.conj_re, htr _ hx _ (star_mem hz)] at hz2
  have h2 := re_le_N hΩ htr hx (star_mem hz) (by rw [norm_star]; exact hz1)
  linarith

theorem N_star {x : H →L[ℂ] H} (hx : x ∈ M) : N Ω (star x) = N Ω x := by
  refine le_antisymm (N_star_le hΩ htr hx) ?_
  have := N_star_le hΩ htr (star_mem hx)
  rwa [star_star] at this

theorem eq_zero_of_N (hsep : ∀ x ∈ M, x Ω = 0 → x = 0) {x : H →L[ℂ] H} (hx : x ∈ M)
    (h : N Ω x = 0) : x = 0 := by
  by_contra hne
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hne
  have h1 := re_le_N hΩ htr hx (y := ((‖x‖⁻¹ : ℝ) : ℂ) • star x)
    (M.toStarSubalgebra.smul_mem (star_mem hx) _) (by
      rw [norm_smul, norm_star, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [h, smul_mul_assoc, vf_smul, vf_star_mul, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K] at h1
  have h2 : (((‖x Ω‖ : ℝ) : ℂ) ^ 2).re = ‖x Ω‖ ^ 2 := by norm_cast
  have h3 : ‖x‖⁻¹ * ‖x Ω‖ ^ 2 ≤ 0 := by rw [← h2]; exact h1
  have h4 : ‖x Ω‖ ^ 2 ≤ 0 := by
    by_contra h5
    push Not at h5
    exact absurd h3 (not_le.2 (mul_pos (inv_pos.2 hn) h5))
  have h5 : ‖x Ω‖ = 0 := by
    have := sq_nonneg ‖x Ω‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
  exact hne (hsep x hx (norm_eq_zero.1 h5))

end Trace

/-! ### The modular conjugation -/

section Conjugation

variable (J : H ≃ₗᵢ⋆[ℂ] H)

omit [CompleteSpace H] in
theorem inner_J (x y : H) : inner ℂ (J x) (J y) = inner ℂ y x := by
  have h1 : J x + J y = J (x + y) := (map_add J x y).symm
  have h2 : J x - J y = J (x - y) := (map_sub J x y).symm
  have h3 : J x - Complex.I • J y = J (x + Complex.I • y) := by
    rw [map_add, map_smulₛₗ]
    simp [sub_eq_add_neg]
  have h4 : J x + Complex.I • J y = J (x - Complex.I • y) := by
    rw [map_sub, map_smulₛₗ]
    simp
  rw [← inner_conj_symm y x, inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J x) (J y),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y]
  simp only [RCLike.I_to_complex]
  rw [h1, h2, h3, h4, J.norm_map, J.norm_map, J.norm_map, J.norm_map]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, Complex.coe_algebraMap,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

omit [CompleteSpace H] in
theorem conjugate_apply (x : H →L[ℂ] H) (v : H) : conjugate J x v = J (x (J v)) := rfl

variable {J} (hJ : Function.Involutive J)

omit [CompleteSpace H] in
theorem conjugate_add (x y : H →L[ℂ] H) :
    conjugate J (x + y) = conjugate J x + conjugate J y := by
  ext v
  simp [conjugate_apply]

omit [CompleteSpace H] in
theorem conjugate_smul (c : ℂ) (x : H →L[ℂ] H) :
    conjugate J (c • x) = conj c • conjugate J x := by
  ext v
  exact map_smulₛₗ J c (x (J v))

include hJ

omit [CompleteSpace H] in
theorem conjugate_conjugate (x : H →L[ℂ] H) : conjugate J (conjugate J x) = x := by
  ext v
  rw [conjugate_apply, conjugate_apply, hJ, hJ]

omit [CompleteSpace H] in
theorem conjugate_mul (x y : H →L[ℂ] H) :
    conjugate J (x * y) = conjugate J x * conjugate J y := by
  ext v
  rw [mul_apply_eq_comp, conjugate_apply, conjugate_apply, conjugate_apply, hJ]
  rfl

theorem inner_conjugate (x : H →L[ℂ] H) (v w : H) :
    inner ℂ v (conjugate J x w) = inner ℂ (x (J w)) (J v) := by
  rw [conjugate_apply]
  conv_lhs => rw [← hJ v]
  rw [inner_J]

theorem conjugate_star (x : H →L[ℂ] H) : conjugate J (star x) = star (conjugate J x) := by
  ext v
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_conjugate hJ, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (conjugate J x w) v, inner_conjugate hJ, inner_conj_symm]

theorem conjugate_nonneg {x : H →L[ℂ] H} (hx : 0 ≤ x) : 0 ≤ conjugate J x := by
  have h1 : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx
  have h2 : star (CFC.sqrt x) = CFC.sqrt x := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have h3 : conjugate J x = star (conjugate J (CFC.sqrt x)) * conjugate J (CFC.sqrt x) := by
    rw [← conjugate_star hJ, h2, ← conjugate_mul hJ, h1]
  rw [h3]
  exact star_mul_self_nonneg _

theorem conjugate_abs (x : H →L[ℂ] H) : conjugate J (CFC.abs x) = CFC.abs (conjugate J x) := by
  have h : conjugate J (CFC.abs x) * conjugate J (CFC.abs x) =
      star (conjugate J x) * conjugate J x := by
    rw [← conjugate_mul hJ, CFC.abs_mul_abs, conjugate_mul hJ, conjugate_star hJ]
  exact (CFC.sqrt_unique h (conjugate_nonneg hJ (CFC.abs_nonneg x))).symm

end Conjugation

/-! ### Completions -/

theorem exists_completion {A : Type u} [AddCommGroup A] [Module ℂ A] (p : A → ℝ)
    (h0 : ∀ x, 0 ≤ p x) (hs : ∀ (c : ℂ) x, p (c • x) = ‖c‖ * p x)
    (ha : ∀ x y, p (x + y) ≤ p x + p y) (hz : ∀ x, p x = 0 → x = 0) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      Completes p E := by
  let _ : Norm A := ⟨p⟩
  have core : NormedSpace.Core ℂ A :=
    { norm_nonneg := h0
      norm_smul := hs
      norm_triangle := ha
      norm_eq_zero_iff := fun x => ⟨hz x, fun h => by
        have := hs 0 0
        rw [zero_smul, norm_zero, zero_mul] at this
        rw [h]
        exact this⟩ }
  let _ : NormedAddCommGroup A := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℂ A := NormedSpace.ofCore core
  refine ⟨UniformSpace.Completion A, inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := A)).toLinearMap,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := A)).injective,
    UniformSpace.Completion.denseRange_coe, fun x => ?_⟩
  exact UniformSpace.Completion.norm_coe x

theorem main_proof : type_of% @OMA.S_mo_344683.main.{u} := by
  intro H _ _ _ M _ s mass hmass
  have hΩ := s.unit_vector
  have htr := s.tracial
  have hsep : ∀ x ∈ M, x s.Ω = 0 → x = 0 := fun x hx h0 => by
    have h1 := @s.separating ⟨x, hx⟩ 0 (by simpa using h0)
    exact congrArg Subtype.val h1
  intro τ τ'
  have hp : ∀ x, traceNorm τ x = mass * N s.Ω x := fun x => by
    change ((mass : ℂ) * vectorFunctional s.Ω (CFC.abs x)).re = _
    rw [Complex.re_ofReal_mul]
    rfl
  have hJ := s.involution
  have hp' : ∀ x ∈ M.commutant, traceNorm τ' x = traceNorm τ (conjugate s.J (star x)) := by
    intro x hx
    have hxM : conjugate s.J x ∈ M := (s.conjugates_commutant x).1 hx
    rw [hp, conjugate_star hJ, N_star hΩ htr hxM]
    change ((mass : ℂ) * vectorFunctional s.Ω (conjugate s.J (star (CFC.abs x)))).re = _
    rw [(CFC.abs_nonneg x).isSelfAdjoint.star_eq, conjugate_abs hJ, Complex.re_ofReal_mul]
    rfl
  obtain ⟨E, i1, i2, i3, i, hi1, hi2, hi3⟩ :=
    exists_completion (A := M.toStarSubalgebra) (fun x => traceNorm τ x)
      (fun x => by simp only [hp]; exact mul_nonneg hmass.le (N_nonneg _ _))
      (fun c x => by
        simp only [hp]
        change mass * N s.Ω (c • (x : H →L[ℂ] H)) = _
        rw [N_smul]
        ring)
      (fun x y => by
        simp only [hp]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (N_add hΩ htr x.2 y.2) hmass.le)
      (fun x h => by
        simp only [hp] at h
        exact Subtype.ext (eq_zero_of_N hΩ htr hsep x.2 ((mul_eq_zero.1 h).resolve_left hmass.ne')))
  have hmem : ∀ x ∈ M.commutant, conjugate s.J (star x) ∈ M := fun x hx =>
    (s.conjugates_commutant _).1 (star_mem hx)
  let θ : M.commutant.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
    { toFun := fun x => ⟨conjugate s.J (star (x : H →L[ℂ] H)), hmem x x.2⟩
      map_add' := fun x y => Subtype.ext (by
        change conjugate s.J (star ((x : H →L[ℂ] H) + y)) = _
        rw [star_add, conjugate_add]
        rfl)
      map_smul' := fun c x => Subtype.ext (by
        change conjugate s.J (star (c • (x : H →L[ℂ] H))) = _
        rw [star_smul, conjugate_smul, RCLike.star_def, Complex.conj_conj]
        rfl) }
  have hθs : Function.Surjective θ := fun y => by
    have h1 : conjugate s.J (y : H →L[ℂ] H) ∈ M.commutant := by
      rw [s.conjugates_commutant, conjugate_conjugate hJ]
      exact y.2
    refine ⟨⟨star (conjugate s.J (y : H →L[ℂ] H)), star_mem h1⟩, Subtype.ext ?_⟩
    change conjugate s.J (star (star (conjugate s.J (y : H →L[ℂ] H)))) = _
    rw [star_star, conjugate_conjugate hJ]
  have hθi : Function.Injective θ := fun x y hxy => by
    have h1 : conjugate s.J (star (x : H →L[ℂ] H)) = conjugate s.J (star (y : H →L[ℂ] H)) :=
      congrArg Subtype.val hxy
    have h2 := congrArg (conjugate s.J) h1
    rw [conjugate_conjugate hJ, conjugate_conjugate hJ] at h2
    exact Subtype.ext (star_injective h2)
  refine ⟨E, i1, i2, i3, E, i1, i2, i3, ⟨i, hi1, hi2, hi3⟩, ⟨i.comp θ, ?_, ?_, ?_⟩,
    ⟨LinearIsometryEquiv.refl ℂ E⟩⟩
  · exact hi1.comp hθi
  · change DenseRange (i ∘ θ)
    unfold DenseRange
    rw [hθs.range_comp]
    exact hi2
  · intro x
    change ‖i (θ x)‖ = traceNorm τ' x
    rw [hi3, hp' x x.2]
    rfl

end TraceNormCompletion

theorem OMA.solution : type_of% @OMA.S_mo_344683.main := TraceNormCompletion.main_proof
