import OMAStatements.S_mo_405753
import Mathlib

namespace Sol

/-- An involution `a` with an injective `b` anticommuting with it has `+1`-eigenspace of
half the dimension. -/
theorem half_dim {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a b : V →ₗ[ℂ] V) (ha : ∀ x, a (a x) = x) (hb : Function.Injective b)
    (hab : ∀ x, a (b x) = -(b (a x))) (P M : Submodule ℂ V)
    (hP : ∀ x, x ∈ P ↔ a x = x) (hM : ∀ x, x ∈ M ↔ a x = -x) :
    2 * Module.finrank ℂ P = Module.finrank ℂ V := by
  have hPM : P.map b ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hM, hab, (hP x).1 hx]
  have hMP : M.map b ≤ P := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hP, hab, (hM x).1 hx, map_neg, neg_neg]
  have h1 : Module.finrank ℂ P ≤ Module.finrank ℂ M := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective b hb P)]
    exact Submodule.finrank_mono hPM
  have h2 : Module.finrank ℂ M ≤ Module.finrank ℂ P := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective b hb M)]
    exact Submodule.finrank_mono hMP
  have hinf : P ⊓ M = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 := (hP x).1 (Submodule.mem_inf.mp hx).1
    have hx2 := (hM x).1 (Submodule.mem_inf.mp hx).2
    have hxx : x = -x := hx1.symm.trans hx2
    have hsum : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      calc x + x = x + -x := congrArg (fun y => x + y) hxx
        _ = 0 := add_neg_cancel x
    rcases smul_eq_zero.mp hsum with h | h
    · norm_num at h
    · exact h
  have hsup : P ⊔ M = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℂ) • (x + a x), ?_, (1 / 2 : ℂ) • (x - a x), ?_, ?_⟩
    · rw [hP, map_smul, map_add, ha, add_comm]
    · rw [hM, map_smul, map_sub, ha, ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
      norm_num
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P M
  rw [hsup, hinf, finrank_top, finrank_bot] at hdim
  omega

/-- Matrix form: `A² = 1`, `B² = q` with `q ≠ 0` real, `AB + BA = 0`. -/
theorem matrix_half {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (q : ℝ) (hq : q ≠ 0)
    (hAA : A * A = 1) (hBB : B * B = algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) q)
    (hAB : A * B + B * A = 0) :
    2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) = N := by
  have hAB' : A * B = -(B * A) := eq_neg_of_add_eq_zero_left hAB
  have ha : ∀ x, Matrix.toLin' A (Matrix.toLin' A x) = x := by
    intro x
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hab : ∀ x, Matrix.toLin' A (Matrix.toLin' B x) = -(Matrix.toLin' B (Matrix.toLin' A x)) := by
    intro x
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB', Matrix.neg_mulVec]
  have hb : Function.Injective (Matrix.toLin' B) := by
    intro x y hxy
    simp only [Matrix.toLin'_apply] at hxy
    have h2 : Matrix.mulVec (B * B) x = Matrix.mulVec (B * B) y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    rw [hBB, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec] at h2
    have h3 := congrArg (fun z => q⁻¹ • z) h2
    simp only [smul_smul, inv_mul_cancel₀ hq, one_smul] at h3
    exact h3
  have hP : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (A - 1)) ↔ Matrix.toLin' A x = x := by
    intro x
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hM : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (A + 1)) ↔ Matrix.toLin' A x = -x := by
    intro x
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg]
  have key := half_dim (Matrix.toLin' A) (Matrix.toLin' B) ha hb hab _ _ hP hM
  rw [Module.finrank_fin_fun] at key
  exact key

/-- A nonzero vector orthogonal to `v`, given two distinct coordinates. -/
theorem exists_orth {n : ℕ} (v : Fin n → ℝ) (i0 i1 : Fin n) (h01 : i0 ≠ i1) :
    ∃ w : Fin n → ℝ, v ⬝ᵥ w = 0 ∧ w ⬝ᵥ w ≠ 0 := by
  by_cases hv0 : v i0 = 0
  · refine ⟨Pi.single i0 1, ?_, ?_⟩
    · rw [dotProduct_single, hv0, zero_mul]
    · rw [dotProduct_single, Pi.single_eq_same]
      norm_num
  · refine ⟨Pi.single i0 (v i1) - Pi.single i1 (v i0), ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_single, dotProduct_single]
      ring
    · rw [sub_dotProduct, single_dotProduct, single_dotProduct, Pi.sub_apply, Pi.sub_apply,
        Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne h01,
        Pi.single_eq_of_ne h01.symm]
      intro h
      nlinarith [mul_self_pos.mpr hv0, mul_self_nonneg (v i1)]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_405753.main := by
  intro n N hn ρ v hv
  have hQ : ∀ u : Fin n → ℝ, OMA.S_mo_405753.Q n u = u ⬝ᵥ u := by
    intro u
    first
      | (simp only [OMA.S_mo_405753.Q, QuadraticMap.weightedSumSquares_apply, one_smul]; rfl)
      | simp [OMA.S_mo_405753.Q, dotProduct]
  obtain ⟨w, hvw, hww⟩ := Sol.exists_orth v ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun h => by simp [Fin.ext_iff] at h)
  have hQv : OMA.S_mo_405753.Q n v = 1 := by
    rw [hQ]
    show ∑ i, v i * v i = 1
    rw [← hv]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpol : QuadraticMap.polar (OMA.S_mo_405753.Q n) v w = 0 := by
    rw [QuadraticMap.polar, hQ, hQ, hQ, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm w v, hvw]
    ring
  have hAA : ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v) *
      ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v) = 1 := by
    rw [← map_mul ρ, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, hQv, map_one]
  have hBB : ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) w) *
      ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) w) =
      algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) (OMA.S_mo_405753.Q n w) := by
    rw [← map_mul ρ, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
  have hAB : ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v) *
      ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) w) +
      ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) w) *
      ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v) = 0 := by
    rw [← map_mul ρ, ← map_mul ρ, ← map_add ρ, CliffordAlgebra.ι_mul_ι_add_swap, AlgHom.commutes,
      hpol, map_zero]
  exact Sol.matrix_half _ _ (OMA.S_mo_405753.Q n w) (by rw [hQ]; exact hww) hAA hBB hAB
