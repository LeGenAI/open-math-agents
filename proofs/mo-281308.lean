import OMAStatements.S_mo_281308
import Mathlib

namespace Sol

open Matrix

variable {K I : Type} [Field K] [Group I] {n : ℕ}

theorem mem_fixed (ρ : I →* Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    v ∈ OMA.S_mo_281308.fixedSpace ρ ↔ ∀ i, ρ i *ᵥ v = v := Iff.rfl

theorem inv_fixed (ρ : I →* Matrix (Fin n) (Fin n) K) (G : Matrix (Fin n) (Fin n) K)
    (hc : ∀ i, ∃ j, ρ i * G = G * ρ j) :
    ∀ v ∈ OMA.S_mo_281308.fixedSpace ρ, G.mulVecLin v ∈ OMA.S_mo_281308.fixedSpace ρ := by
  intro v hv
  rw [mem_fixed] at hv ⊢
  intro i
  obtain ⟨j, hj⟩ := hc i
  show ρ i *ᵥ (G *ᵥ v) = G *ᵥ v
  rw [Matrix.mulVec_mulVec, hj, ← Matrix.mulVec_mulVec, hv j]

theorem trace_filtered (w : Fin n → ℕ) (F J : Matrix (Fin n) (Fin n) K)
    (hF : OMA.S_mo_281308.filtered w F) (hJ : OMA.S_mo_281308.filtered w J) :
    (F * J).trace = (OMA.S_mo_281308.graded w F * OMA.S_mo_281308.graded w J).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, OMA.S_mo_281308.graded,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : w i = w j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
    rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [hJ j i h', mul_zero]
    · rw [hF i j h', zero_mul]

theorem trace_graded (w : Fin n → ℕ) (F : Matrix (Fin n) (Fin n) K) :
    (OMA.S_mo_281308.graded w F).trace = F.trace := by
  simp [Matrix.trace, OMA.S_mo_281308.graded]

variable [Fintype I]

/-- The averaging matrix of the representation. -/
noncomputable def avg (ρ : I →* Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (Fintype.card I : K)⁻¹ • ∑ i, ρ i

theorem rho_mul_avg (ρ : I →* Matrix (Fin n) (Fin n) K) (j : I) : ρ j * avg ρ = avg ρ := by
  unfold avg
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft j) (fun i => ρ i)

theorem avg_mulVec_mem (ρ : I →* Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    avg ρ *ᵥ v ∈ OMA.S_mo_281308.fixedSpace ρ := by
  rw [mem_fixed]
  intro j
  rw [Matrix.mulVec_mulVec, rho_mul_avg]

theorem avg_mulVec_fixed [CharZero K] (ρ : I →* Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (hv : v ∈ OMA.S_mo_281308.fixedSpace ρ) : avg ρ *ᵥ v = v := by
  have hv' : ∀ i, ρ i *ᵥ v = v := (mem_fixed ρ v).mp hv
  have hcard : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold avg
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [hv', Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]

theorem trace_restrict_eq [CharZero K] (ρ : I →* Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ v ∈ OMA.S_mo_281308.fixedSpace ρ, A.mulVecLin v ∈ OMA.S_mo_281308.fixedSpace ρ) :
    LinearMap.trace K (OMA.S_mo_281308.fixedSpace ρ) (A.mulVecLin.restrict hA) =
      (Fintype.card I : K)⁻¹ * ∑ i, (A * ρ i).trace := by
  let π : (Fin n → K) →ₗ[K] OMA.S_mo_281308.fixedSpace ρ :=
    LinearMap.codRestrict (OMA.S_mo_281308.fixedSpace ρ) (avg ρ).mulVecLin
      (fun v => avg_mulVec_mem ρ v)
  have h1 : A.mulVecLin.restrict hA =
      π ∘ₗ (A.mulVecLin ∘ₗ (OMA.S_mo_281308.fixedSpace ρ).subtype) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    show A *ᵥ (v : Fin n → K) = avg ρ *ᵥ (A *ᵥ (v : Fin n → K))
    rw [avg_mulVec_fixed ρ (A *ᵥ (v : Fin n → K)) (hA v v.2)]
  rw [h1, LinearMap.trace_comp_comm']
  have h2 : (A.mulVecLin ∘ₗ (OMA.S_mo_281308.fixedSpace ρ).subtype) ∘ₗ π =
      (A * avg ρ).mulVecLin := by
    apply LinearMap.ext
    intro v
    show A *ᵥ (avg ρ *ᵥ v) = (A * avg ρ) *ᵥ v
    rw [Matrix.mulVec_mulVec]
  rw [h2, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  unfold avg
  rw [Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  intro K I _ _ _ _ n w F J ρ hF hJ hgJ hcomm
  have hinv := Sol.inv_fixed ρ (OMA.S_mo_281308.graded w F) hcomm
  have hb : ∀ i, (F * J i).trace = (OMA.S_mo_281308.graded w F * ρ i).trace := by
    intro i
    rw [Sol.trace_filtered w F (J i) hF (hJ i), hgJ i]
  have ha := Sol.trace_restrict_eq ρ (OMA.S_mo_281308.graded w F) hinv
  simp only [← hb] at ha
  have hcard : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨hinv, ?_⟩
  dsimp only
  refine ⟨ha, hb, ?_⟩
  intro hall
  have hJt : ∀ i, (F * J i).trace = F.trace := by
    intro i
    rw [hb i, hall i, Matrix.mul_one, Sol.trace_graded]
  have hsum : (Fintype.card I : K)⁻¹ * ∑ i : I, (F * J i).trace = F.trace := by
    simp only [hJt]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard,
      one_mul]
  rw [ha]
  exact ⟨hsum, fun i => (hJt i).trans hsum.symm⟩
