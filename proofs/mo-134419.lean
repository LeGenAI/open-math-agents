import OMAStatements.S_mo_134419
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

theorem OMA.solution : type_of% @OMA.S_mo_134419.main := by
  intro k₀ k R B _ _ _ _ _ _ τ σ d j A u v ω s t h c hv hc h1 h2 hinj y
  have hcj : c ^ j ≠ 0 := pow_ne_zero j hc
  -- the complexified matrix has injective action, using the second identity
  have hσinj : Function.Injective (σ.mapMatrix A).mulVec := by
    intro x₁ x₂ hx
    have e1 := h2 x₁
    have e2 := h2 x₂
    have e : (c ^ j) • (s x₁ * h ^ j) = (c ^ j) • (s x₂ * h ^ j) := by
      rw [← e1, ← e2, hx]
    have e' := congrArg (fun b : B => (c ^ j)⁻¹ • b) e
    simp only [inv_smul_smul₀ hcj] at e'
    exact hinj e'
  have hσu : IsUnit (σ.mapMatrix A) := Matrix.mulVec_injective_iff_isUnit.mp hσinj
  have hdetσ : IsUnit (σ A.det) := by
    rw [RingHom.map_det σ A]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hσu
  have hdet : A.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdetσ
    exact not_isUnit_zero hdetσ
  -- hence the matrix over k is invertible
  have hτu : IsUnit (τ.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det τ A]
    exact (Ne.isUnit hdet).map τ
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hτu
  have hinjτ := Matrix.mulVec_injective_iff_isUnit.mpr hτu
  obtain ⟨x, hx⟩ := hsurj y
  refine ExistsUnique.intro x ?_ ?_
  · show u x * ω ^ j = v y
    rw [← h1 x, hx]
  · intro x' hx'
    have hx'' : u x' * ω ^ j = v y := hx'
    apply hinjτ
    apply hv
    rw [h1 x', hx'', hx]
