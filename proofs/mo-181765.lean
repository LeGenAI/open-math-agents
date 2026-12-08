import OMAStatements.S_mo_181765

namespace LatticeScalingProof

theorem main_proof : ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Set E) (w : E → E) (a : ℝ), a ≠ 0 → ∀ v : E → E,
    (∀ x ∈ L, a • x + v (a • x) = a • (x + w x)) ↔
    (∀ y ∈ (fun x : E => a • x) '' L, v y = a • w (a⁻¹ • y)) := by
  intro E _ _ L w a ha v
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 := h x hx
    rw [smul_add] at h1
    simp only [inv_smul_smul₀ ha]
    exact add_left_cancel h1
  · intro h x hx
    have h1 := h (a • x) ⟨x, hx, rfl⟩
    rw [inv_smul_smul₀ ha] at h1
    rw [h1, smul_add]

end LatticeScalingProof

theorem OMA.solution : type_of% @OMA.S_mo_181765.main := LatticeScalingProof.main_proof
