import OMAStatements.S_mo_354488
import Mathlib

open OMA.S_mo_354488

theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hV hW hD h1 h2 h3 h4 h5 h6 h7 h8
  -- the comparison map W to V/D
  let φ : W →ₗ[K] V ⧸ D := D.mkQ ∘ₗ (LinearMap.fst K V U ∘ₗ pull)
  have hφ : ∀ w, φ w = D.mkQ (pull w).1 := fun w => rfl
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hker : E = LinearMap.ker φ := by
    ext w
    rw [LinearMap.mem_ker, hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · exact h3 w
    · intro hw
      have h := h4 (pull w) hw
      rw [h1] at h
      exact (Submodule.smul_mem_iff E h2ne).mp h
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨v, rfl⟩ := D.mkQ_surjective y
    refine ⟨(2 : K)⁻¹ • push (v, 0), ?_⟩
    rw [hφ, map_smul, h2, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) :=
    (Submodule.quotEquivOfEq E (LinearMap.ker φ) hker).trans (φ.quotKerEquivOfSurjective hsurj)
  have hi : ∀ w, i (E.mkQ w) = D.mkQ (pull w).1 := by
    intro w
    first
      | rfl
      | (show (φ.quotKerEquivOfSurjective hsurj)
            (Submodule.quotEquivOfEq E (LinearMap.ker φ) hker (Submodule.Quotient.mk w)) = _
         rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk])
  have hieq : ∀ g x, i (s g x) = t g (i x) := by
    intro g x
    obtain ⟨w, rfl⟩ := E.mkQ_surjective x
    rw [h7, hi, hi, h5, h6]
  have hq1 := Submodule.finrank_quotient_add_finrank D
  have hq2 := Submodule.finrank_quotient_add_finrank E
  have hiq := i.finrank_eq
  have hVD : Module.finrank K (V ⧸ D) = 2 := by omega
  have hE : Module.finrank K E = 20 := by omega
  refine ⟨hE, hVD, ⟨i, hi, hieq⟩, ?_⟩
  have hw := h8 hE
  unfold weightThree at hw ⊢
  obtain ⟨N, f, ρ, hN, hf, hat, e, he⟩ := hw
  refine ⟨N, f, ρ, hN, hf, hat, e.trans i, ?_⟩
  intro g x
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he]
  exact hieq g (e x)
