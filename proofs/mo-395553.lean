import OMAStatements.S_mo_395553
import Mathlib

namespace Sol

open Polynomial

theorem part1 (d : ℕ) (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (I J : Ideal A) (e1 : (A ⧸ I) ≃ₗ[R] (Fin d → R)) (e2 : (A ⧸ J) ≃ₗ[R] (Fin d → R)) :
    (∀ x ∈ I, Ideal.Quotient.mk J x = 0) ↔ I = J := by
  constructor
  · intro h
    have hIJ : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
    let φ : (A ⧸ I) →ₗ[R] (A ⧸ J) := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
    have hφ : ∀ x : A, φ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := fun x => rfl
    have hφs : Function.Surjective φ := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I x, hφ x⟩
    let ψ : (Fin d → R) →ₗ[R] (Fin d → R) := e2.toLinearMap ∘ₗ φ ∘ₗ e1.symm.toLinearMap
    have hψ : ∀ a, ψ (e1 a) = e2 (φ a) := by
      intro a
      simp [ψ]
    have hψs : Function.Surjective ψ := by
      intro y
      obtain ⟨a, ha⟩ := hφs (e2.symm y)
      refine ⟨e1 a, ?_⟩
      rw [hψ, ha, LinearEquiv.apply_symm_apply]
    have hψi : Function.Injective ψ :=
      OrzechProperty.injective_of_surjective_endomorphism ψ hψs
    have hφi : Function.Injective φ := by
      intro a b hab
      have h2 : ψ (e1 a) = ψ (e1 b) := by rw [hψ, hψ, hab]
      exact e1.injective (hψi h2)
    refine le_antisymm hIJ ?_
    intro x hx
    have h0 : φ (Ideal.Quotient.mk I x) = φ 0 := by
      rw [map_zero, hφ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hφi h0)
  · rintro rfl x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem part2 (A : Type) [CommRing A] (g f : A) (hg : ∀ a b : A, g * a = g * b → a = b) :
    (∀ x y : A, g * f ∣ g * x - g * y ↔ f ∣ x - y) ∧
      (∀ z : A, g ∣ z ↔ ∃ x : A, g * f ∣ z - g * x) := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, hg _ _ ?_⟩
    linear_combination hc
  · rintro ⟨c, hc⟩
    exact ⟨c, by linear_combination g * hc⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, ⟨0, by linear_combination hw⟩⟩
  · rintro ⟨x, c, hc⟩
    exact ⟨x + f * c, by linear_combination hc⟩

theorem part3 (d : ℕ) (B : Type) [CommRing B] (r : ℕ) (hr : r ≤ d) (roots : Fin d → B) :
    OMA.S_mo_395553.pushClass r roots =
      ∑ t ∈ Finset.univ.powersetCard (d - r), ∏ i ∈ t, roots i := by
  unfold OMA.S_mo_395553.pushClass
  have hc : r ≤ (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hr
  rw [Finset.prod_X_add_C_coeff Finset.univ roots hc, Finset.card_univ, Fintype.card_fin]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ I J e1 e2
    exact Sol.part1 d R A I J e1 e2
  · intro A _ g f hg
    exact Sol.part2 A g f hg
  · intro B _ r hr
    exact ⟨fun roots => Sol.part3 d B r hr roots,
      fun l diag => Sol.part3 d B r hr (OMA.S_mo_395553.graphRoot l diag)⟩
