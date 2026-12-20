import OMAStatements.S_mo_455962
import Mathlib

namespace Sol
open OMA.S_mo_455962

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem pair_left (X : V →ₗ[K] Ambient K V) (x y : V) :
    pairing (X x) (y, 0) = symbol X x y := by
  simp [pairing, symbol]

theorem pair_right (X : V →ₗ[K] Ambient K V) (x y : V) :
    pairing (x, 0) (X y) = - symbol X y x := by
  simp [pairing, symbol]

end Sol

open OMA.S_mo_455962 in
theorem OMA.solution : type_of% @OMA.S_mo_455962.main := by
  intro K V _ _ _
  have h1 : ∀ X : V →ₗ[K] Ambient K V,
      isotropicLift X ↔ ∀ x y, symbol X x y = symbol X y x := by
    intro X
    unfold isotropicLift
    simp only [Sol.pair_left, Sol.pair_right]
    constructor
    · intro h x y
      linear_combination h x y
    · intro h x y
      linear_combination h x y
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro B hB
    have hs : symbol ((LinearMap.inr K V (Module.Dual K V)).comp B) = B :=
      LinearMap.ext fun x => by simp [symbol]
    refine ⟨(LinearMap.inr K V (Module.Dual K V)).comp B, (h1 _).mpr ?_, hs⟩
    rw [hs]
    exact hB
  · intro X Y
    constructor
    · intro h
      refine ⟨(LinearMap.fst K V (Module.Dual K V)).comp (X - Y), fun x => ?_⟩
      have hx : (X x).2 = (Y x).2 := by
        have := LinearMap.congr_fun h x
        simpa [symbol] using this
      refine Prod.ext ?_ ?_
      · simp
      · simp [hx]
    · rintro ⟨A, hA⟩
      exact LinearMap.ext fun x => by simp [symbol, hA]
  · intro X Y a
    exact LinearMap.ext fun x => by simp [symbol]
  · intro T e hT hTe X Y hY x y
    have h := hT (X x) (y, 0)
    rw [hTe, ← hY, Sol.pair_left, Sol.pair_left] at h
    exact h
