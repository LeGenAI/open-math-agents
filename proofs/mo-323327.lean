import OMAStatements.S_mo_323327
import Mathlib

namespace Sol

open OMA.S_mo_323327

theorem part1 (T : Diag →ₗ[ℂ] Diag) :
    (∀ a v, T (act a v) = act a (T v)) ↔ ∃ b, ∀ v, T v = act b v := by
  constructor
  · intro h
    refine ⟨T 1, fun v => ?_⟩
    have h1 := h v 1
    simp only [act, mul_one] at h1 ⊢
    rw [h1, mul_comm]
  · rintro ⟨b, hb⟩ a v
    simp only [act] at hb ⊢
    rw [hb, hb, mul_left_comm]

theorem part2 : Superfactor (id : ℂ → ℂ) := by
  intro z
  constructor
  · intro _
    exact ⟨z, (Algebra.algebraMap_self_apply z).symm⟩
  · rintro _ a
    simp only [id]
    constructor
    · ring
    · ring

theorem part3 : Superfactor (Prod.swap : Diag → Diag) := by
  intro z
  obtain ⟨z1, z2⟩ := z
  constructor
  · intro h
    have h1 := (h (1, 0)).2
    have e : (z1 - z2) * 1 = 0 * (z1 - z2) := congrArg Prod.fst h1
    have hz : z1 = z2 := by linear_combination e
    refine ⟨z1, ?_⟩
    subst hz
    exact rfl
  · rintro ⟨c, hc⟩ a
    have hc' : ((z1, z2) : Diag) = ((c, c) : Diag) := hc
    obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
    rw [h1, h2]
    have h0 : ((c, c) : Diag) - Prod.swap (c, c) = 0 := by simp
    refine ⟨mul_comm _ _, ?_⟩
    rw [h0, zero_mul, mul_zero]

theorem part4 (D : Type) [Ring D] [Algebra ℂ D] (L : Diag →ₐ[ℂ] D) (R : ℂ →ₐ[ℂ] D)
    (hL : Function.Injective L)
    (hR : ∀ t : D, (∀ c, t * R c = R c * t) → ∃ b, L b = t) :
    ¬ ∃ P : D, P * P = 1 ∧ ∀ a, P * L a = L a.swap * P := by
  rintro ⟨P, hPP, hPa⟩
  have hRc : ∀ c, R c = algebraMap ℂ D c := fun c => R.commutes c
  obtain ⟨b, rfl⟩ := hR P (fun c => by rw [hRc]; exact (Algebra.commutes c P).symm)
  have h1 := hPa (1, 0)
  rw [← map_mul, ← map_mul] at h1
  have h2 := hL h1
  have e : b.1 * 1 = 0 * b.1 := congrArg Prod.fst h2
  have hb1 : b.1 = 0 := by linear_combination e
  rw [← map_mul, ← map_one L] at hPP
  have h3 : b.1 * b.1 = 1 := congrArg Prod.fst (hL hPP)
  rw [hb1, mul_zero] at h3
  exact zero_ne_one h3

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_323327.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, fun D _ _ L R hL hR => Sol.part4 D L R hL hR⟩
