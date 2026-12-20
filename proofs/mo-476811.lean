import OMAStatements.S_mo_476811
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin

open Polynomial

namespace Sol

theorem exists_coeffs (n : ℕ) (R : Type) [CommRing R] (a : Fin n → R) :
    ∃ f : R[X], ∀ i : Fin n, f.coeff i.val = a i := by
  refine ⟨∑ j : Fin n, monomial j.val (a j), fun i => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Fin.val_inj]
  simp

theorem dvd_iff_coeffs (n : ℕ) (R : Type) [CommRing R] (f g : R[X]) :
    (X : R[X]) ^ n ∣ f - g ↔ ∀ i : Fin n, f.coeff i.val = g.coeff i.val := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i
    have := h i.val i.isLt
    rw [coeff_sub] at this
    exact sub_eq_zero.mp this
  · intro h d hd
    rw [coeff_sub]
    exact sub_eq_zero.mpr (h ⟨d, hd⟩)

theorem not_dvd_X (n : ℕ) (hn : 2 ≤ n) (k : Type) [Field k] :
    ¬ (X : k[X]) ^ n ∣ X := by
  rw [X_pow_dvd_iff]
  intro h
  have := h 1 (by omega)
  rw [coeff_X_one] at this
  exact one_ne_zero this

theorem fiber_eq (n : ℕ) (hn : 2 ≤ n) (k : Type) [Field k] (s t : k)
    (h : ∀ f : k[X][X], OMA.S_mo_476811.inFiber n s f ↔ OMA.S_mo_476811.inFiber n t f) :
    s = t := by
  have hs : OMA.S_mo_476811.inFiber n s (C (X - C s)) := by
    unfold OMA.S_mo_476811.inFiber
    rw [map_C, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self, C_0]
    exact dvd_zero _
  have h1 := (h (C (X - C s))).mp hs
  unfold OMA.S_mo_476811.inFiber at h1
  rw [map_C, coe_evalRingHom, eval_sub, eval_X, eval_C, X_pow_dvd_iff] at h1
  have h2 := h1 0 (by omega)
  rw [coeff_C_zero] at h2
  exact (sub_eq_zero.mp h2).symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  intro n hn
  refine ⟨fun R _ => ⟨Sol.exists_coeffs n R, Sol.dvd_iff_coeffs n R⟩, fun k _ => ?_⟩
  refine ⟨Sol.not_dvd_X n hn k, dvd_refl _, ?_, Sol.fiber_eq n hn k⟩
  intro t a b
  have hn0 : n ≠ 0 := by omega
  rw [sub_eq_zero, pow_eq_zero_iff hn0]
