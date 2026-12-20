import OMAStatements.S_mo_195001
import Mathlib

namespace Sol
open OMA.S_mo_195001

theorem cont_eq : ∀ n : ℕ, continuant n = (n : ℤ) + 1
  | 0 => by norm_num [continuant]
  | 1 => by norm_num [continuant]
  | n + 2 => by
    have h : continuant (n + 2) = 2 * continuant (n + 1) - continuant n := rfl
    rw [h, cont_eq (n + 1), cont_eq n]
    push_cast
    ring

theorem wind_neg {T : Type} [AddCommGroup T] (k : ℕ) (t : T) :
    wind k (-t) = (-(wind k t).1, -(wind k t).2) := by
  simp only [wind, Prod.mk.injEq]
  constructor
  · rw [neg_add]
  · rw [← neg_add, smul_neg, neg_add]

theorem wind_inj {T : Type} [AddCommGroup T] (k : ℕ) (s t : T) (h : wind k s = wind k t) :
    s = t := by
  simp only [wind, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact add_left_cancel h2

theorem part1 {T : Type} [AddCommGroup T] (k : ℕ) (s t : T) :
    same (wind k s) (wind k t) ↔ s = t ∨ s = -t := by
  unfold same
  constructor
  · rintro (h | h)
    · exact Or.inl (wind_inj k s t h)
    · rw [← wind_neg] at h
      exact Or.inr (wind_inj k s (-t) h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (wind_neg k t)

theorem part2 {T : Type} [AddCommGroup T] (k : ℕ) (t : T) :
    wind k t = (-(wind k t).1, -(wind k t).2) ↔ t + t = 0 := by
  simp only [wind, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (t + t) + (t + t) = 0 := eq_neg_iff_add_eq_zero.mp h1
    have h4 : (k • (t + t) + t) + (k • (t + t) + t) = 0 := eq_neg_iff_add_eq_zero.mp h2
    have h5 : k • (t + t) + k • (t + t) = 0 := by rw [← smul_add, h3, smul_zero]
    rw [add_add_add_comm, h5, zero_add] at h4
    exact h4
  · intro h
    refine ⟨by rw [h, neg_zero], ?_⟩
    rw [h, smul_zero, zero_add]
    exact eq_neg_iff_add_eq_zero.mpr h

theorem part3 {T : Type} [AddCommGroup T] (k : ℕ) (H : T → Prop) (hH : ∀ t, H t ∨ H (-t))
    (p : T × T) : (∃ t, H t ∧ same p (wind k t)) ↔ ∃ t, p = wind k t := by
  unfold same
  constructor
  · rintro ⟨t, _, hp | hp⟩
    · exact ⟨t, hp⟩
    · exact ⟨-t, hp.trans (wind_neg k t).symm⟩
  · rintro ⟨t, rfl⟩
    rcases hH t with h | h
    · exact ⟨t, h, Or.inl rfl⟩
    · refine ⟨-t, h, Or.inr ?_⟩
      have e := wind_neg k (-t)
      rw [neg_neg] at e
      exact e

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k hk
  have hc := Sol.cont_eq (2 * k)
  push_cast at hc
  refine ⟨?_, ?_, ?_⟩
  · intro T _
    exact ⟨Sol.part1 k, Sol.part2 k, Sol.part3 k⟩
  · omega
  · omega
