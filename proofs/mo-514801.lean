import OMAStatements.S_mo_514801
import Mathlib

namespace Sol

open OMA.S_mo_514801

/-- On every ray the boundary coefficient is `1`. -/
theorem bnd (F : V → V → Prop) (p : V) (h : ray F p) : (-1 : ℤ) + boundary F p = 0 := by
  unfold boundary
  split_ifs <;> norm_num

theorem inside_ef (p : V) : inside e f p :=
  ⟨p.1, p.2, by simp only [e, f]; omega, by simp only [e, f]; omega⟩

theorem inside_ed_iff (p : V) : inside e d p ↔ p.2 ≤ p.1 := by
  constructor
  · rintro ⟨i, j, h1, h2⟩
    simp only [e, d] at h1 h2
    omega
  · intro h
    exact ⟨p.1 - p.2, p.2, by simp only [e, d]; omega, by simp only [e, d]; omega⟩

theorem inside_df_iff (p : V) : inside d f p ↔ p.1 ≤ p.2 := by
  constructor
  · rintro ⟨i, j, h1, h2⟩
    simp only [d, f] at h1 h2
    omega
  · intro h
    exact ⟨p.1, p.2 - p.1, by simp only [d, f]; omega, by simp only [d, f]; omega⟩

theorem H_ed (p : V) : max p.1 p.2 = 1 * p.1 + 0 * p.2 ↔ inside e d p := by
  rw [inside_ed_iff, one_mul, zero_mul, add_zero, max_eq_left_iff]

theorem H_df (p : V) : max p.1 p.2 = 0 * p.1 + 1 * p.2 ↔ inside d f p := by
  rw [inside_df_iff, zero_mul, one_mul, zero_add, max_eq_right_iff]

theorem le_ed (p : V) : 1 * p.1 + 0 * p.2 ≤ max p.1 p.2 := by
  rw [one_mul, zero_mul, add_zero]
  exact le_max_left _ _

theorem le_df (p : V) : 0 * p.1 + 1 * p.2 ≤ max p.1 p.2 := by
  rw [zero_mul, one_mul, zero_add]
  exact le_max_right _ _

theorem model_orig : model original := by
  unfold model
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨e, f, ⟨rfl, rfl⟩, inside_ef p⟩
  · rintro a b ⟨rfl, rfl⟩
    simp [e, f]
  · refine ⟨fun _ => 0, ?_⟩
    rintro a b ⟨rfl, rfl⟩
    exact ⟨0, 0, fun p => ⟨by simp, fun _ => inside_ef p, fun _ => by simp⟩⟩
  · intro p hp
    exact bnd _ p hp

theorem model_blow : model blowup := by
  unfold model
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    by_cases h : p.2 ≤ p.1
    · exact ⟨e, d, Or.inl ⟨rfl, rfl⟩, (inside_ed_iff p).mpr h⟩
    · exact ⟨d, f, Or.inr ⟨rfl, rfl⟩, (inside_df_iff p).mpr (by omega)⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [e, d]
    · simp [d, f]
  · refine ⟨fun p => max p.1 p.2, ?_⟩
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, 0, fun p => ⟨le_ed p, H_ed p⟩⟩
    · exact ⟨0, 1, fun p => ⟨le_df p, H_df p⟩⟩
  · intro p hp
    exact bnd _ p hp

theorem ray_blow_d : ray blowup d :=
  ⟨e, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩

theorem not_ray_orig : ¬ ray original d := by
  rintro ⟨q, ⟨_, h⟩ | ⟨h, _⟩⟩
  · simp [d, f] at h
  · simp [d, e] at h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_514801.main := by
  refine ⟨Sol.model_orig, Sol.model_blow, ?_, Sol.ray_blow_d, Sol.not_ray_orig⟩
  intro p h1 h2
  rw [Sol.inside_ed_iff] at h1
  rw [Sol.inside_df_iff] at h2
  omega
