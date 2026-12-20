import OMAStatements.S_mo_278709
import Mathlib

namespace Sol

theorem ideal_eq_span {A : Type} [CommRing A] (I : Ideal A) (e : A) (he : e ∈ I)
    (hn : ∃ n : ℕ, I ^ n = ⊥) (hle : I ≤ Ideal.span {e} ⊔ I * I) :
    I = Ideal.span {e} := by
  obtain ⟨n, hn⟩ := hn
  have key : ∀ k : ℕ, I ≤ Ideal.span {e} ⊔ I ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact le_sup_of_le_right le_top
    | succ k ih =>
      calc I ≤ Ideal.span {e} ⊔ I * I := hle
        _ ≤ Ideal.span {e} ⊔ I * (Ideal.span {e} ⊔ I ^ k) :=
          sup_le_sup_left (Ideal.mul_mono_right ih) _
        _ = Ideal.span {e} ⊔ (I * Ideal.span {e} ⊔ I * I ^ k) := by rw [Ideal.mul_sup]
        _ ≤ Ideal.span {e} ⊔ I ^ (k + 1) := by
          rw [← pow_succ']
          exact sup_le le_sup_left (sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right)
  apply le_antisymm
  · have h := key n
    rwa [hn, sup_bot_eq] at h
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact he

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  intro A B _ _ φ I e hn hI hsurj he2 hφe hle
  have heI : e ∈ I := (hI e).2 (by simp [hφe])
  have hIe : I = Ideal.span {e} := Sol.ideal_eq_span I e heI hn hle
  refine ⟨hIe, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have haI : a ∈ I := (hI a).2 (by simp [ha])
    rw [hIe, Ideal.mem_span_singleton'] at haI
    obtain ⟨r, rfl⟩ := haI
    have hrI : r ∈ I := by
      refine (hI r).2 ?_
      have h2 := congrArg TrivSqZeroExt.snd ha
      rw [map_mul, hφe, DualNumber.snd_mul] at h2
      simpa using h2
    rw [hIe, Ideal.mem_span_singleton'] at hrI
    obtain ⟨s, rfl⟩ := hrI
    rw [mul_assoc, he2, mul_zero]
  · intro z
    obtain ⟨x0, hx0⟩ := hsurj (TrivSqZeroExt.fst z)
    obtain ⟨x1, hx1⟩ := hsurj (TrivSqZeroExt.snd z - TrivSqZeroExt.snd (φ x0))
    refine ⟨x0 + x1 * e, ?_⟩
    rw [map_add, map_mul, hφe]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero,
        add_zero, hx0]
    · rw [TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps,
        hx1]
      ring
