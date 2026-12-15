import OMAStatements.S_mo_393881

namespace RationalHypersurfaceProof

open OMA.S_mo_393881

lemma eval_even_sum_eq_zero_iff {σ : Type} {l m : ℕ}
    (f : Fin l → MvPolynomial σ ℚ) (hm : 0 < m) (a : σ → ℚ) :
    MvPolynomial.eval a (∑ i, (f i) ^ (2 * m)) = 0 ↔
      ∀ i, MvPolynomial.eval a (f i) = 0 := by
  have he : 2 * m ≠ 0 := by omega
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin l)),
      0 ≤ (MvPolynomial.eval a (f i)) ^ (2 * m) :=
    fun i _ => (even_two_mul m).pow_nonneg (MvPolynomial.eval a (f i))
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h i
    exact (pow_eq_zero_iff he).mp (h i (Finset.mem_univ i))
  · intro h i _
    exact (pow_eq_zero_iff he).mpr (h i)

lemma even_sum_ne_zero {σ : Type} {l m : ℕ}
    (f : Fin l → MvPolynomial σ ℚ) (hf : ∃ i, f i ≠ 0) (hm : 0 < m) :
    (∑ i, (f i) ^ (2 * m)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hf
  intro h
  apply hi
  apply MvPolynomial.funext
  intro a
  rw [RingHom.map_zero]
  refine (eval_even_sum_eq_zero_iff f hm a).mp ?_ i
  rw [h, RingHom.map_zero]

lemma even_sum_homogeneous {σ : Type} {l D : ℕ}
    (f : Fin l → MvPolynomial σ ℚ) (hf : ∀ i, (f i).IsHomogeneous D) (m : ℕ) :
    (∑ i, (f i) ^ (2 * m)).IsHomogeneous (2 * m * D) := by
  rw [Nat.mul_comm (2 * m) D]
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact (hf i).pow (2 * m)

theorem main_proof :
    ∀ (n l D : ℕ), 0 < D →
      ∀ (f : Fin l → MvPolynomial (Fin (n + 1)) ℚ),
        (∀ i, (f i).IsHomogeneous D) →
        (∃ i, f i ≠ 0) →
        ∀ m : ℕ, 0 < m →
          ∃ F : MvPolynomial (Fin (n + 1)) ℚ,
            F ≠ 0 ∧
            F.IsHomogeneous (2 * m * D) ∧
            (∀ a : Fin (n + 1) → ℚ,
              (a ≠ 0 ∧ MvPolynomial.eval a F = 0) ↔ a ∈ rationalZeroLocus f) := by
  intro n l D _ f hf hne m hm
  refine ⟨∑ i, (f i) ^ (2 * m), even_sum_ne_zero f hne hm,
    even_sum_homogeneous f hf m, ?_⟩
  intro a
  exact and_congr Iff.rfl (eval_even_sum_eq_zero_iff f hm a)

end RationalHypersurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_393881.main := RationalHypersurfaceProof.main_proof
