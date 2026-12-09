import OMAStatements.S_mo_209515

namespace ConferenceMatrixProof

open OMA.S_mo_209515
open scoped BigOperators

private theorem gram_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    C * C.transpose = ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ) ↔
      ∀ i j : Fin n, (∑ k, C i k * C j k) = ((n : ℤ) - 1) * (if i = j then 1 else 0) := by
  rw [← Matrix.ext_iff] <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]

private theorem sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem conference_even (n : ℕ) (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℤ)
    (hC : IsConferenceMatrix C) : Even n := by
  rcases hC with ⟨hdiag, hoff, hgram⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  have hdot : (∑ k, C i k * C j k) = 0 := by
    simpa only [if_neg hij, mul_zero] using (gram_iff C).mp hgram i j
  have hmod : (∑ k, ((C i k * C j k : ℤ) : ZMod 2)) = 0 := by
    simpa only [Int.cast_sum, Int.cast_zero] using
      congrArg (fun x : ℤ => (x : ZMod 2)) hdot
  have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  have hterm (k : Fin n) :
      ((C i k * C j k : ℤ) : ZMod 2) +
        (if k = i then 1 else 0) + (if k = j then 1 else 0) = 1 := by
    by_cases hki : k = i
    · subst k
      simp only [hdiag, zero_mul, Int.cast_zero, if_pos rfl, if_neg hij, if_true,
        zero_add, add_zero]
    · by_cases hkj : k = j
      · subst k
        simp only [hdiag, mul_zero, Int.cast_zero, if_neg hki, if_pos rfl, if_true, zero_add]
      · rcases sign_mul (hoff i k (Ne.symm hki)) (hoff j k (Ne.symm hkj)) with h | h <;>
          simp only [h, Int.cast_one, hneg, if_neg hki, if_neg hkj, add_zero]
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  apply ZMod.natCast_eq_zero_iff_even.mp
  calc
    (n : ZMod 2) = ∑ _k : Fin n, (1 : ZMod 2) := by rw [Fin.sum_const, nsmul_one]
    _ = ∑ k, (((C i k * C j k : ℤ) : ZMod 2) +
        (if k = i then 1 else 0) + (if k = j then 1 else 0)) :=
      Finset.sum_congr rfl fun k _ => (hterm k).symm
    _ = 0 := by
      simp only [Finset.sum_add_distrib, hmod, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, zero_add, htwo]

private theorem signed_perm_conference (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hC : IsConferenceMatrix C)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsConferenceMatrix (Matrix.of fun i j => s i * s j * C (σ i) (σ j)) := by
  rcases hC with ⟨hdiag, hoff, hgram⟩
  have hsquare (k : Fin n) : s k * s k = 1 := by
    rcases hs k with hk | hk <;> rw [hk] <;> decide
  refine ⟨?_, ?_, (gram_iff _).mpr ?_⟩
  · intro i
    simp only [Matrix.of_apply, hdiag, mul_zero]
  · intro i j hij
    have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    exact sign_mul (sign_mul (hs i) (hs j)) (hoff (σ i) (σ j) hσ)
  · intro i j
    simp only [Matrix.of_apply]
    calc
      (∑ k, (s i * s k * C (σ i) (σ k)) * (s j * s k * C (σ j) (σ k))) =
          ∑ k, (s i * s j) * ((s k * s k) * (C (σ i) (σ k) * C (σ j) (σ k))) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (s i * s j) * (∑ k, C (σ i) (σ k) * C (σ j) (σ k)) := by
        rw [Finset.mul_sum]
        simp only [hsquare, one_mul]
      _ = (s i * s j) * (∑ k, C (σ i) k * C (σ j) k) :=
        congrArg (fun x : ℤ => (s i * s j) * x)
          (Equiv.sum_comp σ (fun k => C (σ i) k * C (σ j) k))
      _ = ((n : ℤ) - 1) * (if i = j then 1 else 0) := by
        rw [(gram_iff C).mp hgram (σ i) (σ j)]
        by_cases hij : i = j
        · subst j
          simp only [if_pos rfl, hsquare, one_mul]
        · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
          simp only [if_neg hij, if_neg hσ, mul_zero]

private theorem conference_two : ∃ C : Matrix (Fin 2) (Fin 2) ℤ, IsConferenceMatrix C := by
  refine ⟨!![0, 1; 1, 0], ?_⟩
  refine ⟨?_, ?_, (gram_iff _).mpr ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    simp only [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> decide

private theorem conference_four : ∃ C : Matrix (Fin 4) (Fin 4) ℤ, IsConferenceMatrix C := by
  refine ⟨!![0, 1, 1, 1;
            -1, 0, 1, -1;
            -1, -1, 0, 1;
            -1, 1, -1, 0], ?_⟩
  refine ⟨?_, ?_, (gram_iff _).mpr ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> decide

private theorem conference_six : ∃ C : Matrix (Fin 6) (Fin 6) ℤ, IsConferenceMatrix C := by
  refine ⟨!![0, 1, 1, 1, 1, 1;
             1, 0, 1, -1, -1, 1;
             1, 1, 0, 1, -1, -1;
             1, -1, 1, 0, 1, -1;
             1, -1, -1, 1, 0, 1;
             1, 1, -1, -1, 1, 0], ?_⟩
  refine ⟨?_, ?_, (gram_iff _).mpr ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    simp only [Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> decide

theorem main_proof :
    (∀ n : ℕ, 2 ≤ n → ∀ C : Matrix (Fin n) (Fin n) ℤ, IsConferenceMatrix C → Even n) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ) (σ : Equiv.Perm (Fin n)),
      IsConferenceMatrix C →
      (∀ i, s i = 1 ∨ s i = -1) →
      IsConferenceMatrix (Matrix.of fun i j => s i * s j * C (σ i) (σ j))) ∧
    (∃ C : Matrix (Fin 2) (Fin 2) ℤ, IsConferenceMatrix C) ∧
    (∃ C : Matrix (Fin 4) (Fin 4) ℤ, IsConferenceMatrix C) ∧
    (∃ C : Matrix (Fin 6) (Fin 6) ℤ, IsConferenceMatrix C) := by
  exact ⟨conference_even, signed_perm_conference, conference_two, conference_four, conference_six⟩

end ConferenceMatrixProof

theorem OMA.solution : type_of% @OMA.S_mo_209515.main := ConferenceMatrixProof.main_proof
