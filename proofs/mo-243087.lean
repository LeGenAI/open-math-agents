import OMAStatements.S_mo_243087

namespace UnitaryTraceProof

open OMA.S_mo_243087

lemma form_add {n : ℕ} (A A' C : Matrix (Fin n) (Fin n) ℂ) :
    B (A + A') C = B A C + B A' C := by
  unfold B
  rw [Matrix.add_mul, Matrix.trace_add, neg_add, Complex.add_re]

lemma form_smul {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) :
    B ((r : ℂ) • A) C = r * B A C := by
  unfold B
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_neg, Complex.re_ofReal_mul]

lemma form_symm {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) :
    B A C = B C A := by
  unfold B
  rw [Matrix.trace_mul_comm A C]

lemma re_mul_star (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma form_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.conjTranspose = -A) :
    B A A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  have ht : -(A * A).trace = (A * A.conjTranspose).trace := by
    rw [hA, Matrix.mul_neg, Matrix.trace_neg]
  unfold B
  rw [ht]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_mul_star]

lemma term_zero {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : (∑ i, f i) = 0) (i : Fin n) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := f)
    (fun k _ => hf k)).mp hs i (Finset.mem_univ i)

lemma form_positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.conjTranspose = -A) :
    0 ≤ B A A ∧ (B A A = 0 ↔ A = 0) := by
  rw [form_self A hA]
  have hrow (i : Fin n) : 0 ≤ ∑ j, Complex.normSq (A i j) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)
  refine ⟨Finset.sum_nonneg (fun i _ => hrow i), ?_, ?_⟩
  · intro hs
    apply Matrix.ext
    intro i j
    have hi := term_zero (fun k => ∑ l, Complex.normSq (A k l)) hrow hs i
    rw [Matrix.zero_apply]
    exact Complex.normSq_eq_zero.mp (term_zero (fun k => Complex.normSq (A i k))
      (fun k => Complex.normSq_nonneg (A i k)) hi j)
  · intro hz
    rw [hz]
    simp only [Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero]

lemma form_invariant {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (A C : Matrix (Fin n) (Fin n) ℂ) :
    B (U * A * U.conjTranspose) (U * C * U.conjTranspose) = B A C := by
  have hu : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have cancel (X : Matrix (Fin n) (Fin n) ℂ) : U.conjTranspose * (U * X) = X := by
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  unfold B
  rw [Matrix.mul_assoc (U * A) U.conjTranspose, ← Matrix.mul_assoc U.conjTranspose,
    cancel C, ← Matrix.mul_assoc (U * A), Matrix.trace_mul_cycle, cancel A]

theorem main_proof :
    ∀ n : ℕ,
      (∀ (A A' C : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
          B (A + A') C = B A C + B A' C ∧ B ((r : ℂ) • A) C = r * B A C) ∧
      (∀ A C : Matrix (Fin n) (Fin n) ℂ, B A C = B C A) ∧
      (∀ A ∈ su n, 0 ≤ B A A ∧ (B A A = 0 ↔ A = 0)) ∧
      (∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ A C : Matrix (Fin n) (Fin n) ℂ,
          B (U * A * U.conjTranspose) (U * C * U.conjTranspose) = B A C) := by
  intro n
  refine ⟨?_, form_symm, ?_, form_invariant⟩
  · intro A A' C r
    exact ⟨form_add A A' C, form_smul A C r⟩
  · intro A hA
    exact form_positive A hA.1

end UnitaryTraceProof

theorem OMA.solution : type_of% @OMA.S_mo_243087.main := UnitaryTraceProof.main_proof
