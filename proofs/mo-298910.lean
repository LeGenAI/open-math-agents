import OMAStatements.S_mo_298910

namespace SparsePolynomialProof

open OMA.S_mo_298910

private theorem nonzero_eq_one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hne : a.val ≠ 0 := (ZMod.val_ne_zero a).2 ha
  exact (ZMod.val_eq_one (n := 2) (by decide) a).1 (by omega)

private theorem eval_one_eq_card_support (f : Polynomial (ZMod 2)) :
    f.eval 1 = (f.support.card : ZMod 2) := by
  have hcoeff : ∀ n ∈ f.support, f.coeff n = (1 : ZMod 2) := by
    intro n hn
    exact nonzero_eq_one (f.coeff n) (Polynomial.mem_support_iff.mp hn)
  calc
    f.eval 1 = f.support.sum f.coeff := by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one]
    _ = f.support.card • (1 : ZMod 2) := Finset.sum_eq_card_nsmul hcoeff
    _ = (f.support.card : ZMod 2) := nsmul_one _

private theorem common_root_iff_not_coprime (f g : Polynomial (ZMod 2)) :
    (∃ α : AlgebraicClosure (ZMod 2), Polynomial.aeval α f = 0 ∧ Polynomial.aeval α g = 0) ↔
      ¬ IsCoprime f g := by
  classical
  have hcoprime : IsCoprime f g ↔
      ∀ α : AlgebraicClosure (ZMod 2), Polynomial.aeval α f ≠ 0 ∨ Polynomial.aeval α g ≠ 0 :=
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
      (ZMod 2) (AlgebraicClosure (ZMod 2)) f g
  constructor
  · rintro ⟨α, hf, hg⟩ hc
    rcases hcoprime.mp hc α with h | h
    · exact h hf
    · exact h hg
  · intro hc
    by_contra hroot
    refine hc (hcoprime.mpr ?_)
    intro α
    by_cases hf : Polynomial.aeval α f = 0
    · exact Or.inr (fun hg => hroot ⟨α, hf, hg⟩)
    · exact Or.inl hf

theorem main_proof :
    (∀ f : Polynomial (ZMod 2), f.eval 0 = 0 ↔ f.coeff 0 = 0) ∧
    (∀ f : Polynomial (ZMod 2), f.eval 1 = 0 ↔ Even f.support.card) ∧
    (∀ f g : Polynomial (ZMod 2),
      (∃ α : AlgebraicClosure (ZMod 2), Polynomial.aeval α f = 0 ∧ Polynomial.aeval α g = 0) ↔
        ¬ IsCoprime f g) := by
  refine ⟨?_, ?_, common_root_iff_not_coprime⟩
  · intro f
    rw [Polynomial.coeff_zero_eq_eval_zero f]
  · intro f
    rw [eval_one_eq_card_support f]
    exact ZMod.natCast_eq_zero_iff_even

end SparsePolynomialProof

theorem OMA.solution : type_of% @OMA.S_mo_298910.main := SparsePolynomialProof.main_proof
