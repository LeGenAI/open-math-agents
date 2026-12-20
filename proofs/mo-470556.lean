import OMAStatements.S_mo_470556
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Sol

theorem no_matrix :
    ¬ ∃ a b c d : ℤ, a*d-b*c = 1 ∧ a = d ∧ 9*b = -19*c-6*d := by
  rintro ⟨a, b, c, d, h1, h2, h3⟩
  have h4 : (3*a+c)^2 + 18*c^2 = 9 := by
    linear_combination 9*h1 + c*h3 + (9*a + 6*c)*h2
  have h5 : c * c ≤ 0 := by nlinarith [sq_nonneg (3*a+c)]
  have hc : c = 0 := mul_self_eq_zero.mp (le_antisymm h5 (mul_self_nonneg c))
  subst hc
  have h6 : d * d = 1 := by linear_combination h1 - d*h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h6 with hd | hd
  · subst hd
    omega
  · subst hd
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_470556.main := by
  refine ⟨Sol.no_matrix, ?_⟩
  intro C _ J _ _ X
  refine ⟨?_, ⟨CategoryTheory.Equivalence.refl⟩, ⟨CategoryTheory.Equivalence.refl⟩⟩
  intro U
  show (X.scalar U).comp (starRingEnd ℂ) Complex.I = -(X.scalar U Complex.I)
  rw [RingHom.comp_apply, Complex.conj_I, map_neg]
