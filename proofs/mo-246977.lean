import OMAStatements.S_mo_246977
import Mathlib

namespace Sol

theorem isMultiplicative_mul (R : Type) [CommSemiring R] (f g : ArithmeticFunction R)
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f * g).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.mul hf hg

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_246977.main := by
  intro R _ f g hf hg
  exact Sol.isMultiplicative_mul R f g hf hg
