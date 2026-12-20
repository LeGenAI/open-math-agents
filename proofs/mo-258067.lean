import OMAStatements.S_mo_258067
import Mathlib

namespace Sol

theorem target_eq_univ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E)
    (hv : ‖v‖ = 1) : (stereographic hv).target = Set.univ :=
  stereographic_target hv

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_258067.main := by
  intro E _ _ v hv
  exact Sol.target_eq_univ E v hv
