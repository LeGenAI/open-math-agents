import OMAStatements.S_mo_140448

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_140448.main :=
  fun _p hp => Polynomial.finite_setOfPred_isRoot hp
