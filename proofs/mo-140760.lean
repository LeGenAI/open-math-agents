import OMAStatements.S_mo_140760

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_140760.main :=
  fun _α _ s => ⟨s.toSignedMeasure_toJordanDecomposition,
    s.toJordanDecomposition.mutuallySingular⟩
