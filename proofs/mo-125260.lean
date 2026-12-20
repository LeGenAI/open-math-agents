import OMAStatements.S_mo_125260

namespace Sol

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_125260.main := by
  intro R M _ _ _ x f h
  exact Module.involutive_reflection h
