import OMAStatements.S_mo_126788

namespace Sol

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_126788.main := by
  intro E F _ _ _ _ _ ι g h
  exact banach_steinhaus h
