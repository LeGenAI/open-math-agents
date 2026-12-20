import OMAStatements.S_mo_132441

namespace Sol

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  intro E _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩
