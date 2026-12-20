import OMAStatements.S_mo_137536

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_137536.main :=
  fun _G _ g => CommGroup.mem_torsion g
