import OMAStatements.S_mo_145481

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_145481.main :=
  fun _f _U hb hne hd => Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
