import OMAStatements.S_mo_137193

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_137193.main :=
  fun _f hf _n => hf.contDiff
