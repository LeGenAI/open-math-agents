import OMAStatements.S_mo_109636

namespace Sol

theorem strictMono_le_self (f : Ordinal → Ordinal) (hf : StrictMono f) (a : Ordinal) :
    a ≤ f a :=
  hf.le_apply

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_109636.main :=
  fun f hf a => Sol.strictMono_le_self f hf a
