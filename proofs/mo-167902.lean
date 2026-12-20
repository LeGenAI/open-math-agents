import OMAStatements.S_mo_167902
import Mathlib

namespace Sol

theorem mem_iInf_ideal (R : Type) [CommRing R] (ι : Type) (p : ι → Ideal R) (x : R) :
    x ∈ ⨅ i, p i ↔ ∀ i, x ∈ p i :=
  Submodule.mem_iInf p

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_167902.main := by
  intro R _ ι p x
  exact Sol.mem_iInf_ideal R ι p x
