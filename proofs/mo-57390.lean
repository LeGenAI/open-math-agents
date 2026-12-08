import OMAStatements.S_mo_57390

namespace ReducedFibreProof

open scoped KaehlerDifferential

theorem main_proof :
    ∀ (k A B : Type*) [Field k] [PerfectField k]
    [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [Module.Flat A B] [Module.Finite A B],
    Subsingleton Ω[B⁄A] →
    ∀ (m : Ideal A), m.IsMaximal →
      IsReduced (B ⧸ Ideal.map (algebraMap A B) m) := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ hΩ m hm
  have : Algebra.FormallyUnramified A B := ⟨hΩ⟩
  have : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  exact Algebra.FormallyUnramified.isReduced_of_field (A ⧸ m)
    (B ⧸ Ideal.map (algebraMap A B) m)

end ReducedFibreProof

theorem OMA.solution : type_of% @OMA.S_mo_57390.main := ReducedFibreProof.main_proof
