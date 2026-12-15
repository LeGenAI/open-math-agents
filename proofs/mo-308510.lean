import OMAStatements.S_mo_308510

namespace FreydThinProof

open OMA.S_mo_308510
open CategoryTheory CategoryTheory.Limits

theorem small_products (C : Type) [SmallCategory C] [HasLimitsOfSize.{0, 0} C] :
    HasProducts.{0} C :=
  fun J => HasLimitsOfSize.has_limits_of_shape (C := C) (Discrete J)

theorem main_proof :
    ∀ (C : Type) [SmallCategory C] [HasLimitsOfSize.{0, 0} C],
      ∀ (X Y : C), Subsingleton (X ⟶ Y) := by
  intro C _ _
  letI : HasProducts.{0} C := small_products C
  exact (inferInstance : Quiver.IsThin C)

end FreydThinProof

theorem OMA.solution : type_of% @OMA.S_mo_308510.main := FreydThinProof.main_proof
