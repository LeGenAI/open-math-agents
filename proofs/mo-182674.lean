import OMAStatements.S_mo_182674

namespace Gon257Proof

open Polynomial

instance fact257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

theorem main_proof : ∀ ζ : ℂ, IsPrimitiveRoot ζ 257 →
    IsCyclic ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ})) ∧
    Nat.card ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ}))
      = 256 := by
  intro ζ hζ
  have halg : IsAlgebraic ℚ ζ :=
    ((hζ.isIntegral (by norm_num)).tower_top (A := ℚ)).isAlgebraic
  have : IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  let e := IsCyclotomicExtension.autEquivPow (IntermediateField.adjoin ℚ {ζ})
    (cyclotomic.irreducible_rat (n := 257) (by norm_num))
  refine ⟨isCyclic_of_surjective (e.symm : (ZMod 257)ˣ →* _) e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]

end Gon257Proof

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := Gon257Proof.main_proof
