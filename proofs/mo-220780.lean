import OMAStatements.S_mo_220780

namespace LimitsOfProductsAndEqualizersProof

open OMA.S_mo_220780
open CategoryTheory Limits

theorem main_proof :
    ∀ (D : Type 1) [Category.{0} D], HasProducts.{0} D → HasEqualizers D → HasLimits D := by
  intro D inst hP hE
  exact @CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products D inst hP hE

end LimitsOfProductsAndEqualizersProof

theorem OMA.solution : type_of% @OMA.S_mo_220780.main := LimitsOfProductsAndEqualizersProof.main_proof
