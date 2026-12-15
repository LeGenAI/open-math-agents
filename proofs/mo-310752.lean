import OMAStatements.S_mo_310752

namespace MonadColimitsProof

open OMA.S_mo_310752
open CategoryTheory CategoryTheory.Limits

theorem main_proof :
    ∀ (C : Type) [Category.{0} C] (J : Type) [Category.{0} J]
      [HasColimitsOfShape J C] (T : Monad C) [PreservesColimitsOfShape J (T : C ⥤ C)],
      HasColimitsOfShape J (Monad.Algebra T) ∧
        PreservesColimitsOfShape J (Monad.forget T) := by
  intro C _ J _ _ T _
  letI : CreatesColimitsOfShape J (Monad.forget T) :=
    CategoryTheory.Monad.forgetCreatesColimitsOfShape (J := J) (T := T)
  constructor
  · exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Monad.forget T)
  · exact preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (Monad.forget T)

end MonadColimitsProof

theorem OMA.solution : type_of% @OMA.S_mo_310752.main := MonadColimitsProof.main_proof
