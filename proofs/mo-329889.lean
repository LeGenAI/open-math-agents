import OMAStatements.S_mo_329889

namespace ConservativeAdjointProof

open OMA.S_mo_329889
open CategoryTheory

theorem counit_app_isIso {C D : Type} [SmallCategory C] [SmallCategory D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.ReflectsIsomorphisms]
    (hUnit : ∀ M : C, IsIso (adj.unit.app M)) (Y : D) :
    IsIso (adj.counit.app Y) := by
  haveI : IsIso (adj.unit.app (G.obj Y)) := hUnit (G.obj Y)
  haveI : IsIso (G.map (adj.counit.app Y)) :=
    isIso_of_hom_comp_eq_id _ (adj.right_triangle_components Y)
  exact isIso_of_reflects_iso (adj.counit.app Y) G

theorem main_proof :
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G),
      G.ReflectsIsomorphisms → (G.IsEquivalence ↔ ∀ M : C, IsIso (adj.unit.app M)) := by
  intro C D _ _ F G adj hReflect
  constructor
  · intro hEquiv M
    exact adj.isIso_unit_app_of_iso (G.objObjPreimageIso M).symm
  · intro hUnit
    haveI : ∀ Y : D, IsIso (adj.counit.app Y) := counit_app_isIso adj hUnit
    exact adj.toEquivalence.isEquivalence_inverse

end ConservativeAdjointProof

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := ConservativeAdjointProof.main_proof
