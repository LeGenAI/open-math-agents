import OMAStatements.S_mo_313748

namespace ArrowCoreProof

open OMA.S_mo_313748
open CategoryTheory

section

variable {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)

lemma liftObject [F.core.EssSurj] (Y : D) :
    ∃ X : C, Nonempty (F.obj X ≅ Y) := by
  let Z := Core.mk Y
  exact ⟨(F.core.objPreimage Z).of, ⟨(F.core.objObjPreimageIso Z).hom.iso⟩⟩

lemma liftIso [F.core.Full] {X Y : C} (e : F.obj X ≅ F.obj Y) :
    ∃ i : X ≅ Y, F.map i.hom = e.hom := by
  let k : F.core.obj (Core.mk X) ⟶ F.core.obj (Core.mk Y) := ⟨e⟩
  obtain ⟨a, ha⟩ := F.core.map_surjective (X := Core.mk X) (Y := Core.mk Y) k
  have h := (Core.inclusion D).congr_map ha
  exact ⟨a.iso, h⟩

lemma reflectIdentity [F.core.Faithful] {X : C} (i : X ≅ X)
    (h : F.map i.hom = 𝟙 (F.obj X)) : i.hom = 𝟙 X := by
  let k : Core.mk X ⟶ Core.mk X := ⟨i⟩
  have hk : k = 𝟙 (Core.mk X) := by
    apply F.core.map_injective
    rw [F.core.map_id]
    apply Core.hom_ext
    exact h
  have he := (Core.inclusion C).congr_map hk
  exact he

-- Transport the lifted arrow along lifts of the two sides of the square.
lemma liftArrow [F.core.Full] [F.mapArrow.core.EssSurj] {X Y : C}
    (v : F.obj X ⟶ F.obj Y) : ∃ u : X ⟶ Y, F.map u = v := by
  obtain ⟨a, ⟨e⟩⟩ := liftObject F.mapArrow (Arrow.mk v)
  obtain ⟨l, hl⟩ := liftIso F (X := X) (Y := a.left) (Arrow.leftFunc.mapIso e.symm)
  obtain ⟨r, hr⟩ := liftIso F (X := a.right) (Y := Y) (Arrow.rightFunc.mapIso e)
  refine ⟨l.hom ≫ a.hom ≫ r.hom, ?_⟩
  rw [F.map_comp, F.map_comp, hl, hr]
  exact (Arrow.iso_w e).symm

-- An equality of images gives an invertible square with identity sides.
lemma reflectArrow [F.core.Faithful] [F.mapArrow.core.Full] {X Y : C}
    {f g : X ⟶ Y} (h : F.map f = F.map g) : f = g := by
  have w : 𝟙 (F.obj X) ≫ F.map g = F.map f ≫ 𝟙 (F.obj Y) := by
    rw [Category.id_comp, Category.comp_id, h]
  let e := Arrow.isoMk' (F.map f) (F.map g) (Iso.refl _) (Iso.refl _) w
  obtain ⟨i, hi⟩ := liftIso F.mapArrow (X := Arrow.mk f) (Y := Arrow.mk g) e
  have hl := Arrow.leftFunc.congr_map hi
  have hr := Arrow.rightFunc.congr_map hi
  let l : X ≅ X := Arrow.leftFunc.mapIso i
  let r : Y ≅ Y := Arrow.rightFunc.mapIso i
  have hleft : l.hom = 𝟙 X := reflectIdentity F l hl
  have hright : r.hom = 𝟙 Y := reflectIdentity F r hr
  have sq : l.hom ≫ g = f ≫ r.hom := Arrow.w i.hom
  rw [hleft, hright, Category.id_comp, Category.comp_id] at sq
  exact sq.symm

end

theorem main_proof :
    ∀ {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D),
      F.core.IsEquivalence → F.mapArrow.core.IsEquivalence → F.IsEquivalence := by
  intro C D _ _ F hCore hArrow
  refine ⟨?_, ?_, ?_⟩
  · constructor
    intro X Y f g h
    exact reflectArrow F h
  · constructor
    intro X Y v
    exact liftArrow F v
  · constructor
    intro Y
    exact liftObject F Y

end ArrowCoreProof

theorem OMA.solution : type_of% @OMA.S_mo_313748.main := ArrowCoreProof.main_proof
