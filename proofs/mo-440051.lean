import OMAStatements.S_mo_440051
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

namespace Sol

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Abelian

universe u v

section Duality

variable {C : Type u} [Category.{v} C]

theorem rinv_aux [MonoidalCategory C] (X Y : C) [ExactPairing X Y] {Z : C}
    (k : 𝟙_ C ⟶ Z ⊗ Y) :
    η_ X Y ≫ ((λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm k) ▷ Y = k := by
  apply (tensorRightHomEquiv (𝟙_ C) X Y Z).symm.injective
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc]

theorem mid_linv [MonoidalCategory C] {U Z W : C} (u : U ≅ 𝟙_ C) (X Y : C)
    [ExactPairing X Y] (t : Z ⊗ Y ≅ W) (h : X ⟶ Z) :
    (λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm
      (u.inv ≫ (u.hom ≫ η_ X Y ≫ h ▷ Y ≫ t.hom) ≫ t.inv) = h := by
  have e1 : u.inv ≫ (u.hom ≫ η_ X Y ≫ h ▷ Y ≫ t.hom) ≫ t.inv = η_ X Y ≫ h ▷ Y := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [e1, tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.inv_hom_id_assoc]

theorem mid_rinv [MonoidalCategory C] {U Z W : C} (u : U ≅ 𝟙_ C) (X Y : C)
    [ExactPairing X Y] (t : Z ⊗ Y ≅ W) (k : U ⟶ W) :
    u.hom ≫ η_ X Y ≫ ((λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm
      (u.inv ≫ k ≫ t.inv)) ▷ Y ≫ t.hom = k := by
  rw [← Category.assoc (η_ X Y), rinv_aux X Y (u.inv ≫ k ≫ t.inv)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem mid_add [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] {U Z W : C}
    (u : U ≅ 𝟙_ C) (X Y : C) [ExactPairing X Y] (t : Z ⊗ Y ≅ W) (a b : X ⟶ Z) :
    u.hom ≫ η_ X Y ≫ (a + b) ▷ Y ≫ t.hom =
      u.hom ≫ η_ X Y ≫ a ▷ Y ≫ t.hom + u.hom ≫ η_ X Y ≫ b ▷ Y ≫ t.hom := by
  simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The duality bijection `Hom(X, Z) ≃+ Hom(U, W)` when `U ≅ 𝟙`, `Z ⊗ Y ≅ W`
and `(X, Y)` is an exact pairing. -/
noncomputable def mid [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {U Z W : C} (u : U ≅ 𝟙_ C) (X Y : C) [ExactPairing X Y] (t : Z ⊗ Y ≅ W) :
    (X ⟶ Z) ≃+ (U ⟶ W) where
  toFun h := u.hom ≫ η_ X Y ≫ h ▷ Y ≫ t.hom
  invFun k := (λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm (u.inv ≫ k ≫ t.inv)
  left_inv h := mid_linv u X Y t h
  right_inv k := mid_rinv u X Y t k
  map_add' a b := mid_add u X Y t a b

theorem mid_apply [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {U Z W : C} (u : U ≅ 𝟙_ C) (X Y : C) [ExactPairing X Y] (t : Z ⊗ Y ≅ W) (h : X ⟶ Z) :
    mid u X Y t h = u.hom ≫ η_ X Y ≫ h ▷ Y ≫ t.hom := rfl

theorem mid_nat [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {U Z W₁ W₂ : C} (u : U ≅ 𝟙_ C) (X₁ Y₁ X₂ Y₂ : C) [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (t₁ : Z ⊗ Y₁ ≅ W₁) (t₂ : Z ⊗ Y₂ ≅ W₂)
    (f : X₁ ⟶ X₂) (g : Y₂ ⟶ Y₁) (G : W₂ ⟶ W₁)
    (hnat : Z ◁ g ≫ t₁.hom = t₂.hom ≫ G)
    (hfg : η_ X₂ Y₂ ≫ X₂ ◁ g = η_ X₁ Y₁ ≫ f ▷ Y₁) (h : X₂ ⟶ Z) :
    mid u X₁ Y₁ t₁ (f ≫ h) = mid u X₂ Y₂ t₂ h ≫ G := by
  have hfg' : ∀ {V : C} (k : X₂ ⊗ Y₁ ⟶ V),
      η_ X₁ Y₁ ≫ f ▷ Y₁ ≫ k = η_ X₂ Y₂ ≫ X₂ ◁ g ≫ k := by
    intro V k
    rw [← Category.assoc, ← hfg, Category.assoc]
  rw [mid_apply, mid_apply, MonoidalCategory.comp_whiskerRight, Category.assoc, hfg',
    MonoidalCategory.whisker_exchange_assoc, hnat]
  simp only [Category.assoc]

end Duality

section ExtGroups

variable {A : Type} [Category.{0} A] [Abelian A] [HasExt.{0} A]
    [HasDerivedCategory.{0} A] [MonoidalCategory (DerivedCategory.{0} A)]
    [MonoidalPreadditive (DerivedCategory.{0} A)]

/-- The additive identification `Ext^n(M, U) ≃+ Ext^n(U, DM)`. -/
noncomputable def eqv {U : A}
    (u : (DerivedCategory.singleFunctor A 0).obj U ≅ 𝟙_ (DerivedCategory A)) {n : ℕ}
    (θ : tensorLeft (((DerivedCategory.singleFunctor A 0).obj U)⟦(n : ℤ)⟧) ≅
      shiftFunctor (DerivedCategory A) (n : ℤ))
    (M DM : A) [ExactPairing ((DerivedCategory.singleFunctor A 0).obj M)
      ((DerivedCategory.singleFunctor A 0).obj DM)] :
    Ext.{0} M U n ≃+ Ext.{0} U DM n :=
  Ext.homAddEquiv.trans ((mid u ((DerivedCategory.singleFunctor A 0).obj M)
    ((DerivedCategory.singleFunctor A 0).obj DM)
    (θ.app ((DerivedCategory.singleFunctor A 0).obj DM))).trans Ext.homAddEquiv.symm)

theorem eqv_hom {U : A}
    (u : (DerivedCategory.singleFunctor A 0).obj U ≅ 𝟙_ (DerivedCategory A)) {n : ℕ}
    (θ : tensorLeft (((DerivedCategory.singleFunctor A 0).obj U)⟦(n : ℤ)⟧) ≅
      shiftFunctor (DerivedCategory A) (n : ℤ))
    (M DM : A) [ExactPairing ((DerivedCategory.singleFunctor A 0).obj M)
      ((DerivedCategory.singleFunctor A 0).obj DM)] (x : Ext.{0} M U n) :
    (eqv u θ M DM x).hom = mid u ((DerivedCategory.singleFunctor A 0).obj M)
      ((DerivedCategory.singleFunctor A 0).obj DM)
      (θ.app ((DerivedCategory.singleFunctor A 0).obj DM)) x.hom := by
  simp only [eqv, AddEquiv.trans_apply]
  first
    | exact Ext.homAddEquiv.apply_symm_apply _
    | (rw [← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply, Ext.homAddEquiv_apply])

theorem eqv_nat {U : A}
    (u : (DerivedCategory.singleFunctor A 0).obj U ≅ 𝟙_ (DerivedCategory A)) {n : ℕ}
    (θ : tensorLeft (((DerivedCategory.singleFunctor A 0).obj U)⟦(n : ℤ)⟧) ≅
      shiftFunctor (DerivedCategory A) (n : ℤ))
    (M DM N DN : A) [ExactPairing ((DerivedCategory.singleFunctor A 0).obj M)
      ((DerivedCategory.singleFunctor A 0).obj DM)]
    [ExactPairing ((DerivedCategory.singleFunctor A 0).obj N)
      ((DerivedCategory.singleFunctor A 0).obj DN)]
    (f : M ⟶ N) (g : DN ⟶ DM)
    (hfg : η_ ((DerivedCategory.singleFunctor A 0).obj N)
        ((DerivedCategory.singleFunctor A 0).obj DN) ≫
        ((DerivedCategory.singleFunctor A 0).obj N) ◁
          ((DerivedCategory.singleFunctor A 0).map g) =
      η_ ((DerivedCategory.singleFunctor A 0).obj M)
        ((DerivedCategory.singleFunctor A 0).obj DM) ≫
        ((DerivedCategory.singleFunctor A 0).map f) ▷
          ((DerivedCategory.singleFunctor A 0).obj DM))
    (y : Ext.{0} N U n) :
    eqv u θ M DM ((Ext.mk₀ f).comp y (zero_add n)) =
      (eqv u θ N DN y).comp (Ext.mk₀ g) (add_zero n) := by
  apply Ext.ext
  simp only [eqv_hom, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  exact mid_nat u _ _ _ _ (θ.app ((DerivedCategory.singleFunctor A 0).obj DM))
    (θ.app ((DerivedCategory.singleFunctor A 0).obj DN))
    ((DerivedCategory.singleFunctor A 0).map f) ((DerivedCategory.singleFunctor A 0).map g)
    (((DerivedCategory.singleFunctor A 0).map g)⟦(n : ℤ)⟧')
    (θ.hom.naturality ((DerivedCategory.singleFunctor A 0).map g)) hfg _

end ExtGroups

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_440051.main := by
  intro A _ _ _ _ _ _ U u D _ n θ
  exact ⟨fun M => Sol.eqv u θ M (D M),
    fun M N f g hfg y => Sol.eqv_nat u θ M (D M) N (D N) f g hfg y⟩
