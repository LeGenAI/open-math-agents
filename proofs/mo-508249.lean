import OMAStatements.S_mo_508249
import Mathlib

universe u v

namespace Sol

open CategoryTheory MonoidalCategory

/-- In a monoidal preadditive category, `(α, β) ↦ f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β) ≫ R` is biadditive,
hence induces a unique `ℤ`-linear map on the tensor product of the hom groups. -/
theorem bilin_unique {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟] [MonoidalCategory 𝒟]
    [MonoidalPreadditive 𝒟] {W W₁ W₂ U V X Y Z : 𝒟} (f₁ : W ⟶ W₁) (f₂ : W₁ ⟶ W₂)
    (f₃ : W₂ ⟶ U ⊗ V) (R : X ⊗ Y ⟶ Z) :
    ∃! cup : TensorProduct ℤ (U ⟶ X) (V ⟶ Y) →ₗ[ℤ] (W ⟶ Z),
      ∀ (α : U ⟶ X) (β : V ⟶ Y),
        cup (TensorProduct.tmul ℤ α β) = f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β) ≫ R := by
  have hl : ∀ (α α' : U ⟶ X) (β : V ⟶ Y), f₁ ≫ f₂ ≫ f₃ ≫ ((α + α') ⊗ₘ β) ≫ R =
      f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β) ≫ R + f₁ ≫ f₂ ≫ f₃ ≫ (α' ⊗ₘ β) ≫ R := by
    intro α α' β
    simp only [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
  have hr : ∀ (α : U ⟶ X) (β β' : V ⟶ Y), f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ (β + β')) ≫ R =
      f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β) ≫ R + f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β') ≫ R := by
    intro α β β'
    simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]
  let B : (U ⟶ X) →ₗ[ℤ] (V ⟶ Y) →ₗ[ℤ] (W ⟶ Z) :=
    LinearMap.mk₂ ℤ (fun α β => f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β) ≫ R) hl
      (fun n α β => map_zsmul (AddMonoidHom.mk'
        (fun α' : U ⟶ X => f₁ ≫ f₂ ≫ f₃ ≫ (α' ⊗ₘ β) ≫ R) (fun x y => hl x y β)) n α)
      hr
      (fun n α β => map_zsmul (AddMonoidHom.mk'
        (fun β' : V ⟶ Y => f₁ ≫ f₂ ≫ f₃ ≫ (α ⊗ₘ β') ≫ R) (fun x y => hr α x y)) n β)
  refine ⟨TensorProduct.lift B, fun α β => rfl, ?_⟩
  intro g hg
  apply TensorProduct.ext'
  intro α β
  exact (hg α β).trans rfl

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_508249.main := by
  intros
  exact Sol.bilin_unique _ _ _ _
