import OMAStatements.S_mo_261706
import Mathlib.CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

namespace Sol

open OMA.S_mo_261706

universe u v w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄

-- Part 1: descent of coproduct preservation along a conservative functor

theorem preserves_of_baseChange {C₁ : Type w₁} {C₂ : Type w₂} {D₁ : Type w₃} {D₂ : Type w₄}
    [Category.{x₁} C₁] [Category.{x₂} C₂] [Category.{x₃} D₁] [Category.{x₄} D₂]
    (J : Type v) [Category.{u} J] [HasColimitsOfShape J C₂]
    (Rf : C₁ ⥤ C₂) (RfU : D₁ ⥤ D₂) (uY : C₂ ⥤ D₂) (uX : C₁ ⥤ D₁)
    [uY.ReflectsIsomorphisms] [PreservesColimitsOfShape J uY]
    [PreservesColimitsOfShape J uX] [PreservesColimitsOfShape J RfU]
    (e : Rf ⋙ uY ≅ uX ⋙ RfU) : PreservesColimitsOfShape J Rf := by
  haveI : ReflectsColimitsOfShape J uY := reflectsColimitsOfShape_of_reflectsIsomorphisms
  haveI : PreservesColimitsOfShape J (Rf ⋙ uY) := preservesColimitsOfShape_of_natIso e.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves Rf uY

-- Part 2: restriction of scalars preserves coproducts

theorem rs_preserves {A B : Type u} [Ring A] [Ring B] (f : A →+* B) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (ModuleCat.restrictScalars.{u} f) := by
  constructor
  intro K
  infer_instance

-- Colimits in a category of families

/-- A cofan in a category of families is a colimit as soon as it is a colimit pointwise. -/
def piIsColimit {C : Type w₁} [Category.{x₁} C] {U : Type w₂} {I : Type w₃}
    {X : I → U → C} {P : U → C} (g : ∀ i, X i ⟶ P)
    (h : ∀ u, IsColimit (Cofan.mk (P u) fun i => g i u)) :
    IsColimit (Cofan.mk P g) :=
  Cofan.IsColimit.mk _ (fun t u => Cofan.IsColimit.desc (h u) fun i => t.inj i u)
    (fun t j => funext fun u => Cofan.IsColimit.fac (h u) (fun i => t.inj i u) j)
    (fun t m hm => funext fun u => Cofan.IsColimit.hom_ext (h u) _ _ fun j => by
      rw [Cofan.IsColimit.fac]
      exact congr_fun (hm j) u)

-- Part 3: cocycle-twisted modules

section Twisted

variable {U R : Type u} [CommRing R]

theorem smul_comp' {M N P : ModuleCat.{u} R} (r : R) (f : M ⟶ N) (g : N ⟶ P) :
    (r • f) ≫ g = r • (f ≫ g) := by
  first
  | exact Linear.smul_comp _ _ _ r f g
  | (ext x; simp)

theorem comp_smul' {M N P : ModuleCat.{u} R} (r : R) (f : M ⟶ N) (g : N ⟶ P) :
    f ≫ (r • g) = r • (f ≫ g) := by
  first
  | exact Linear.comp_smul _ _ _ f r g
  | (ext x; simp)

theorem hom_ext' {α : CechCocycle2 U R} {M N : CocycleTwistedMod U R α} {f g : M ⟶ N}
    (h : ∀ u, f.app u = g.app u) : f = g := by
  obtain ⟨fa, fc⟩ := f
  obtain ⟨ga, gc⟩ := g
  obtain rfl : fa = ga := funext h
  rfl

theorem comp_app' {α : CechCocycle2 U R} {M N P : CocycleTwistedMod U R α}
    (f : M ⟶ N) (g : N ⟶ P) (u : U) : (f ≫ g).app u = f.app u ≫ g.app u := rfl

theorem id_app' {α : CechCocycle2 U R} (M : CocycleTwistedMod U R α) (u : U) :
    (𝟙 M : M ⟶ M).app u = 𝟙 (M.fiber u) := rfl

theorem untwist_reflects {α : CechCocycle2 U R} : (untwistEval U R α).ReflectsIsomorphisms := by
  constructor
  intro M N f hf
  have h : ∀ u, IsIso (f.app u) := fun u =>
    (isIso_pi_iff ((untwistEval U R α).map f)).1 hf u
  let g : N ⟶ M :=
    { app := fun u => inv (f.app u)
      comm := fun u v => by
        rw [IsIso.inv_comp_eq, ← Category.assoc, f.comm u v, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id] }
  exact ⟨⟨g, hom_ext' fun u => IsIso.hom_inv_id (f.app u),
    hom_ext' fun u => IsIso.inv_hom_id (f.app u)⟩⟩

variable (I : Type u)

/-- The fiberwise coproduct of a family of twisted modules. -/
noncomputable def sumObj {α : CechCocycle2 U R} (f : I → CocycleTwistedMod U R α) :
    CocycleTwistedMod U R α where
  fiber u := ∐ fun i => (f i).fiber u
  trans u v := Sigma.mapIso fun i => (f i).trans u v
  trans_refl u := by
    apply Iso.ext
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_mapIso_hom, (f i).trans_refl u]
    simp
  trans_cocycle u v w := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_mapIso_hom_assoc, Sigma.ι_mapIso_hom, ← Category.assoc,
      (f i).trans_cocycle u v w, smul_comp', comp_smul', Sigma.ι_mapIso_hom]

noncomputable def sumι {α : CechCocycle2 U R} (f : I → CocycleTwistedMod U R α) (i : I) :
    f i ⟶ sumObj I f where
  app u := Sigma.ι (fun i => (f i).fiber u) i
  comm u v := Sigma.ι_mapIso_hom (fun i => (f i).trans u v) i

noncomputable def sumDesc {α : CechCocycle2 U R} (f : I → CocycleTwistedMod U R α)
    {X : CocycleTwistedMod U R α} (g : ∀ i, f i ⟶ X) : sumObj I f ⟶ X where
  app u := Sigma.desc fun i => (g i).app u
  comm u v := by
    apply Sigma.hom_ext
    intro i
    dsimp only [sumObj]
    rw [Sigma.ι_desc_assoc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_desc]
    exact (g i).comm u v

noncomputable def sumIsColimit {α : CechCocycle2 U R} (f : I → CocycleTwistedMod U R α) :
    IsColimit (Cofan.mk (sumObj I f) (sumι I f)) :=
  Cofan.IsColimit.mk _ (fun t => sumDesc I f t.inj)
    (fun t j => hom_ext' fun u => Sigma.ι_desc (fun i => (t.inj i).app u) j)
    (fun t m hm => hom_ext' fun u => by
      apply Sigma.hom_ext
      intro j
      show Sigma.ι _ j ≫ m.app u = Sigma.ι _ j ≫ Sigma.desc fun i => (t.inj i).app u
      rw [Sigma.ι_desc]
      exact congrArg (fun k => CocycleTwistedModHom.app k u) (hm j))

theorem hasColimitsOfShape_tw {α : CechCocycle2 U R} :
    HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) := by
  constructor
  intro K
  haveI : HasColimit (Discrete.functor (K.obj ∘ Discrete.mk)) :=
    HasColimit.mk ⟨_, sumIsColimit I (K.obj ∘ Discrete.mk)⟩
  exact hasColimit_of_iso Discrete.natIsoFunctor

theorem untwist_preserves {α : CechCocycle2 U R} :
    PreservesColimitsOfShape (Discrete I) (untwistEval U R α) := by
  haveI : ∀ f : I → CocycleTwistedMod U R α,
      PreservesColimit (Discrete.functor f) (untwistEval U R α) := fun f =>
    preservesColimit_of_preserves_colimit_cocone (sumIsColimit I f)
      ((isColimitMapCoconeCofanMkEquiv (untwistEval U R α) f (sumι I f)).symm
        (piIsColimit (X := fun i => (untwistEval U R α).obj (f i))
          (P := (untwistEval U R α).obj (sumObj I f))
          (fun i => (untwistEval U R α).map (sumι I f i))
          (fun u => coproductIsCoproduct (fun i => (f i).fiber u))))
  exact preservesColimitsOfShape_of_discrete _

theorem cover_preserves {S : Type u} [CommRing S] (ρ : R →+* S) :
    PreservesColimitsOfShape (Discrete I) (untwistedCoverPushforward U ρ) := by
  haveI : ∀ f : I → (U → ModuleCat.{u} S),
      PreservesColimit (Discrete.functor f) (untwistedCoverPushforward U ρ) := fun f =>
    preservesColimit_of_preserves_colimit_cocone
      (piIsColimit (X := f) (P := fun u => ∐ fun i => f i u)
        (fun i u => Sigma.ι (fun i => f i u) i)
        (fun u => coproductIsCoproduct (fun i => f i u)))
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
        (piIsColimit (X := fun i => (untwistedCoverPushforward U ρ).obj (f i))
          (P := (untwistedCoverPushforward U ρ).obj (fun u => ∐ fun i => f i u))
          (fun i => (untwistedCoverPushforward U ρ).map (fun u => Sigma.ι (fun i => f i u) i))
          (fun u => isColimitOfHasCoproductOfPreservesColimit
            (ModuleCat.restrictScalars.{u} ρ) (fun i => f i u))))
  exact preservesColimitsOfShape_of_discrete _

noncomputable def baseIso {S : Type u} [CommRing S] (ρ : R →+* S) (α : CechCocycle2 U R) :
    twistedPushforward ρ α ⋙ untwistEval U R α ≅
      untwistEval U S (α.map ρ) ⋙ untwistedCoverPushforward U ρ :=
  by
    first
    | exact Iso.refl _
    | exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
    | exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)

theorem pushforward_preserves {S : Type u} [CommRing S] (ρ : R →+* S) (α : CechCocycle2 U R) :
    PreservesColimitsOfShape (Discrete I) (twistedPushforward ρ α) := by
  haveI := hasColimitsOfShape_tw (α := α) I
  haveI := untwist_reflects (α := α)
  haveI := untwist_preserves (α := α) I
  haveI := untwist_preserves (α := α.map ρ) I
  haveI := cover_preserves (U := U) I ρ
  exact preserves_of_baseChange (Discrete I) (twistedPushforward ρ α)
    (untwistedCoverPushforward U ρ) (untwistEval U R α) (untwistEval U S (α.map ρ))
    (baseIso ρ α)

end Twisted

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro DXα DYβ DXU DU _ _ _ _ I _ _ Rf RfU uY uX _ _ _ _ he
    obtain ⟨e⟩ := he
    have hP : PreservesColimitsOfShape (Discrete I) Rf :=
      Sol.preserves_of_baseChange (Discrete I) Rf RfU uY uX e
    refine ⟨reflectsColimitsOfShape_of_reflectsIsomorphisms, hP, fun F => ?_⟩
    show IsIso (sigmaComparison Rf F)
    infer_instance
  · intro R S A B _ _ _ _ φ ηR ηS ψ I h
    exact ⟨inferInstance, Sol.rs_preserves ηR I,
      ⟨(ModuleCat.restrictScalarsComp' ηR ψ (ψ.comp ηR) rfl).symm ≪≫
        ModuleCat.restrictScalarsComp' φ ηS (ψ.comp ηR) h⟩,
      Sol.rs_preserves ψ I⟩
  · intro U R S _ _ ρ α I
    exact ⟨Sol.untwist_reflects, ⟨Sol.hasColimitsOfShape_tw I⟩, Sol.untwist_preserves I,
      ⟨Sol.baseIso ρ α⟩, Sol.pushforward_preserves I ρ α⟩
