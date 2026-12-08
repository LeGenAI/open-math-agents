import OMAStatements.S_mo_301625

namespace YonedaSelfAdjunctionProof

open OMA.S_mo_301625
open CategoryTheory Opposite

universe uA uB vA vB

private theorem evaluation_naturality {C : Type 0} [Category.{0} C]
    {c d : C} {P : C ⥤ Type 0} (α : (coYonedaEmb C).obj (op c) ⟶ P)
    (f : c ⟶ d) : α.app d f = P.map f (α.app c (𝟙 c)) := by
  have h := types_congr_hom (α.naturality f) (𝟙 c)
  change α.app d (𝟙 c ≫ f) = P.map f (α.app c (𝟙 c)) at h
  simpa only [Category.id_comp] using h

private def evaluationEquiv {C : Type 0} [Category.{0} C] (c : C) (P : C ⥤ Type 0) :
    ((coYonedaEmb C).obj (op c) ⟶ P) ≃ P.obj c where
  toFun α := α.app c (𝟙 c)
  invFun x :=
    { app := fun d => TypeCat.ofHom (fun (f : c ⟶ d) => P.map f x)
      naturality := by
        intro a b g
        apply ConcreteCategory.ext_apply (C := Type 0)
        intro f
        change P.map (f ≫ g) x = P.map g (P.map f x)
        exact types_congr_hom (P.map_comp f g) x }
  left_inv α := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.ext_apply (C := Type 0)
    intro f
    exact (evaluation_naturality α f).symm
  right_inv x := by
    change P.map (𝟙 c) x = x
    exact types_congr_hom (P.map_id c) x

private def coYonedaEvaluationIso (C : Type 0) [Category.{0} C] :
    coYonedaOp C ⋙ coYonedaEmb (C ⥤ Type 0) ≅ evalUnit C := by
  let F : C ⥤ ((C ⥤ Type 0) ⥤ Type 0) := coYonedaOp C ⋙ coYonedaEmb (C ⥤ Type 0)
  change F ≅ evalUnit C
  let component (c : C) : F.obj c ≅ (evalUnit C).obj c :=
    NatIso.ofComponents (F := F.obj c) (G := (evalUnit C).obj c)
      (fun P => (evaluationEquiv c P).toIso) (by
        intro P Q α
        apply ConcreteCategory.ext_apply (C := Type 0)
        intro β
        rfl)
  refine NatIso.ofComponents component ?_
  intro c d f
  apply NatTrans.ext
  funext P
  apply ConcreteCategory.ext_apply (C := Type 0)
  intro β
  let α : (coYonedaEmb C).obj (op c) ⟶ P := β
  change α.app d (f ≫ 𝟙 d) = P.map f (α.app c (𝟙 c))
  rw [Category.comp_id]
  exact evaluation_naturality α f

private def precompNatIso {A : Type uA} {B : Type uB} [Category.{vA} A] [Category.{vB} B]
    {F G : A ⥤ B} (e : F ≅ G) : precomp F ≅ precomp G := by
  let component (P : B ⥤ Type 0) : (precomp F).obj P ≅ (precomp G).obj P :=
    NatIso.ofComponents (F := (precomp F).obj P) (G := (precomp G).obj P)
      (fun a => P.mapIso (e.app a)) (by
        intro a b f
        change P.map (F.map f) ≫ P.map (e.hom.app b) =
          P.map (e.hom.app a) ≫ P.map (G.map f)
        simpa only [CategoryTheory.Functor.map_comp] using P.congr_map (e.hom.naturality f))
  refine NatIso.ofComponents component ?_
  intro P Q α
  apply NatTrans.ext
  funext a
  change α.app (F.obj a) ≫ Q.map (e.hom.app a) =
    P.map (e.hom.app a) ≫ α.app (G.obj a)
  exact (α.naturality (e.hom.app a)).symm

private theorem yonedaCell_isIso_iff {C D : Type 0} [Category.{0} C] [Category.{0} D]
    (f : C ⥤ D) : IsIso (yonedaCell f) ↔
      ∀ x y : C, Function.Bijective (fun (u : x ⟶ y) => f.map u) := by
  constructor
  · intro hf x y
    have hx := (NatTrans.isIso_iff_isIso_app (yonedaCell f)).mp hf (op x)
    have hy := (NatTrans.isIso_iff_isIso_app ((yonedaCell f).app (op x))).mp hx y
    exact (bijective_iff_isIso_ofHom (fun (u : x ⟶ y) => f.map u)).mpr hy
  · intro hf
    apply (NatTrans.isIso_iff_isIso_app (yonedaCell f)).mpr
    intro c
    apply (NatTrans.isIso_iff_isIso_app ((yonedaCell f).app c)).mpr
    intro y
    exact (bijective_iff_isIso_ofHom (fun (u : c.unop ⟶ y) => f.map u)).mp (hf c.unop y)

private def pointCategory : Category.{0} Unit where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp := by
    intro _ _ f
    change () = f
    cases f <;> rfl
  comp_id := by
    intro _ _ f
    change () = f
    cases f <;> rfl
  assoc _ _ _ := rfl

private def boolHomCategory : Category.{0} Bool where
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp := by
    intro _ _ f
    change (true && f) = f
    cases f <;> rfl
  comp_id := by
    intro _ _ f
    change (f && true) = f
    cases f <;> rfl
  assoc := by
    intro _ _ _ _ f g h
    change ((f && g) && h) = (f && (g && h))
    cases f <;> cases g <;> cases h <;> rfl

private theorem no_dinaturality :
    ∃ (C : Type 0) (_ : Category.{0} C) (D : Type 0) (_ : Category.{0} D) (f : C ⥤ D),
      IsEmpty (coYonedaEmb C ≅ f.op ⋙ coYonedaEmb D ⋙ precomp f) := by
  letI : Category.{0} Unit := pointCategory
  letI : Category.{0} Bool := boolHomCategory
  let f : Unit ⥤ Bool :=
    { obj := fun _ => false
      map := fun _ => true
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨Unit, pointCategory, Bool, boolHomCategory, f, ⟨?_⟩⟩
  intro e
  let i : Unit ≅ Bool := (e.app (op ())).app ()
  let k : Bool ≃ Unit := i.toEquiv.symm
  have unit_eq (x y : Unit) : x = y := by
    cases x
    cases y
    rfl
  have h : false = true := k.injective (unit_eq (k false) (k true))
  cases h

theorem main_proof :
    (∀ (C D : Type 0) [Category.{0} C] [Category.{0} D],
        Nonempty ((C ⥤ (D ⥤ Type 0)) ≃ (D ⥤ (C ⥤ Type 0)))) ∧
    (∀ (C : Type 0) [Category.{0} C],
        (evalUnit ((C ⥤ Type 0) ⥤ Type 0) ⋙ doubleDualMul C = 𝟭 ((C ⥤ Type 0) ⥤ Type 0)) ∧
        (precomp (precomp (evalUnit C)) ⋙ doubleDualMul C = 𝟭 ((C ⥤ Type 0) ⥤ Type 0)) ∧
        (doubleDualMul ((C ⥤ Type 0) ⥤ Type 0) ⋙ doubleDualMul C =
          precomp (precomp (doubleDualMul C)) ⋙ doubleDualMul C)) ∧
    (∀ (C : Type 0) [Category.{0} C],
        (evalUnit C ⋙ yonedaMul C = contraYonedaEmb C) ∧
        Nonempty (yonedaMul (C ⥤ Type 0) ⋙ precomp (coYonedaOp C) ≅ precomp (evalUnit C))) ∧
    ((∀ (C : Type 0) [Category.{0} C] (c : Cᵒᵖ) (c' : C) (u : c.unop ⟶ c'),
         (((yonedaCell (𝟭 C)).app c).app c') u = u) ∧
     (∀ (C D E : Type 0) [Category.{0} C] [Category.{0} D] [Category.{0} E]
         (f : C ⥤ D) (g : D ⥤ E),
         yonedaCell (f ⋙ g) = yonedaCellPaste f g) ∧
     (∀ (C D : Type 0) [Category.{0} C] [Category.{0} D] (f : C ⥤ D),
         IsIso (yonedaCell f) ↔
           ∀ x y : C, Function.Bijective (fun (u : x ⟶ y) => f.map u))) ∧
    (∃ (C : Type 0) (_ : Category.{0} C) (D : Type 0) (_ : Category.{0} D) (f : C ⥤ D),
        IsEmpty (coYonedaEmb C ≅ f.op ⋙ coYonedaEmb D ⋙ precomp f)) := by
  refine ⟨?_, ?_, ?_, ?_, no_dinaturality⟩
  · intro C D _ _
    exact ⟨{ toFun := fun F => F.flip
             invFun := fun F => F.flip
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }⟩
  · intro C _
    refine ⟨?_, ?_, ?_⟩ <;> rfl
  · intro C _
    refine ⟨rfl, ?_⟩
    change Nonempty (precomp (coYonedaOp C ⋙ coYonedaEmb (C ⥤ Type 0)) ≅ precomp (evalUnit C))
    exact ⟨precompNatIso (coYonedaEvaluationIso C)⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro C _ c c' u
      rfl
    · intro C D E _ _ _ f g
      apply NatTrans.ext
      funext c
      apply NatTrans.ext
      funext d
      rfl
    · intro C D _ _ f
      exact yonedaCell_isIso_iff f

end YonedaSelfAdjunctionProof

theorem OMA.solution : type_of% @OMA.S_mo_301625.main := YonedaSelfAdjunctionProof.main_proof
