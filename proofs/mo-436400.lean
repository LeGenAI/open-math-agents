import OMAStatements.S_mo_436400

open CategoryTheory

namespace Sol

theorem frame_surj {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D]
    (F : C ⥤ D) (x : D) (P : C) :
    Function.Surjective
      (OMA.S_mo_436400.frame : OMA.S_mo_436400.Lift F x P → (F.obj P ⟶ x)) := by
  intro φ
  refine ⟨StructuredArrow.mk (Y := CostructuredArrow.mk φ)
    (𝟙 P : P ⟶ (OMA.S_mo_436400.projection F x).obj (CostructuredArrow.mk φ)), ?_⟩
  change F.map (𝟙 P) ≫ φ = φ
  rw [F.map_id, Category.id_comp]

theorem comparison_iff {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D]
    (F : C ⥤ D) {x : D} {P A B : C} (ha : P ⟶ A) (hb : P ⟶ B)
    (ra : F.obj A ⟶ x) (rb : F.obj B ⟶ x) :
    F.map ha ≫ ra = F.map hb ≫ rb ↔
      ∃! f : A ⟶ B, ha ≫ f = hb ∧ F.map f ≫ rb = ra := by
  constructor
  · intro h
    refine ⟨inv ha ≫ hb, ⟨?_, ?_⟩, ?_⟩
    · rw [IsIso.hom_inv_id_assoc]
    · rw [F.map_comp, Category.assoc, ← h, ← Category.assoc, ← F.map_comp,
        IsIso.inv_hom_id, F.map_id, Category.id_comp]
    · rintro g ⟨hg, -⟩
      rw [← hg, IsIso.inv_hom_id_assoc]
  · rintro ⟨f, ⟨h1, h2⟩, -⟩
    rw [← h1, F.map_comp, Category.assoc, h2]

theorem frame_eq_iff {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D]
    (F : C ⥤ D) (x : D) (P : C) (a b : OMA.S_mo_436400.Lift F x P) :
    OMA.S_mo_436400.frame a = OMA.S_mo_436400.frame b ↔
      ∃! f : a.right.left ⟶ b.right.left,
        a.hom ≫ f = b.hom ∧ F.map f ≫ b.right.hom = a.right.hom :=
  comparison_iff F (A := a.right.left) (B := b.right.left) a.hom b.hom a.right.hom b.right.hom

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_436400.main := by
  intro C D _ _ F x P
  exact ⟨Sol.frame_surj F x P, fun a b => Sol.frame_eq_iff F x P a b⟩
