import OMAStatements.S_mo_408345

namespace LeGenAI408345

open CategoryTheory OMA.S_mo_408345

theorem main_proof :
    ∀ {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {U : D ⥤ C}
      (adj : F ⊣ U),
      (∀ {A A' : C} {B B' : D} (i : A ⟶ A') (r : A ⟶ U.obj B)
        (j : B ⟶ B') (s : A' ⟶ U.obj B'),
        (r ≫ U.map j = i ≫ s ↔
          (adj.homEquiv A B).symm r ≫ j =
            F.map i ≫ (adj.homEquiv A' B').symm s)) ∧
      ((∀ {X Y : C} (f g : X ⟶ Y), F.map f = F.map g → f = g) ↔
        ∀ X : C, Mono (adj.unit.app X)) := by
  intro C D _ _ F U adj
  refine ⟨fun {A A' B B'} i r j s => ?_, ?_⟩
  · -- transpose both sides along `adj.homEquiv A B'`
    have key : ∀ (x y : F.obj A ⟶ B'), x = y ↔ adj.homEquiv A B' x = adj.homEquiv A B' y :=
      fun x y => (Equiv.apply_eq_iff_eq _).symm
    rw [key, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · constructor
    · intro hF X
      constructor
      intro Z g h hgh
      apply hF
      apply (adj.homEquiv Z (F.obj X)).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      have e1 := adj.unit.naturality g
      have e2 := adj.unit.naturality h
      simp only [Functor.id_map, Functor.comp_map] at e1 e2
      rw [← e1, ← e2]
      exact hgh
    · intro hm X Y f g hfg
      haveI := hm Y
      have e1 := adj.unit.naturality f
      have e2 := adj.unit.naturality g
      simp only [Functor.id_map, Functor.comp_map] at e1 e2
      apply (cancel_mono (adj.unit.app Y)).mp
      rw [e1, e2, hfg]

end LeGenAI408345

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := LeGenAI408345.main_proof
