import OMAStatements.S_mo_403999

namespace GrothendieckIdentityProof

open OMA.S_mo_403999

universe u v

private theorem ind_move {C : SemiCat.{u, v}} (Y : IndObj C) {A : C.Obj}
    {j k : Y.idx.Idx} (h : Y.idx.le j k) (f : C.Hom A (Y.obj j)) :
    Quot.mk (IndColimRel Y A) ⟨k, C.comp f (Y.map h)⟩ =
      Quot.mk (IndColimRel Y A) ⟨j, f⟩ := by
  refine Quot.sound ⟨k, Y.idx.le_refl k, Y.idx.le_trans h (Y.idx.le_refl k), ?_⟩
  exact (C.assoc f (Y.map h) (Y.map (Y.idx.le_refl k))).trans
    (congrArg (C.comp f) (Y.map_comp h (Y.idx.le_refl k)))

private def ind_identity {C : SemiCat.{u, v}} (X : IndObj C) : IndHom X X where
  app i := Quot.mk (IndColimRel X (X.obj i)) ⟨i, X.map (X.idx.le_refl i)⟩
  compat {i₁ i₂} h := by
    change Quot.mk (IndColimRel X (X.obj i₁))
        ⟨i₂, C.comp (X.map h) (X.map (X.idx.le_refl i₂))⟩ =
      Quot.mk (IndColimRel X (X.obj i₁)) ⟨i₁, X.map (X.idx.le_refl i₁)⟩
    refine Quot.sound ⟨i₂, X.idx.le_refl i₂, h, ?_⟩
    have h₁ : C.comp (X.map (X.idx.le_refl i₁)) (X.map h) = X.map h :=
      X.map_comp (X.idx.le_refl i₁) h
    have h₂ : C.comp (X.map h) (X.map (X.idx.le_refl i₂)) = X.map h :=
      X.map_comp h (X.idx.le_refl i₂)
    exact (congrArg (fun a => C.comp a (X.map (X.idx.le_refl i₂))) h₂).trans
      (h₂.trans h₁.symm)

private theorem ind_hom_ext {C : SemiCat.{u, v}} {X Y : IndObj C}
    {f g : IndHom X Y} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  simpa only [IndHom.mk.injEq] using (funext h)

private theorem ind_has_identities (C : SemiCat.{u, v}) : HasIdentities (indSemiCat C) := by
  unfold HasIdentities
  refine ⟨@ind_identity C, ?_, ?_⟩
  · change ∀ {X Y : IndObj C} (f : IndHom X Y), indComp (ind_identity X) f = f
    intro X Y f
    apply ind_hom_ext
    intro i
    exact f.compat (X.idx.le_refl i)
  · change ∀ {X Y : IndObj C} (f : IndHom X Y), indComp f (ind_identity Y) = f
    intro X Y f
    apply ind_hom_ext
    intro i
    simp only [indComp]
    induction f.app i using Quot.ind with
    | _ p => exact ind_move Y (Y.idx.le_refl p.1) p.2

private theorem strict_move {C : SemiCat.{u, v}} (Y : StrictIndObj C) {A : C.Obj}
    {j k : Y.idx.Idx} (h : Y.idx.lt j k) (f : C.Hom A (Y.obj j)) :
    Quot.mk (StrictColimRel Y A) ⟨k, C.comp f (Y.map h)⟩ =
      Quot.mk (StrictColimRel Y A) ⟨j, f⟩ := by
  obtain ⟨l, hkl, _⟩ := Y.idx.directed k k
  refine Quot.sound ⟨l, hkl, Y.idx.lt_trans h hkl, ?_⟩
  exact (C.assoc f (Y.map h) (Y.map hkl)).trans
    (congrArg (C.comp f) (Y.map_comp h hkl))

private theorem strict_transition_eq {C : SemiCat.{u, v}} (X : StrictIndObj C)
    {i j k : X.idx.Idx} (hij : X.idx.lt i j) (hik : X.idx.lt i k) :
    Quot.mk (StrictColimRel X (X.obj i)) ⟨j, X.map hij⟩ =
      Quot.mk (StrictColimRel X (X.obj i)) ⟨k, X.map hik⟩ := by
  obtain ⟨l, hjl, hkl⟩ := X.idx.directed j k
  refine Quot.sound ⟨l, hjl, hkl, ?_⟩
  calc
    C.comp (X.map hij) (X.map hjl) = X.map (X.idx.lt_trans hij hjl) := X.map_comp hij hjl
    _ = X.map (X.idx.lt_trans hik hkl) := rfl
    _ = C.comp (X.map hik) (X.map hkl) := (X.map_comp hik hkl).symm

private noncomputable def strict_next {C : SemiCat.{u, v}} (X : StrictIndObj C)
    (i : X.idx.Idx) : X.idx.Idx :=
  Classical.choose (X.idx.directed i i)

private theorem strict_next_rel {C : SemiCat.{u, v}} (X : StrictIndObj C)
    (i : X.idx.Idx) : X.idx.lt i (strict_next X i) :=
  (Classical.choose_spec (X.idx.directed i i)).1

private noncomputable def strict_identity {C : SemiCat.{u, v}} (X : StrictIndObj C) :
    StrictIndHom X X where
  app i := Quot.mk (StrictColimRel X (X.obj i)) ⟨strict_next X i, X.map (strict_next_rel X i)⟩
  compat {i₁ i₂} h := by
    change Quot.mk (StrictColimRel X (X.obj i₁))
        ⟨strict_next X i₂, C.comp (X.map h) (X.map (strict_next_rel X i₂))⟩ =
      Quot.mk (StrictColimRel X (X.obj i₁)) ⟨strict_next X i₁, X.map (strict_next_rel X i₁)⟩
    rw [X.map_comp h (strict_next_rel X i₂)]
    exact strict_transition_eq X (X.idx.lt_trans h (strict_next_rel X i₂)) (strict_next_rel X i₁)

private theorem strict_hom_ext {C : SemiCat.{u, v}} {X Y : StrictIndObj C}
    {f g : StrictIndHom X Y} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  simpa only [StrictIndHom.mk.injEq] using (funext h)

private theorem strict_has_identities (C : SemiCat.{u, v}) :
    HasIdentities (strictIndSemiCat C) := by
  unfold HasIdentities
  refine ⟨@strict_identity C, ?_, ?_⟩
  · change ∀ {X Y : StrictIndObj C} (f : StrictIndHom X Y),
      strictIndComp (strict_identity X) f = f
    intro X Y f
    apply strict_hom_ext
    intro i
    exact f.compat (strict_next_rel X i)
  · change ∀ {X Y : StrictIndObj C} (f : StrictIndHom X Y),
      strictIndComp f (strict_identity Y) = f
    intro X Y f
    apply strict_hom_ext
    intro i
    simp only [strictIndComp]
    induction f.app i using Quot.ind with
    | _ p => exact strict_move Y (strict_next_rel Y p.1) p.2

private theorem has_identities_op {C : SemiCat.{u, v}} (h : HasIdentities C) :
    HasIdentities C.op := by
  unfold HasIdentities at h ⊢
  obtain ⟨identity, left, right⟩ := h
  refine ⟨identity, ?_, ?_⟩
  · intro X Y f
    exact right f
  · intro X Y f
    exact left f

theorem main_proof :
    ∀ C : SemiCat.{u, v},
      HasIdentities (indSemiCat C) ∧
      HasIdentities (proSemiCat C) ∧
      HasIdentities (strictIndSemiCat C) ∧
      HasIdentities (strictProSemiCat C) := by
  intro C
  exact ⟨ind_has_identities C, has_identities_op (ind_has_identities C.op),
    strict_has_identities C, has_identities_op (strict_has_identities C.op)⟩

end GrothendieckIdentityProof

theorem OMA.solution : type_of% @OMA.S_mo_403999.main := GrothendieckIdentityProof.main_proof
