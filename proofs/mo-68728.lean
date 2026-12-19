import OMAStatements.S_mo_68728
import Mathlib.Logic.Basic

noncomputable section

namespace Sol

open OMA.S_mo_68728

universe u

-- Transport lemmas

theorem castEq_heq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (v : P x y) : HEq (castEq hx hy v) v := by
  cases hx
  cases hy
  exact HEq.rfl

theorem eqIffOfHeq2 {A B : Type u} {a b : A} {a' b' : B} (ha : HEq a a') (hb : HEq b b') :
    a = b ↔ a' = b' := by
  cases ha
  cases hb
  exact Iff.rfl

section Gen

variable (C : Strict2Cat.{u})

theorem vcomp_heq {a b : C.Obj} {f f' g g' h h' : C.Hom a b}
    (ef : f = f') (eg : g = g') (eh : h = h')
    {β : C.TwoCell g h} {β' : C.TwoCell g' h'} {α : C.TwoCell f g} {α' : C.TwoCell f' g'}
    (hβ : HEq β β') (hα : HEq α α') :
    HEq (C.str.vcomp β α) (C.str.vcomp β' α') := by
  subst ef eg eh
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hα
  exact HEq.rfl

theorem hcomp_heq {a b d : C.Obj} {g₁ g₁' g₂ g₂' : C.Hom b d} {f₁ f₁' f₂ f₂' : C.Hom a b}
    (e1 : g₁ = g₁') (e2 : g₂ = g₂') (e3 : f₁ = f₁') (e4 : f₂ = f₂')
    {β : C.TwoCell g₁ g₂} {β' : C.TwoCell g₁' g₂'} {α : C.TwoCell f₁ f₂}
    {α' : C.TwoCell f₁' f₂'} (hβ : HEq β β') (hα : HEq α α') :
    HEq (C.str.hcomp β α) (C.str.hcomp β' α') := by
  subst e1 e2 e3 e4
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hα
  exact HEq.rfl

theorem heq_two_disc (hd : IsLocallyDiscrete C) {a b : C.Obj} {f g g' : C.Hom a b}
    (e : g = g') (α : C.TwoCell f g) (β : C.TwoCell f g') : HEq α β := by
  subst e
  exact heq_of_eq (hd.2 α β)

theorem functorExt2 {A : Strict2Cat.{u}} {F G : Strict2Functor A C}
    (h0 : ∀ x, F.mapObj x = G.mapObj x)
    (h1 : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.mapHom f) (G.mapHom f))
    (h2 : ∀ {a b : A.Obj} {f g : A.Hom a b} (α : A.TwoCell f g),
      HEq (F.mapTwo α) (G.mapTwo α)) :
    F = G := by
  obtain ⟨o1, m1, i1, c1, t1, d1, v1, hc1⟩ := F
  obtain ⟨o2, m2, i2, c2, t2, d2, v2, hc2⟩ := G
  have e0 : o1 = o2 := funext h0
  subst e0
  have e1 : @m1 = @m2 := by
    funext a b f
    exact eq_of_heq (h1 f)
  subst e1
  have e2 : @t1 = @t2 := by
    funext a b f g α
    exact eq_of_heq (h2 α)
  subst e2
  rfl

end Gen

-- The lax slice

section Slice

variable (C : Strict2Cat.{u}) (c : C.Obj)

theorem sliceHom_ext {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    (hm : u.map = v.map) (hc : HEq u.cell v.cell) : u = v := by
  obtain ⟨m1, c1⟩ := u
  obtain ⟨m2, c2⟩ := v
  change m1 = m2 at hm
  change HEq c1 c2 at hc
  subst hm
  obtain rfl := eq_of_heq hc
  rfl

theorem sliceHom_cell_heq {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    (h : u = v) : HEq u.cell v.cell := by
  subst h
  exact HEq.rfl

theorem sliceTwo_ext {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    {θ θ' : LaxSliceTwoCell C c u v} (h : θ.two = θ'.two) : θ = θ' := by
  obtain ⟨t1, h1⟩ := θ
  obtain ⟨t2, h2⟩ := θ'
  change t1 = t2 at h
  subst h
  rfl

theorem sliceTwo_heq {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y}
    (eu : u = u') (ev : v = v') {θ : LaxSliceTwoCell C c u v}
    {θ' : LaxSliceTwoCell C c u' v'} (h : HEq θ.two θ'.two) : HEq θ θ' := by
  subst eu ev
  exact heq_of_eq (sliceTwo_ext C c (eq_of_heq h))

theorem castEq_two_heq {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y}
    (eu : u = u') (ev : v = v') (θ : LaxSliceTwoCell C c u v) :
    HEq (castEq eu ev θ).two θ.two := by
  subst eu ev
  exact HEq.rfl

def sId2 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : LaxSliceTwoCell C c u u :=
  ⟨C.str.id2 u.map, by rw [C.str.hcomp_id2, C.str.id2_vcomp]⟩

def sVcomp {X Y : LaxSliceObj C c} {u v w : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v w) (α : LaxSliceTwoCell C c u v) : LaxSliceTwoCell C c u w :=
  ⟨C.str.vcomp β.two α.two, by
    have h := C.str.interchange (C.str.id2 Y.arrow) (C.str.id2 Y.arrow) β.two α.two
    rw [C.str.id2_vcomp] at h
    rw [h, C.str.vcomp_assoc, α.coh, β.coh]⟩

theorem sHcomp_coh {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z}
    {u u' : LaxSliceHom C c X Y} (β : LaxSliceTwoCell C c v v')
    (α : LaxSliceTwoCell C c u u') :
    C.str.vcomp (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp β.two α.two))
      (laxSliceComp1 C c v u).cell = (laxSliceComp1 C c v' u').cell := by
  have key : C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two)
        (C.str.hcomp v.cell (C.str.id2 u.map))
      = C.str.vcomp (C.str.hcomp v'.cell (C.str.id2 u'.map))
        (C.str.hcomp (C.str.id2 Y.arrow) α.two) := by
    rw [← C.str.interchange, ← C.str.interchange, C.str.vcomp_id2, C.str.vcomp_id2,
      C.str.id2_vcomp, ← β.coh]
  have hA : HEq (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp β.two α.two))
      (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two) :=
    (heq_of_eq (C.str.hcomp_assoc (C.str.id2 Z.arrow) β.two α.two)).symm.trans
      (castEq_heq _ _ _)
  have hP : C.str.vcomp (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp β.two α.two))
        (castEq rfl (C.str.comp1_assoc Z.arrow v.map u.map)
          (C.str.hcomp v.cell (C.str.id2 u.map)))
      = C.str.vcomp (castEq rfl (C.str.comp1_assoc Z.arrow v'.map u'.map)
          (C.str.hcomp v'.cell (C.str.id2 u'.map))) (C.str.hcomp (C.str.id2 Y.arrow) α.two) := by
    apply eq_of_heq
    refine (vcomp_heq C rfl (C.str.comp1_assoc Z.arrow v.map u.map).symm
      (C.str.comp1_assoc Z.arrow v'.map u'.map).symm hA (castEq_heq _ _ _)).trans ?_
    refine (heq_of_eq key).trans ?_
    exact vcomp_heq C rfl rfl (C.str.comp1_assoc Z.arrow v'.map u'.map)
      (castEq_heq _ _ _).symm HEq.rfl
  dsimp only [laxSliceComp1]
  rw [← α.coh, ← C.str.vcomp_assoc, ← C.str.vcomp_assoc, hP]

def sHcomp {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z}
    {u u' : LaxSliceHom C c X Y} (β : LaxSliceTwoCell C c v v')
    (α : LaxSliceTwoCell C c u u') :
    LaxSliceTwoCell C c (laxSliceComp1 C c v u) (laxSliceComp1 C c v' u') :=
  ⟨C.str.hcomp β.two α.two, sHcomp_coh C c β α⟩

theorem sl_id1_comp1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceId1 C c Y) u = u := by
  apply sliceHom_ext C c
  · exact C.str.id1_comp1 u.map
  · dsimp only [laxSliceComp1, laxSliceId1]
    refine (vcomp_heq C rfl rfl (congrArg (C.str.comp1 Y.arrow) (C.str.id1_comp1 u.map))
      ((castEq_heq _ _ _).trans ((hcomp_heq C rfl (C.str.comp1_id1 Y.arrow) rfl rfl
        (castEq_heq _ _ _) HEq.rfl).trans (heq_of_eq (C.str.hcomp_id2 Y.arrow u.map))))
      HEq.rfl).trans ?_
    exact heq_of_eq (C.str.id2_vcomp u.cell)

theorem sl_comp1_id1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c u (laxSliceId1 C c X) = u := by
  apply sliceHom_ext C c
  · exact C.str.comp1_id1 u.map
  · dsimp only [laxSliceComp1, laxSliceId1]
    have h1 : HEq (C.str.hcomp u.cell (C.str.id2 (C.str.id1 X.dom))) u.cell :=
      (castEq_heq _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right u.cell))
    refine (vcomp_heq C rfl (C.str.comp1_id1 X.arrow)
      (congrArg (C.str.comp1 Y.arrow) (C.str.comp1_id1 u.map))
      ((castEq_heq _ _ _).trans h1) (castEq_heq _ _ _)).trans ?_
    exact heq_of_eq (C.str.vcomp_id2 u.cell)

theorem sl_assoc {X Y Z W : LaxSliceObj C c} (w : LaxSliceHom C c Z W)
    (v : LaxSliceHom C c Y Z) (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceComp1 C c w v) u =
      laxSliceComp1 C c w (laxSliceComp1 C c v u) := by
  apply sliceHom_ext C c
  · exact C.str.comp1_assoc w.map v.map u.map
  · have hI := C.str.interchange (C.str.hcomp w.cell (C.str.id2 v.map)) v.cell
      (C.str.id2 u.map) (C.str.id2 u.map)
    rw [C.str.id2_vcomp] at hI
    have hA := C.str.hcomp_assoc w.cell (C.str.id2 v.map) (C.str.id2 u.map)
    rw [C.str.hcomp_id2] at hA
    have hL : HEq (laxSliceComp1 C c (laxSliceComp1 C c w v) u).cell
        (C.str.vcomp (C.str.hcomp (C.str.vcomp (C.str.hcomp w.cell (C.str.id2 v.map)) v.cell)
          (C.str.id2 u.map)) u.cell) := by
      dsimp only [laxSliceComp1]
      refine vcomp_heq C rfl rfl (by simp only [C.str.comp1_assoc]) ?_ HEq.rfl
      refine (castEq_heq _ _ _).trans ?_
      refine hcomp_heq C rfl (C.str.comp1_assoc W.arrow w.map v.map).symm rfl rfl ?_ HEq.rfl
      exact vcomp_heq C rfl rfl (C.str.comp1_assoc W.arrow w.map v.map).symm
        (castEq_heq _ _ _) HEq.rfl
    have hR : HEq (laxSliceComp1 C c w (laxSliceComp1 C c v u)).cell
        (C.str.vcomp (C.str.vcomp (C.str.hcomp (C.str.hcomp w.cell (C.str.id2 v.map))
          (C.str.id2 u.map)) (C.str.hcomp v.cell (C.str.id2 u.map))) u.cell) := by
      dsimp only [laxSliceComp1]
      rw [← C.str.vcomp_assoc]
      refine vcomp_heq C rfl rfl (by simp only [C.str.comp1_assoc]) ?_ HEq.rfl
      refine vcomp_heq C rfl (C.str.comp1_assoc Z.arrow v.map u.map).symm
        (by simp only [C.str.comp1_assoc]) ?_ (castEq_heq _ _ _)
      exact (castEq_heq _ _ _).trans ((heq_of_eq hA).symm.trans (castEq_heq _ _ _))
    rw [hI] at hL
    exact hL.trans hR.symm

def sliceStruct :
    Strict2CatStruct (LaxSliceObj C c) (LaxSliceHom C c) (LaxSliceTwoCell C c) where
  id1 := laxSliceId1 C c
  comp1 := laxSliceComp1 C c
  id1_comp1 := sl_id1_comp1 C c
  comp1_id1 := sl_comp1_id1 C c
  comp1_assoc := sl_assoc C c
  id2 := sId2 C c
  vcomp := sVcomp C c
  id2_vcomp := fun α => sliceTwo_ext C c (C.str.id2_vcomp α.two)
  vcomp_id2 := fun α => sliceTwo_ext C c (C.str.vcomp_id2 α.two)
  vcomp_assoc := fun γ β α => sliceTwo_ext C c (C.str.vcomp_assoc γ.two β.two α.two)
  hcomp := sHcomp C c
  hcomp_id2 := fun g f => sliceTwo_ext C c (C.str.hcomp_id2 g.map f.map)
  interchange := fun β₂ β₁ α₂ α₁ =>
    sliceTwo_ext C c (C.str.interchange β₂.two β₁.two α₂.two α₁.two)
  hcomp_id1_left := fun {X Y f g} α => eq_of_heq ((castEq_heq _ _ _).trans
    (sliceTwo_heq C c (sl_id1_comp1 C c f) (sl_id1_comp1 C c g)
      ((castEq_heq _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_left α.two)))))
  hcomp_id1_right := fun {X Y f g} α => eq_of_heq ((castEq_heq _ _ _).trans
    (sliceTwo_heq C c (sl_comp1_id1 C c f) (sl_comp1_id1 C c g)
      ((castEq_heq _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right α.two)))))
  hcomp_assoc := fun {o1 o2 o3 o4 h h' g g' f f'} γ β α => eq_of_heq ((castEq_heq _ _ _).trans
    (sliceTwo_heq C c (sl_assoc C c h g f) (sl_assoc C c h' g' f')
      ((castEq_heq _ _ _).symm.trans
        (heq_of_eq (C.str.hcomp_assoc γ.two β.two α.two)))))

abbrev sliceCat : Strict2Cat.{u} :=
  ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, sliceStruct C c⟩

end Slice


-- The lax comma category `Id_C ⇓ Δ_c`

section Comma

variable (C : Strict2Cat.{u}) (c : C.Obj)

abbrev CObj := LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)

abbrev CHom (X Y : CObj C c) := LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y

abbrev CTwo {X Y : CObj C c} (u v : CHom C c X Y) :=
  LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v

def toObj (X : LaxSliceObj C c) : CObj C c := ⟨X.dom, PUnit.unit, X.arrow⟩

def ofObj (Y : CObj C c) : LaxSliceObj C c := ⟨Y.left, Y.hom⟩

def toHom {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    CHom C c (toObj C c X) (toObj C c Y) :=
  ⟨u.map, PUnit.unit, castEq (C.str.id1_comp1 X.arrow).symm rfl u.cell⟩

def ofHom {X Y : CObj C c} (w : CHom C c X Y) : LaxSliceHom C c (ofObj C c X) (ofObj C c Y) :=
  ⟨w.mapLeft, castEq (C.str.id1_comp1 X.hom) rfl w.cell⟩

theorem toHom_cell_heq {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    HEq (toHom C c u).cell u.cell :=
  castEq_heq (C.str.id1_comp1 X.arrow).symm rfl u.cell

theorem ofHom_cell_heq {X Y : CObj C c} (w : CHom C c X Y) :
    HEq (ofHom C c w).cell w.cell :=
  castEq_heq (C.str.id1_comp1 X.hom) rfl w.cell

theorem commaHom_ext {X Y : CObj C c} {u v : CHom C c X Y}
    (hl : u.mapLeft = v.mapLeft) (hc : HEq u.cell v.cell) : u = v := by
  obtain ⟨l1, r1, c1⟩ := u
  obtain ⟨l2, r2, c2⟩ := v
  change l1 = l2 at hl
  change HEq c1 c2 at hc
  cases r1
  cases r2
  subst hl
  obtain rfl := eq_of_heq hc
  rfl

theorem commaTwo_ext {X Y : CObj C c} {u v : CHom C c X Y} {θ θ' : CTwo C c u v}
    (h : θ.twoLeft = θ'.twoLeft) : θ = θ' := by
  obtain ⟨t1, r1, h1⟩ := θ
  obtain ⟨t2, r2, h2⟩ := θ'
  change t1 = t2 at h
  cases r1
  cases r2
  subst h
  rfl

theorem commaTwo_heq {X Y : CObj C c} {u u' v v' : CHom C c X Y} (eu : u = u') (ev : v = v')
    {θ : CTwo C c u v} {θ' : CTwo C c u' v'} (h : HEq θ.twoLeft θ'.twoLeft) : HEq θ θ' := by
  subst eu ev
  exact heq_of_eq (commaTwo_ext C c (eq_of_heq h))

theorem ofHom_toHom {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    ofHom C c (toHom C c u) = u :=
  sliceHom_ext C c rfl ((ofHom_cell_heq C c (toHom C c u)).trans (toHom_cell_heq C c u))

theorem toHom_ofHom {X Y : CObj C c} (w : CHom C c X Y) : toHom C c (ofHom C c w) = w :=
  commaHom_ext C c rfl ((toHom_cell_heq C c (ofHom C c w)).trans (ofHom_cell_heq C c w))

def mkCTwo {X Y : CObj C c} {u v : CHom C c X Y} (t : C.TwoCell u.mapLeft v.mapLeft)
    (h : C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) t) u.cell = v.cell) : CTwo C c u v :=
  ⟨t, PUnit.unit, h.trans ((C.str.vcomp_id2 v.cell).symm.trans
    (congrArg (C.str.vcomp v.cell) (C.str.hcomp_id2 (C.str.id1 c) X.hom).symm))⟩

theorem cTwo_coh {X Y : CObj C c} {u v : CHom C c X Y} (θ : CTwo C c u v) :
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) θ.twoLeft) u.cell = v.cell := by
  exact θ.coh.trans ((congrArg (C.str.vcomp v.cell) (C.str.hcomp_id2 (C.str.id1 c) X.hom)).trans
    (C.str.vcomp_id2 v.cell))

theorem simple_iff {X Y : CObj C c} {u v : CHom C c X Y} (t : C.TwoCell u.mapLeft v.mapLeft) :
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) t) (ofHom C c u).cell = (ofHom C c v).cell ↔
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) t) u.cell = v.cell :=
  eqIffOfHeq2 (vcomp_heq C (C.str.id1_comp1 X.hom).symm rfl rfl HEq.rfl
    (ofHom_cell_heq C c u)) (ofHom_cell_heq C c v)

theorem simple_to {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    (t : C.TwoCell u.map v.map) :
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) t) (toHom C c u).cell = (toHom C c v).cell ↔
    C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) t) u.cell = v.cell :=
  eqIffOfHeq2 (vcomp_heq C (C.str.id1_comp1 X.arrow) rfl rfl HEq.rfl
    (toHom_cell_heq C c u)) (toHom_cell_heq C c v)

def ofTwo {X Y : CObj C c} {u v : CHom C c X Y} (θ : CTwo C c u v) :
    LaxSliceTwoCell C c (ofHom C c u) (ofHom C c v) :=
  ⟨θ.twoLeft, (simple_iff C c θ.twoLeft).mpr (cTwo_coh C c θ)⟩

def toTwo {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y} (θ : LaxSliceTwoCell C c u v) :
    CTwo C c (toHom C c u) (toHom C c v) :=
  mkCTwo C c θ.two ((simple_to C c θ.two).mpr θ.coh)

def kId1 (X : CObj C c) : CHom C c X X := toHom C c (laxSliceId1 C c (ofObj C c X))

def kComp1 {X Y Z : CObj C c} (v : CHom C c Y Z) (u : CHom C c X Y) : CHom C c X Z :=
  toHom C c (laxSliceComp1 C c (ofHom C c v) (ofHom C c u))

def kId2 {X Y : CObj C c} (w : CHom C c X Y) : CTwo C c w w :=
  mkCTwo C c (C.str.id2 w.mapLeft) ((simple_iff C c _).mp (sId2 C c (ofHom C c w)).coh)

def kVcomp {X Y : CObj C c} {u v w : CHom C c X Y} (β : CTwo C c v w) (α : CTwo C c u v) :
    CTwo C c u w :=
  mkCTwo C c (C.str.vcomp β.twoLeft α.twoLeft)
    ((simple_iff C c _).mp (sVcomp C c (ofTwo C c β) (ofTwo C c α)).coh)

def kHcomp {X Y Z : CObj C c} {v v' : CHom C c Y Z} {u u' : CHom C c X Y}
    (β : CTwo C c v v') (α : CTwo C c u u') : CTwo C c (kComp1 C c v u) (kComp1 C c v' u') :=
  toTwo C c (sHcomp C c (ofTwo C c β) (ofTwo C c α))

theorem k_id1_comp1 {X Y : CObj C c} (f : CHom C c X Y) : kComp1 C c (kId1 C c Y) f = f := by
  have e1 : ofHom C c (kId1 C c Y) = laxSliceId1 C c (ofObj C c Y) :=
    ofHom_toHom C c (laxSliceId1 C c (ofObj C c Y))
  exact (congrArg (fun x => toHom C c (laxSliceComp1 C c x (ofHom C c f))) e1).trans
    ((congrArg (toHom C c) (sl_id1_comp1 C c (ofHom C c f))).trans (toHom_ofHom C c f))

theorem k_comp1_id1 {X Y : CObj C c} (f : CHom C c X Y) : kComp1 C c f (kId1 C c X) = f := by
  have e1 : ofHom C c (kId1 C c X) = laxSliceId1 C c (ofObj C c X) :=
    ofHom_toHom C c (laxSliceId1 C c (ofObj C c X))
  exact (congrArg (fun x => toHom C c (laxSliceComp1 C c (ofHom C c f) x)) e1).trans
    ((congrArg (toHom C c) (sl_comp1_id1 C c (ofHom C c f))).trans (toHom_ofHom C c f))

theorem k_assoc {X Y Z W : CObj C c} (h : CHom C c Z W) (g : CHom C c Y Z) (f : CHom C c X Y) :
    kComp1 C c (kComp1 C c h g) f = kComp1 C c h (kComp1 C c g f) := by
  have e1 : ofHom C c (kComp1 C c h g) = laxSliceComp1 C c (ofHom C c h) (ofHom C c g) :=
    ofHom_toHom C c (laxSliceComp1 C c (ofHom C c h) (ofHom C c g))
  have e2 : ofHom C c (kComp1 C c g f) = laxSliceComp1 C c (ofHom C c g) (ofHom C c f) :=
    ofHom_toHom C c (laxSliceComp1 C c (ofHom C c g) (ofHom C c f))
  exact (congrArg (fun x => toHom C c (laxSliceComp1 C c x (ofHom C c f))) e1).trans
    ((congrArg (toHom C c) (sl_assoc C c (ofHom C c h) (ofHom C c g) (ofHom C c f))).trans
      (congrArg (fun x => toHom C c (laxSliceComp1 C c (ofHom C c h) x)) e2).symm)

def commaStruct : Strict2CatStruct (LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c))
    (LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c))
    (LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c)) where
  id1 := kId1 C c
  comp1 := kComp1 C c
  id1_comp1 := k_id1_comp1 C c
  comp1_id1 := k_comp1_id1 C c
  comp1_assoc := k_assoc C c
  id2 := kId2 C c
  vcomp := kVcomp C c
  id2_vcomp := fun α => commaTwo_ext C c (C.str.id2_vcomp α.twoLeft)
  vcomp_id2 := fun α => commaTwo_ext C c (C.str.vcomp_id2 α.twoLeft)
  vcomp_assoc := fun γ β α =>
    commaTwo_ext C c (C.str.vcomp_assoc γ.twoLeft β.twoLeft α.twoLeft)
  hcomp := kHcomp C c
  hcomp_id2 := fun g f => commaTwo_ext C c (C.str.hcomp_id2 g.mapLeft f.mapLeft)
  interchange := fun β₂ β₁ α₂ α₁ =>
    commaTwo_ext C c (C.str.interchange β₂.twoLeft β₁.twoLeft α₂.twoLeft α₁.twoLeft)
  hcomp_id1_left := fun {X Y f g} α => eq_of_heq ((castEq_heq _ _ _).trans
    (commaTwo_heq C c (k_id1_comp1 C c f) (k_id1_comp1 C c g)
      ((castEq_heq _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_left α.twoLeft)))))
  hcomp_id1_right := fun {X Y f g} α => eq_of_heq ((castEq_heq _ _ _).trans
    (commaTwo_heq C c (k_comp1_id1 C c f) (k_comp1_id1 C c g)
      ((castEq_heq _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right α.twoLeft)))))
  hcomp_assoc := fun {o1 o2 o3 o4 h h' g g' f f'} γ β α =>
    eq_of_heq ((castEq_heq _ _ _).trans
      (commaTwo_heq C c (k_assoc C c h g f) (k_assoc C c h' g' f')
        ((castEq_heq _ _ _).symm.trans
          (heq_of_eq (C.str.hcomp_assoc γ.twoLeft β.twoLeft α.twoLeft)))))

abbrev commaCat : Strict2Cat.{u} :=
  ⟨LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c),
   LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c),
   LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c), commaStruct C c⟩

theorem isoTo_comp1 {X Y Z : LaxSliceObj C c} (g : LaxSliceHom C c Y Z)
    (f : LaxSliceHom C c X Y) :
    toHom C c (laxSliceComp1 C c g f) = kComp1 C c (toHom C c g) (toHom C c f) :=
  (congrArg (fun x => toHom C c (laxSliceComp1 C c x f)) (ofHom_toHom C c g)).symm.trans
    (congrArg (fun x => toHom C c (laxSliceComp1 C c (ofHom C c (toHom C c g)) x))
      (ofHom_toHom C c f)).symm

def isoTo : Strict2Functor (sliceCat C c) (commaCat C c) where
  mapObj := toObj C c
  mapHom := toHom C c
  map_id1 _ := rfl
  map_comp1 g f := isoTo_comp1 C c g f
  mapTwo := toTwo C c
  map_id2 _ := commaTwo_ext C c rfl
  map_vcomp _ _ := commaTwo_ext C c rfl
  map_hcomp {a b d g g' f f'} β α := by
    apply eq_of_heq
    exact (castEq_heq _ _ _).trans
      (commaTwo_heq C c (isoTo_comp1 C c g f) (isoTo_comp1 C c g' f') HEq.rfl)

def isoOf : Strict2Functor (commaCat C c) (sliceCat C c) where
  mapObj := ofObj C c
  mapHom := ofHom C c
  map_id1 X := ofHom_toHom C c (laxSliceId1 C c (ofObj C c X))
  map_comp1 g f := ofHom_toHom C c (laxSliceComp1 C c (ofHom C c g) (ofHom C c f))
  mapTwo := ofTwo C c
  map_id2 _ := sliceTwo_ext C c rfl
  map_vcomp _ _ := sliceTwo_ext C c rfl
  map_hcomp {a b d g g' f f'} β α := eq_of_heq ((castEq_heq _ _ _).trans
    (sliceTwo_heq C c (ofHom_toHom C c (laxSliceComp1 C c (ofHom C c g) (ofHom C c f)))
      (ofHom_toHom C c (laxSliceComp1 C c (ofHom C c g') (ofHom C c f'))) HEq.rfl))

def iso : Strict2Iso (sliceCat C c) (commaCat C c) where
  toFun := isoTo C c
  invFun := isoOf C c
  left_inv := functorExt2 (sliceCat C c) (fun _ => rfl)
    (fun f => heq_of_eq (ofHom_toHom C c f))
    (fun _ => sliceTwo_heq C c (ofHom_toHom C c _) (ofHom_toHom C c _) HEq.rfl)
  right_inv := functorExt2 (commaCat C c) (fun _ => rfl)
    (fun f => heq_of_eq (toHom_ofHom C c f))
    (fun _ => commaTwo_heq C c (toHom_ofHom C c _) (toHom_ofHom C c _) HEq.rfl)

end Comma

-- Universal property: lax cones

section Cone

variable (C : Strict2Cat.{u}) (c : C.Obj)

def forgetF (X : Strict2Cat.{u}) (K : Strict2Functor X (sliceCat C c)) :
    Strict2Functor X C where
  mapObj x := LaxSliceObj.dom (K.mapObj x)
  mapHom h := LaxSliceHom.map (K.mapHom h)
  map_id1 a := congrArg LaxSliceHom.map (K.map_id1 a)
  map_comp1 g f := congrArg LaxSliceHom.map (K.map_comp1 g f)
  mapTwo θ := LaxSliceTwoCell.two (K.mapTwo θ)
  map_id2 f := congrArg LaxSliceTwoCell.two (K.map_id2 f)
  map_vcomp β α := congrArg LaxSliceTwoCell.two (K.map_vcomp β α)
  map_hcomp {a b d g g' f f'} β α := by
    apply eq_of_heq
    refine (castEq_heq _ _ _).trans ?_
    refine (castEq_two_heq C c (K.map_comp1 g f) (K.map_comp1 g' f')
      (K.mapTwo (X.str.hcomp β α))).symm.trans ?_
    exact heq_of_eq (congrArg LaxSliceTwoCell.two (K.map_hcomp β α))

def coneOf (X : Strict2Cat.{u}) (K : Strict2Functor X (sliceCat C c)) :
    LaxCone X C c (forgetF C c X K) where
  leg x := LaxSliceObj.arrow (K.mapObj x)
  cell h := LaxSliceHom.cell (K.mapHom h)
  cell_id1 x := by
    apply eq_of_heq
    refine (castEq_heq _ _ _).trans ((sliceHom_cell_heq C c (K.map_id1 x)).trans ?_)
    exact castEq_heq rfl (C.str.comp1_id1 (LaxSliceObj.arrow (K.mapObj x))).symm
      (C.str.id2 (LaxSliceObj.arrow (K.mapObj x)))
  cell_comp1 k h := by
    apply eq_of_heq
    refine (castEq_heq _ _ _).trans ?_
    exact sliceHom_cell_heq C c (K.map_comp1 k h)
  cell_two θ := LaxSliceTwoCell.coh (K.mapTwo θ)

def toCone (X : Strict2Cat.{u}) (K : Strict2Functor X (sliceCat C c)) :
    (F : Strict2Functor X C) × LaxCone X C c F :=
  ⟨forgetF C c X K, coneOf C c X K⟩

theorem ofCone_comp1 (X : Strict2Cat.{u}) (P : (F : Strict2Functor X C) × LaxCone X C c F)
    {x y z : X.Obj} (k : X.Hom y z) (h : X.Hom x y) :
    (⟨P.1.mapHom (X.str.comp1 k h), P.2.cell (X.str.comp1 k h)⟩ :
      LaxSliceHom C c ⟨P.1.mapObj x, P.2.leg x⟩ ⟨P.1.mapObj z, P.2.leg z⟩) =
    laxSliceComp1 C c (⟨P.1.mapHom k, P.2.cell k⟩ :
        LaxSliceHom C c ⟨P.1.mapObj y, P.2.leg y⟩ ⟨P.1.mapObj z, P.2.leg z⟩)
      (⟨P.1.mapHom h, P.2.cell h⟩ :
        LaxSliceHom C c ⟨P.1.mapObj x, P.2.leg x⟩ ⟨P.1.mapObj y, P.2.leg y⟩) :=
  sliceHom_ext C c (P.1.map_comp1 k h)
    ((castEq_heq _ _ _).symm.trans (heq_of_eq (P.2.cell_comp1 k h)))

def ofCone (X : Strict2Cat.{u}) (P : (F : Strict2Functor X C) × LaxCone X C c F) :
    Strict2Functor X (sliceCat C c) where
  mapObj x := (⟨P.1.mapObj x, P.2.leg x⟩ : LaxSliceObj C c)
  mapHom {x y} h := (⟨P.1.mapHom h, P.2.cell h⟩ :
    LaxSliceHom C c ⟨P.1.mapObj x, P.2.leg x⟩ ⟨P.1.mapObj y, P.2.leg y⟩)
  map_id1 x := sliceHom_ext C c (P.1.map_id1 x)
    (((castEq_heq _ _ _).symm.trans (heq_of_eq (P.2.cell_id1 x))).trans
      (castEq_heq rfl (C.str.comp1_id1 (P.2.leg x)).symm (C.str.id2 (P.2.leg x))).symm)
  map_comp1 k h := ofCone_comp1 C c X P k h
  mapTwo {x y f g} θ := (⟨P.1.mapTwo θ, P.2.cell_two θ⟩ :
    LaxSliceTwoCell C c (⟨P.1.mapHom f, P.2.cell f⟩ :
      LaxSliceHom C c ⟨P.1.mapObj x, P.2.leg x⟩ ⟨P.1.mapObj y, P.2.leg y⟩)
      ⟨P.1.mapHom g, P.2.cell g⟩)
  map_id2 f := sliceTwo_ext C c (P.1.map_id2 f)
  map_vcomp β α := sliceTwo_ext C c (P.1.map_vcomp β α)
  map_hcomp {a b d g g' f f'} β α := eq_of_heq ((castEq_heq _ _ _).trans
    (sliceTwo_heq C c (ofCone_comp1 C c X P g f) (ofCone_comp1 C c X P g' f')
      ((castEq_heq _ _ _).symm.trans (heq_of_eq (P.1.map_hcomp β α)))))

end Cone

-- Locally discrete collapse

theorem part3 (C : Strict2Cat.{u}) (c : C.Obj) (hd : IsLocallyDiscrete C) :
    IsLocallyDiscrete (sliceCat C c) ∧
      ∀ (X Y : LaxSliceObj C c),
        ∃ (toStrict : LaxSliceHom C c X Y → StrictSliceHom C c X Y)
          (ofStrict : StrictSliceHom C c X Y → LaxSliceHom C c X Y),
          (∀ u, ofStrict (toStrict u) = u) ∧
          (∀ s, toStrict (ofStrict s) = s) ∧
          (∀ u, (toStrict u).map = u.map) := by
  refine ⟨⟨fun {X Y} {u v} θ => ?_, fun {X Y} {u v} α β => ?_⟩, fun X Y => ?_⟩
  · have hm : LaxSliceHom.map u = LaxSliceHom.map v := hd.1 (LaxSliceTwoCell.two θ)
    apply sliceHom_ext C c hm
    exact heq_two_disc C hd (congrArg (C.str.comp1 (LaxSliceObj.arrow Y)) hm)
      (LaxSliceHom.cell u) (LaxSliceHom.cell v)
  · exact sliceTwo_ext C c (hd.2 _ _)
  · refine ⟨fun u => ⟨u.map, (hd.1 u.cell).symm⟩,
      fun s => ⟨s.map, castEq rfl s.comm.symm (C.str.id2 X.arrow)⟩,
      fun u => ?_, fun s => rfl, fun u => rfl⟩
    exact sliceHom_ext C c rfl (heq_of_eq (hd.2 _ _))

-- A concrete separating example

inductive M4 : Type
  | e
  | p
  | q
  | z

def m4mul : M4 → M4 → M4
  | M4.e, x => x
  | x, M4.e => x
  | _, _ => M4.z

def m4b : M4 → M4 → Bool
  | M4.e, M4.e => true
  | M4.p, M4.p => true
  | M4.q, M4.q => true
  | M4.z, M4.z => true
  | M4.p, M4.q => true
  | _, _ => false

theorem m4_refl (f : M4) : m4b f f = true := by
  cases f <;> rfl

theorem m4_trans (f g h : M4) (h1 : m4b g h = true) (h2 : m4b f g = true) :
    m4b f h = true := by
  revert h1 h2
  cases f <;> cases g <;> cases h <;> decide

theorem m4_mono (g g' f f' : M4) (h1 : m4b g g' = true) (h2 : m4b f f' = true) :
    m4b (m4mul g f) (m4mul g' f') = true := by
  revert h1 h2
  cases g <;> cases g' <;> cases f <;> cases f' <;> decide

theorem m4_comp1_id1 (f : M4) : m4mul f M4.e = f := by
  cases f <;> rfl

theorem m4_assoc (h g f : M4) : m4mul (m4mul h g) f = m4mul h (m4mul g f) := by
  cases h <;> cases g <;> cases f <;> rfl

theorem pliftEq2 {P : Prop} (x y : PLift P) : x = y := by
  cases x
  cases y
  rfl

def W4 : Strict2Cat.{0} where
  Obj := PUnit
  Hom _ _ := M4
  TwoCell f g := PLift (m4b f g = true)
  str :=
    { id1 := fun _ => M4.e
      comp1 := fun g f => m4mul g f
      id1_comp1 := fun _ => rfl
      comp1_id1 := fun f => m4_comp1_id1 f
      comp1_assoc := fun h g f => m4_assoc h g f
      id2 := fun f => PLift.up (m4_refl f)
      vcomp := fun β α => PLift.up (m4_trans _ _ _ β.down α.down)
      id2_vcomp := fun _ => pliftEq2 _ _
      vcomp_id2 := fun _ => pliftEq2 _ _
      vcomp_assoc := fun _ _ _ => pliftEq2 _ _
      hcomp := fun β α => PLift.up (m4_mono _ _ _ _ β.down α.down)
      hcomp_id2 := fun _ _ => pliftEq2 _ _
      interchange := fun _ _ _ _ => pliftEq2 _ _
      hcomp_id1_left := fun _ => pliftEq2 _ _
      hcomp_id1_right := fun _ => pliftEq2 _ _
      hcomp_assoc := fun _ _ _ => pliftEq2 _ _ }

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_68728.main := by
  refine ⟨fun C c => ?_, ?_⟩
  · refine ⟨Sol.sliceStruct C c, ?_⟩
    intro S2
    exact ⟨rfl, fun v u => rfl, fun u => rfl, fun β α => rfl, fun β α => HEq.rfl,
      ⟨Sol.commaStruct C c, ⟨Sol.iso C c⟩⟩,
      fun X => ⟨Sol.toCone C c X, Sol.ofCone C c X, fun K => rfl, fun P => rfl⟩,
      Sol.part3 C c⟩
  · refine ⟨Sol.W4, PUnit.unit, ⟨PUnit.unit, Sol.M4.p⟩, ⟨PUnit.unit, Sol.M4.q⟩,
      ⟨⟨Sol.M4.e, PLift.up rfl⟩⟩, ?_, ?_, ⟨⟨Sol.M4.e, PLift.up rfl⟩⟩, ?_⟩
    · intro s
      obtain ⟨m, hm⟩ := s
      cases m <;> cases hm
    · intro o
      obtain ⟨m, ⟨h⟩⟩ := o
      cases m <;> cases h
    · intro o
      obtain ⟨m, ⟨h⟩⟩ := o
      cases m <;> cases h
