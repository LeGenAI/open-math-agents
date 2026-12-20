import OMAStatements.S_mo_475869

namespace Sol
open OMA.S_mo_475869

universe u v w

section Adj
variable {C : Cat.{u}} {D : Cat.{v}} {L : CatFunctor D C} {R : CatFunctor C D}

theorem unit_nat (adj : CatAdjunction L R) {X Y : D.Obj} (f : D.Hom X Y) :
    D.comp f (adj.unit.app Y) = D.comp (adj.unit.app X) (R.map (L.map f)) :=
  adj.unit.naturality f

theorem counit_nat (adj : CatAdjunction L R) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (L.map (R.map f)) (adj.counit.app Y) = C.comp (adj.counit.app X) f :=
  adj.counit.naturality f

theorem transpose_inv (adj : CatAdjunction L R) {X : D.Obj} {Y : C.Obj}
    (f : D.Hom X (R.obj Y)) :
    D.comp (adj.unit.app X) (R.map (C.comp (L.map f) (adj.counit.app Y))) = f := by
  refine Eq.trans (b := D.comp (adj.unit.app X) (D.comp (R.map (L.map f)) (R.map (adj.counit.app Y)))) ?_ ?_
  · exact congrArg (D.comp (adj.unit.app X)) (R.map_comp (L.map f) (adj.counit.app Y))
  refine Eq.trans (b := D.comp (D.comp (adj.unit.app X) (R.map (L.map f))) (R.map (adj.counit.app Y))) ?_ ?_
  · exact (D.assoc _ _ _).symm
  refine Eq.trans (b := D.comp (D.comp f (adj.unit.app (R.obj Y))) (R.map (adj.counit.app Y))) ?_ ?_
  · exact congrArg (fun k => D.comp k (R.map (adj.counit.app Y))) (unit_nat adj f).symm
  refine Eq.trans (b := D.comp f (D.comp (adj.unit.app (R.obj Y)) (R.map (adj.counit.app Y)))) ?_ ?_
  · exact D.assoc _ _ _
  refine Eq.trans (b := D.comp f (D.id (R.obj Y))) ?_ ?_
  · exact congrArg (D.comp f) (adj.right_triangle Y)
  exact D.comp_id f

theorem transpose_comp (adj : CatAdjunction L R) {W : D.Obj} {P X : C.Obj}
    (h : D.Hom W (R.obj P)) (p : C.Hom P X) :
    C.comp (C.comp (L.map h) (adj.counit.app P)) p =
      C.comp (L.map (D.comp h (R.map p))) (adj.counit.app X) := by
  refine Eq.trans (b := C.comp (L.map h) (C.comp (adj.counit.app P) p)) ?_ ?_
  · exact C.assoc _ _ _
  refine Eq.trans (b := C.comp (L.map h) (C.comp (L.map (R.map p)) (adj.counit.app X))) ?_ ?_
  · exact congrArg (C.comp (L.map h)) (counit_nat adj p).symm
  refine Eq.trans (b := C.comp (C.comp (L.map h) (L.map (R.map p))) (adj.counit.app X)) ?_ ?_
  · exact (C.assoc _ _ _).symm
  exact congrArg (fun k => C.comp k (adj.counit.app X)) (L.map_comp h (R.map p)).symm

theorem unitR_comp (adj : CatAdjunction L R) {W : D.Obj} {P X : C.Obj}
    (h : C.Hom (L.obj W) P) (p : C.Hom P X) :
    D.comp (D.comp (adj.unit.app W) (R.map h)) (R.map p) =
      D.comp (adj.unit.app W) (R.map (C.comp h p)) :=
  (D.assoc _ _ _).trans (congrArg (D.comp (adj.unit.app W)) (R.map_comp h p).symm)

theorem radj_terminal (adj : CatAdjunction L R) : PreservesTerminal R := by
  intro T hT X
  refine ⟨?_, fun f g => ?_⟩
  · obtain ⟨k⟩ := (hT (L.obj X)).1
    exact ⟨D.comp (adj.unit.app X) (R.map k)⟩
  · refine Eq.trans (b := D.comp (adj.unit.app X) (R.map (C.comp (L.map f) (adj.counit.app T)))) ?_ ?_
    · exact (transpose_inv adj f).symm
    refine Eq.trans (b := D.comp (adj.unit.app X) (R.map (C.comp (L.map g) (adj.counit.app T)))) ?_ ?_
    · exact congrArg (fun k => D.comp (adj.unit.app X) (R.map k)) ((hT (L.obj X)).2 _ _)
    exact transpose_inv adj g

theorem radj_pullbacks (adj : CatAdjunction L R) : PreservesPullbacks R := by
  intro P X Y Z p1 p2 f g hpb
  obtain ⟨hc, hu⟩ := hpb
  refine ⟨(R.map_comp p1 f).symm.trans ((congrArg R.map hc).trans (R.map_comp p2 g)), ?_⟩
  intro W u v huv
  have hu' : C.comp (C.comp (L.map u) (adj.counit.app X)) f =
      C.comp (C.comp (L.map v) (adj.counit.app Y)) g := by
    refine Eq.trans (b := C.comp (L.map (D.comp u (R.map f))) (adj.counit.app Z)) ?_ ?_
    · exact transpose_comp adj u f
    refine Eq.trans (b := C.comp (L.map (D.comp v (R.map g))) (adj.counit.app Z)) ?_ ?_
    · exact congrArg (fun k => C.comp (L.map k) (adj.counit.app Z)) huv
    exact (transpose_comp adj v g).symm
  obtain ⟨⟨h, hh1, hh2⟩, huniq⟩ := hu (L.obj W) _ _ hu'
  refine ⟨⟨D.comp (adj.unit.app W) (R.map h), ?_, ?_⟩, ?_⟩
  · refine Eq.trans (b := D.comp (adj.unit.app W) (R.map (C.comp h p1))) ?_ ?_
    · exact unitR_comp adj h p1
    refine Eq.trans (b := D.comp (adj.unit.app W) (R.map (C.comp (L.map u) (adj.counit.app X)))) ?_ ?_
    · exact congrArg (fun k => D.comp (adj.unit.app W) (R.map k)) hh1
    exact transpose_inv adj u
  · refine Eq.trans (b := D.comp (adj.unit.app W) (R.map (C.comp h p2))) ?_ ?_
    · exact unitR_comp adj h p2
    refine Eq.trans (b := D.comp (adj.unit.app W) (R.map (C.comp (L.map v) (adj.counit.app Y)))) ?_ ?_
    · exact congrArg (fun k => D.comp (adj.unit.app W) (R.map k)) hh2
    exact transpose_inv adj v
  · intro h1 h2 e1 e2 e3 e4
    have k1 : C.comp (L.map h1) (adj.counit.app P) = C.comp (L.map h2) (adj.counit.app P) := by
      refine huniq _ _ ?_ ?_ ?_ ?_
      · exact (transpose_comp adj h1 p1).trans
          (congrArg (fun k => C.comp (L.map k) (adj.counit.app X)) e1)
      · exact (transpose_comp adj h1 p2).trans
          (congrArg (fun k => C.comp (L.map k) (adj.counit.app Y)) e2)
      · exact (transpose_comp adj h2 p1).trans
          (congrArg (fun k => C.comp (L.map k) (adj.counit.app X)) e3)
      · exact (transpose_comp adj h2 p2).trans
          (congrArg (fun k => C.comp (L.map k) (adj.counit.app Y)) e4)
    refine Eq.trans (b := D.comp (adj.unit.app W) (R.map (C.comp (L.map h1) (adj.counit.app P)))) ?_ ?_
    · exact (transpose_inv adj h1).symm
    refine Eq.trans (b := D.comp (adj.unit.app W) (R.map (C.comp (L.map h2) (adj.counit.app P)))) ?_ ?_
    · exact congrArg (fun k => D.comp (adj.unit.app W) (R.map k)) k1
    exact transpose_inv adj h2

end Adj

theorem comp_term {A : Cat.{u}} {B : Cat.{v}} {Cc : Cat.{w}} {F : CatFunctor A B}
    {G : CatFunctor B Cc} (hF : PreservesTerminal F) (hG : PreservesTerminal G) :
    PreservesTerminal (compFunctor G F) := by
  intro T hT
  exact hG (F.obj T) (hF T hT)

theorem comp_pb {A : Cat.{u}} {B : Cat.{v}} {Cc : Cat.{w}} {F : CatFunctor A B}
    {G : CatFunctor B Cc} (hF : PreservesPullbacks F) (hG : PreservesPullbacks G) :
    PreservesPullbacks (compFunctor G F) := by
  intro P X Y Z p1 p2 f g h
  exact hG (F.map p1) (F.map p2) (F.map f) (F.map g) (hF p1 p2 f g h)

theorem part1 {E : Cat.{u}} {S : Cat.{v}} (t : GeomMorphism E S) :
    PreservesTerminal (shapeCatMonad t).endofunctor ∧
      PreservesPullbacks (shapeCatMonad t).endofunctor :=
  ⟨comp_term t.invImg_preserves_terminal (radj_terminal t.adj),
    comp_pb t.invImg_preserves_pullbacks (radj_pullbacks t.adj)⟩

section EM
variable {S : Cat.{u}}

theorem em_ext {M : CatMonad S} {A B : EMObj M} (f g : (EMCat M).Hom A B)
    (h : EMHom.hom f = EMHom.hom g) : f = g := by
  obtain ⟨a, ha⟩ := f
  obtain ⟨b, hb⟩ := g
  change a = b at h
  subst h
  rfl

theorem free_pres_terminal (T : LexMonad S) : PreservesTerminal (emFree T.monad) := by
  intro X hX A
  have hTX : IsTerminal S (T.monad.endofunctor.obj X) := T.preserves_terminal X hX
  obtain ⟨k⟩ := (hTX (EMObj.carrier A)).1
  refine ⟨⟨(⟨k, (hTX _).2 _ _⟩ : EMHom T.monad A ((emFree T.monad).obj X))⟩, fun f g => ?_⟩
  apply em_ext
  exact (hTX (EMObj.carrier A)).2 _ _

theorem free_aux {M : CatMonad S} {W : EMObj M} {P X : S.Obj}
    (h : S.Hom W.carrier (M.endofunctor.obj P)) (p : S.Hom P X)
    (u : EMHom M W ((emFree M).obj X))
    (hh : S.comp h (M.endofunctor.map p) = u.hom) :
    S.comp (S.comp (M.endofunctor.map h) (M.mult.app P)) (M.endofunctor.map p) =
      S.comp W.act u.hom := by
  refine Eq.trans (b := S.comp (M.endofunctor.map h) (S.comp (M.mult.app P) (M.endofunctor.map p))) ?_ ?_
  · exact S.assoc _ _ _
  refine Eq.trans (b := S.comp (M.endofunctor.map h) (S.comp (M.endofunctor.map (M.endofunctor.map p)) (M.mult.app X))) ?_ ?_
  · exact congrArg (S.comp (M.endofunctor.map h)) (M.mult.naturality p).symm
  refine Eq.trans (b := S.comp (S.comp (M.endofunctor.map h) (M.endofunctor.map (M.endofunctor.map p))) (M.mult.app X)) ?_ ?_
  · exact (S.assoc _ _ _).symm
  refine Eq.trans (b := S.comp (M.endofunctor.map (S.comp h (M.endofunctor.map p))) (M.mult.app X)) ?_ ?_
  · exact congrArg (fun k => S.comp k (M.mult.app X)) (M.endofunctor.map_comp h (M.endofunctor.map p)).symm
  refine Eq.trans (b := S.comp (M.endofunctor.map u.hom) (M.mult.app X)) ?_ ?_
  · exact congrArg (fun k => S.comp (M.endofunctor.map k) (M.mult.app X)) hh
  exact u.comm.symm

theorem free_pres_pullbacks (T : LexMonad S) : PreservesPullbacks (emFree T.monad) := by
  intro P X Y Z p1 p2 f g hpb
  obtain ⟨hc, hu⟩ := T.preserves_pullbacks p1 p2 f g hpb
  refine ⟨?_, ?_⟩
  · apply em_ext
    exact hc
  · intro W u v huv
    have huv' : S.comp (EMHom.hom u) (T.monad.endofunctor.map f) =
        S.comp (EMHom.hom v) (T.monad.endofunctor.map g) := congrArg EMHom.hom huv
    obtain ⟨⟨h, hh1, hh2⟩, huniq⟩ := hu (EMObj.carrier W) (EMHom.hom u) (EMHom.hom v) huv'
    have hcomm : S.comp (EMObj.act W) h =
        S.comp (T.monad.endofunctor.map h) (T.monad.mult.app P) := by
      have hcond : S.comp (S.comp (EMObj.act W) (EMHom.hom u)) (T.monad.endofunctor.map f) =
          S.comp (S.comp (EMObj.act W) (EMHom.hom v)) (T.monad.endofunctor.map g) :=
        (S.assoc _ _ _).trans ((congrArg (S.comp (EMObj.act W)) huv').trans (S.assoc _ _ _).symm)
      refine (hu _ _ _ hcond).2 _ _ ?_ ?_ ?_ ?_
      · exact (S.assoc _ _ _).trans (congrArg (S.comp (EMObj.act W)) hh1)
      · exact (S.assoc _ _ _).trans (congrArg (S.comp (EMObj.act W)) hh2)
      · exact free_aux h p1 u hh1
      · exact free_aux h p2 v hh2
    refine ⟨⟨(⟨h, hcomm⟩ : EMHom T.monad W ((emFree T.monad).obj P)), ?_, ?_⟩, ?_⟩
    · apply em_ext
      exact hh1
    · apply em_ext
      exact hh2
    · intro h1 h2 e1 e2 e3 e4
      apply em_ext
      have e1' : S.comp (EMHom.hom h1) (T.monad.endofunctor.map p1) = EMHom.hom u :=
        congrArg EMHom.hom e1
      have e2' : S.comp (EMHom.hom h1) (T.monad.endofunctor.map p2) = EMHom.hom v :=
        congrArg EMHom.hom e2
      have e3' : S.comp (EMHom.hom h2) (T.monad.endofunctor.map p1) = EMHom.hom u :=
        congrArg EMHom.hom e3
      have e4' : S.comp (EMHom.hom h2) (T.monad.endofunctor.map p2) = EMHom.hom v :=
        congrArg EMHom.hom e4
      exact huniq _ _ e1' e2' e3' e4'

def emAdj (M : CatMonad S) : CatAdjunction (emFree M) (emForget M) where
  unit := { app := fun X => M.unit.app X, naturality := fun f => M.unit.naturality f }
  counit :=
    { app := fun A => (⟨EMObj.act A, (EMObj.act_mult A).symm⟩ :
        EMHom M ((emFree M).obj (EMObj.carrier A)) A)
      naturality := fun f => by
        apply em_ext
        exact (EMHom.comm f).symm }
  left_triangle := fun X => by
    apply em_ext
    exact M.right_unit X
  right_triangle := fun A => EMObj.act_unit A

def emGeom (T : LexMonad S) : GeomMorphism (EMCat T.monad) S where
  invImg := emFree T.monad
  dirImg := emForget T.monad
  adj := emAdj T.monad
  invImg_preserves_terminal := free_pres_terminal T
  invImg_preserves_pullbacks := free_pres_pullbacks T

theorem part2 (T : LexMonad S) :
    ∃ g : GeomMorphism (EMCat T.monad) S,
      g.invImg = emFree T.monad ∧ g.dirImg = emForget T.monad ∧ shapeCatMonad g = T.monad :=
  ⟨emGeom T, rfl, rfl, rfl⟩

end EM

section K
variable {E : Cat.{u}} {S : Cat.{v}}

theorem Kmult (t : GeomMorphism E S) (e : E.Obj) :
    S.comp (t.dirImg.map (t.invImg.map (t.dirImg.map (t.adj.counit.app e))))
        (t.dirImg.map (t.adj.counit.app e)) =
      S.comp (t.dirImg.map (t.adj.counit.app (t.invImg.obj (t.dirImg.obj e))))
        (t.dirImg.map (t.adj.counit.app e)) :=
  (t.dirImg.map_comp _ _).symm.trans
    ((congrArg t.dirImg.map (t.adj.counit.naturality (t.adj.counit.app e))).trans
      (t.dirImg.map_comp _ _))

theorem Kcomm (t : GeomMorphism E S) {e e' : E.Obj} (h : E.Hom e e') :
    S.comp (t.dirImg.map (t.adj.counit.app e)) (t.dirImg.map h) =
      S.comp (t.dirImg.map (t.invImg.map (t.dirImg.map h))) (t.dirImg.map (t.adj.counit.app e')) :=
  (t.dirImg.map_comp _ _).symm.trans
    ((congrArg t.dirImg.map (t.adj.counit.naturality h).symm).trans (t.dirImg.map_comp _ _))

def Kobj (t : GeomMorphism E S) (e : E.Obj) : EMObj (shapeCatMonad t) where
  carrier := t.dirImg.obj e
  act := t.dirImg.map (t.adj.counit.app e)
  act_unit := t.adj.right_triangle e
  act_mult := Kmult t e

def compK (t : GeomMorphism E S) : CatFunctor E (EMCat (shapeCatMonad t)) where
  obj := fun e => Kobj t e
  map := fun {e e'} h =>
    (⟨t.dirImg.map h, Kcomm t h⟩ : EMHom (shapeCatMonad t) (Kobj t e) (Kobj t e'))
  map_id := fun e => by
    apply em_ext
    exact t.dirImg.map_id e
  map_comp := fun f g => by
    apply em_ext
    exact t.dirImg.map_comp f g

theorem part3a (t : GeomMorphism E S) :
    ∃ K : CatFunctor E (EMCat (shapeCatMonad t)),
      compFunctor (emForget (shapeCatMonad t)) K = t.dirImg ∧
      compFunctor K t.invImg = emFree (shapeCatMonad t) :=
  ⟨compK t, rfl, rfl⟩

end K

section Conn
variable {S : Cat.{u}}

theorem mult_eq_inv (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) (X : S.Obj) :
    M.mult.app X = ι.app (M.endofunctor.obj X) := by
  refine Eq.trans (b := S.comp (S.id (M.endofunctor.obj (M.endofunctor.obj X))) (M.mult.app X)) ?_ ?_
  · exact (S.id_comp _).symm
  refine Eq.trans (b := S.comp (S.comp (ι.app (M.endofunctor.obj X)) (M.unit.app (M.endofunctor.obj X))) (M.mult.app X)) ?_ ?_
  · exact congrArg (fun k => S.comp k (M.mult.app X)) (h2 (M.endofunctor.obj X)).symm
  refine Eq.trans (b := S.comp (ι.app (M.endofunctor.obj X)) (S.comp (M.unit.app (M.endofunctor.obj X)) (M.mult.app X))) ?_ ?_
  · exact S.assoc _ _ _
  refine Eq.trans (b := S.comp (ι.app (M.endofunctor.obj X)) (S.id (M.endofunctor.obj X))) ?_ ?_
  · exact congrArg (S.comp (ι.app (M.endofunctor.obj X))) (M.left_unit X)
  exact S.comp_id _

theorem act_eq_inv (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) (A : EMObj M) :
    A.act = ι.app A.carrier := by
  refine Eq.trans (b := S.comp (S.id (M.endofunctor.obj A.carrier)) A.act) ?_ ?_
  · exact (S.id_comp _).symm
  refine Eq.trans (b := S.comp (S.comp (ι.app A.carrier) (M.unit.app A.carrier)) A.act) ?_ ?_
  · exact congrArg (fun k => S.comp k A.act) (h2 A.carrier).symm
  refine Eq.trans (b := S.comp (ι.app A.carrier) (S.comp (M.unit.app A.carrier) A.act)) ?_ ?_
  · exact S.assoc _ _ _
  refine Eq.trans (b := S.comp (ι.app A.carrier) (S.id A.carrier)) ?_ ?_
  · exact congrArg (S.comp (ι.app A.carrier)) A.act_unit
  exact S.comp_id _

theorem etaComm (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) (A : EMObj M) :
    S.comp A.act (S.id A.carrier) =
      S.comp (M.endofunctor.map (S.id A.carrier)) (ι.app A.carrier) := by
  refine Eq.trans (b := A.act) ?_ ?_
  · exact S.comp_id _
  refine Eq.trans (b := ι.app A.carrier) ?_ ?_
  · exact act_eq_inv M ι h2 A
  refine Eq.trans (b := S.comp (S.id (M.endofunctor.obj A.carrier)) (ι.app A.carrier)) ?_ ?_
  · exact (S.id_comp _).symm
  exact congrArg (fun k => S.comp k (ι.app A.carrier)) (M.endofunctor.map_id A.carrier).symm

theorem etaInvComm (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) (A : EMObj M) :
    S.comp (ι.app A.carrier) (S.id A.carrier) =
      S.comp (M.endofunctor.map (S.id A.carrier)) A.act := by
  refine Eq.trans (b := ι.app A.carrier) ?_ ?_
  · exact S.comp_id _
  refine Eq.trans (b := A.act) ?_ ?_
  · exact (act_eq_inv M ι h2 A).symm
  refine Eq.trans (b := S.comp (S.id (M.endofunctor.obj A.carrier)) A.act) ?_ ?_
  · exact (S.id_comp _).symm
  exact congrArg (fun k => S.comp k A.act) (M.endofunctor.map_id A.carrier).symm

def invObj (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) (X : S.Obj) :
    EMObj M where
  carrier := X
  act := ι.app X
  act_unit := h1 X
  act_mult := (ι.naturality (ι.app X)).trans
    (congrArg (fun k => S.comp k (ι.app X)) (mult_eq_inv M ι h2 X).symm)

def invG (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    CatFunctor S (EMCat M) where
  obj := fun X => invObj M ι h1 h2 X
  map := fun {X Y} f =>
    (⟨f, (ι.naturality f).symm⟩ : EMHom M (invObj M ι h1 h2 X) (invObj M ι h1 h2 Y))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def etaE (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    NatTrans (idFunctor (EMCat M)) (compFunctor (invG M ι h1 h2) (emForget M)) where
  app := fun A => (⟨S.id (EMObj.carrier A), etaComm M ι h2 A⟩ :
    EMHom M A (invObj M ι h1 h2 (EMObj.carrier A)))
  naturality := fun {A B} f => by
    apply em_ext
    show S.comp (EMHom.hom f) (S.id (EMObj.carrier B)) =
      S.comp (S.id (EMObj.carrier A)) (EMHom.hom f)
    exact (S.comp_id _).trans (S.id_comp _).symm

def etaInvE (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    NatTrans (compFunctor (invG M ι h1 h2) (emForget M)) (idFunctor (EMCat M)) where
  app := fun A => (⟨S.id (EMObj.carrier A), etaInvComm M ι h2 A⟩ :
    EMHom M (invObj M ι h1 h2 (EMObj.carrier A)) A)
  naturality := fun {A B} f => by
    apply em_ext
    show S.comp (EMHom.hom f) (S.id (EMObj.carrier B)) =
      S.comp (S.id (EMObj.carrier A)) (EMHom.hom f)
    exact (S.comp_id _).trans (S.id_comp _).symm

def epsE (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    NatTrans (compFunctor (emForget M) (invG M ι h1 h2)) (idFunctor S) where
  app := fun X => S.id X
  naturality := fun f => (S.comp_id f).trans (S.id_comp f).symm

def epsInvE (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    NatTrans (idFunctor S) (compFunctor (emForget M) (invG M ι h1 h2)) where
  app := fun X => S.id X
  naturality := fun f => (S.comp_id f).trans (S.id_comp f).symm

theorem forget_equiv (M : CatMonad S) (ι : NatTrans M.endofunctor (idFunctor S))
    (h1 : ∀ X, S.comp (M.unit.app X) (ι.app X) = S.id X)
    (h2 : ∀ X, S.comp (ι.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    IsCatEquivalence (emForget M) :=
  ⟨invG M ι h1 h2, etaE M ι h1 h2, etaInvE M ι h1 h2, epsE M ι h1 h2, epsInvE M ι h1 h2,
    fun A => by
      apply em_ext
      show S.comp (S.id (EMObj.carrier A)) (S.id (EMObj.carrier A)) = S.id (EMObj.carrier A)
      exact S.id_comp _,
    fun A => by
      apply em_ext
      show S.comp (S.id (EMObj.carrier A)) (S.id (EMObj.carrier A)) = S.id (EMObj.carrier A)
      exact S.id_comp _,
    fun Y => S.id_comp (S.id Y),
    fun Y => S.id_comp (S.id Y)⟩

end Conn

theorem part3b {E : Cat.{u}} {S : Cat.{v}} (t : GeomMorphism E S)
    (hc : OMA.S_mo_475869.IsConnected t) : IsCatEquivalence (emForget (shapeCatMonad t)) := by
  obtain ⟨ι, h1, h2⟩ := hc
  exact forget_equiv (shapeCatMonad t) ι h1 h2

def diagF : CatFunctor SetCat SetProdCat where
  obj := fun (X : Type) => ((X, X) : Type × Type)
  map := fun {X Y : Type} (f : X → Y) => ((f, f) : (X → Y) × (X → Y))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def prodF : CatFunctor SetProdCat SetCat where
  obj := fun (A : Type × Type) => A.1 × A.2
  map := fun {A B : Type × Type} (f : (A.1 → B.1) × (A.2 → B.2)) =>
    fun (p : A.1 × A.2) => (f.1 p.1, f.2 p.2)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def setAdj : CatAdjunction diagF prodF where
  unit := { app := fun (X : Type) => fun (x : X) => (x, x), naturality := fun _ => rfl }
  counit :=
    { app := fun (A : Type × Type) =>
        ((fun (p : A.1 × A.2) => p.1, fun (p : A.1 × A.2) => p.2) :
          (A.1 × A.2 → A.1) × (A.1 × A.2 → A.2))
      naturality := fun _ => rfl }
  left_triangle := fun _ => rfl
  right_triangle := fun _ => rfl

theorem diag_term : PreservesTerminal diagF := by
  intro T hT W
  obtain ⟨W1, W2⟩ := W
  obtain ⟨k1⟩ := (hT W1).1
  obtain ⟨k2⟩ := (hT W2).1
  refine ⟨⟨(k1, k2)⟩, fun f g => ?_⟩
  exact Prod.ext ((hT W1).2 _ _) ((hT W2).2 _ _)

theorem diag_pb : PreservesPullbacks diagF := by
  intro P X Y Z p1 p2 f g hpb
  obtain ⟨hc, hu⟩ := hpb
  refine ⟨Prod.ext hc hc, ?_⟩
  intro W u v huv
  obtain ⟨W1, W2⟩ := W
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  have huv1 : SetCat.comp u1 f = SetCat.comp v1 g := congrArg Prod.fst huv
  have huv2 : SetCat.comp u2 f = SetCat.comp v2 g := congrArg Prod.snd huv
  obtain ⟨⟨k1, e11, e12⟩, q1⟩ := hu W1 u1 v1 huv1
  obtain ⟨⟨k2, e21, e22⟩, q2⟩ := hu W2 u2 v2 huv2
  refine ⟨⟨(k1, k2), Prod.ext e11 e21, Prod.ext e12 e22⟩, ?_⟩
  intro h1 h2 c1 c2 c3 c4
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact Prod.ext
    (q1 a1 b1 (congrArg Prod.fst c1) (congrArg Prod.fst c2) (congrArg Prod.fst c3)
      (congrArg Prod.fst c4))
    (q2 a2 b2 (congrArg Prod.snd c1) (congrArg Prod.snd c2) (congrArg Prod.snd c3)
      (congrArg Prod.snd c4))

def setGeom : GeomMorphism SetProdCat SetCat where
  invImg := diagF
  dirImg := prodF
  adj := setAdj
  invImg_preserves_terminal := diag_term
  invImg_preserves_pullbacks := diag_pb

theorem set_not_conn : ¬ OMA.S_mo_475869.IsConnected setGeom := by
  intro hc
  obtain ⟨ι, _, h2⟩ := hc
  have h := congrFun (h2 Bool) (true, false)
  change (ι.app Bool (true, false), ι.app Bool (true, false)) = (true, false) at h
  have e1 : ι.app Bool (true, false) = true := congrArg Prod.fst h
  have e2 : ι.app Bool (true, false) = false := congrArg Prod.snd h
  cases e1.symm.trans e2

def optF : CatFunctor SetCat SetCat where
  obj := fun (X : Type) => Option X
  map := fun {X Y : Type} (f : X → Y) => fun (o : Option X) => Option.map f o
  map_id := fun _ => by
    funext o
    cases o <;> rfl
  map_comp := fun _ _ => by
    funext o
    cases o <;> rfl

def optMonad : CatMonad SetCat where
  endofunctor := optF
  unit := { app := fun (X : Type) => fun (x : X) => some x, naturality := fun _ => rfl }
  mult :=
    { app := fun (X : Type) => fun (o : Option (Option X)) => Option.bind o id
      naturality := fun _ => by
        funext o
        cases o <;> rfl }
  assoc := fun _ => by
    funext o
    cases o <;> rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => by
    funext o
    cases o <;> rfl

theorem unit_term : IsTerminal SetCat Unit := by
  intro X
  exact ⟨⟨fun _ => ()⟩, fun f g => funext fun _ => rfl⟩

theorem opt_not_term : ¬ PreservesTerminal optMonad.endofunctor := by
  intro h
  have hT := h Unit unit_term
  have e := (hT Unit).2 (fun (_ : Unit) => (none : Option Unit))
    (fun (_ : Unit) => (some () : Option Unit))
  have e2 := congrFun e ()
  cases e2

theorem part4b : ∃ M : CatMonad SetCat, ¬ PreservesTerminal M.endofunctor ∧
    ∀ {E : Cat.{0}} (t : GeomMorphism E SetCat), shapeCatMonad t ≠ M := by
  refine ⟨optMonad, opt_not_term, ?_⟩
  intro E t heq
  apply opt_not_term
  rw [← heq]
  exact (part1 t).1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_475869.main :=
  ⟨fun t => Sol.part1 t, fun T => Sol.part2 T,
    fun t => ⟨Sol.part3a t, fun hc => Sol.part3b t hc⟩,
    ⟨Sol.setGeom, Sol.set_not_conn⟩, Sol.part4b⟩
