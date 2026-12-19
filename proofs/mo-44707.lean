import OMAStatements.S_mo_44707
import Mathlib.Logic.Equiv.Defs

namespace Sol

open OMA.S_mo_44707

theorem plift_eq {p : Prop} (x y : PLift p) : x = y := by
  cases x; cases y; rfl

/-! The adjunction `π ⊣ ℚ` -/

/-- Evaluation of a path of the commutative-square double category in `C`. -/
def ev (C : SmallCat) : {a b : C.Obj} → DblPath (commSqDoubleCat C) a b → C.Hom a b
  | _, _, .nil a => C.id a
  | _, _, .consH f p => C.comp f (ev C p)
  | _, _, .consV u p => C.comp u (ev C p)

theorem ev_append (C : SmallCat) {a b c : (commSqDoubleCat C).Obj} (p : DblPath (commSqDoubleCat C) a b)
    (q : DblPath (commSqDoubleCat C) b c) :
    ev C (p.append q) = C.comp (ev C p) (ev C q) := by
  induction p with
  | nil _ => exact (C.id_comp _).symm
  | consH f p ih =>
    show C.comp f (ev C (p.append q)) = C.comp (C.comp f (ev C p)) (ev C q)
    exact (congrArg (C.comp f) (ih q)).trans (C.comp_assoc _ _ _).symm
  | consV u p ih =>
    show C.comp u (ev C (p.append q)) = C.comp (C.comp u (ev C p)) (ev C q)
    exact (congrArg (C.comp u) (ih q)).trans (C.comp_assoc _ _ _).symm

theorem ev_sound (C : SmallCat) {a b : (commSqDoubleCat C).Obj} {p q : DblPath (commSqDoubleCat C) a b}
    (h : DblPathEq (commSqDoubleCat C) p q) : ev C p = ev C q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append_congr _ _ ih₁ ih₂ => rw [ev_append, ev_append, ih₁, ih₂]
  | hid_nil a =>
    show C.comp (C.id a) (C.id a) = C.id a
    exact C.comp_id _
  | vid_nil a =>
    show C.comp (C.id a) (C.id a) = C.id a
    exact C.comp_id _
  | hcomp_step f g =>
    show C.comp f (C.comp g (C.id _)) = C.comp (C.comp f g) (C.id _)
    exact (congrArg (C.comp f) (C.comp_id g)).trans (C.comp_id _).symm
  | vcomp_step u v =>
    show C.comp u (C.comp v (C.id _)) = C.comp (C.comp u v) (C.id _)
    exact (congrArg (C.comp u) (C.comp_id v)).trans (C.comp_id _).symm
  | sq_comm α =>
    show C.comp _ (C.comp _ (C.id _)) = C.comp _ (C.comp _ (C.id _))
    exact ((congrArg (C.comp _) (C.comp_id _)).trans (PLift.down α)).trans
      (congrArg (C.comp _) (C.comp_id _)).symm

/-- The counit `π(ℚ C) → C`. -/
def counitQ (C : SmallCat) : CatFunctor (piCat (commSqDoubleCat C)) C where
  obj a := a
  map := Quot.lift (ev C) (fun _ _ h => ev_sound C h)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun p => Quot.inductionOn g fun q => ev_append C p q

/-- The double functor `E → ℚ C` attached to a functor `π E → C`. -/
def liftF {E : DoubleCat} {C : SmallCat} (G : CatFunctor (piCat E) C) :
    DoubleFunctor E (commSqDoubleCat C) where
  obj := G.obj
  mapH f := G.map (Quot.mk (DblPathEq E) (DblPath.consH f (DblPath.nil _)))
  mapH_id a := (congrArg G.map (Quot.sound (DblPathEq.hid_nil a))).trans (G.map_id a)
  mapH_comp f g :=
    (congrArg G.map (Quot.sound (DblPathEq.hcomp_step f g))).symm.trans
      (G.map_comp (Quot.mk (DblPathEq E) (DblPath.consH f (DblPath.nil _)))
        (Quot.mk (DblPathEq E) (DblPath.consH g (DblPath.nil _))))
  mapV u := G.map (Quot.mk (DblPathEq E) (DblPath.consV u (DblPath.nil _)))
  mapV_id a := (congrArg G.map (Quot.sound (DblPathEq.vid_nil a))).trans (G.map_id a)
  mapV_comp u v :=
    (congrArg G.map (Quot.sound (DblPathEq.vcomp_step u v))).symm.trans
      (G.map_comp (Quot.mk (DblPathEq E) (DblPath.consV u (DblPath.nil _)))
        (Quot.mk (DblPathEq E) (DblPath.consV v (DblPath.nil _))))
  mapSq {a b c d t bt l r} α := PLift.up
    ((G.map_comp (Quot.mk (DblPathEq E) (DblPath.consH t (DblPath.nil b)))
        (Quot.mk (DblPathEq E) (DblPath.consV r (DblPath.nil d)))).symm.trans
      ((congrArg G.map (Quot.sound (DblPathEq.sq_comm α))).trans
        (G.map_comp (Quot.mk (DblPathEq E) (DblPath.consV l (DblPath.nil c)))
          (Quot.mk (DblPathEq E) (DblPath.consH bt (DblPath.nil d))))))
  mapSq_idV _ := plift_eq _ _
  mapSq_idH _ := plift_eq _ _
  mapSq_compH _ _ := plift_eq _ _
  mapSq_compV _ _ := plift_eq _ _

theorem catFunctor_ext {A B : SmallCat} {F G : CatFunctor A B} (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  obtain ⟨o₁, m₁, _, _⟩ := F
  obtain ⟨o₂, m₂, _, _⟩ := G
  cases hobj
  have e : @m₁ = @m₂ := by
    funext a b f
    exact eq_of_heq (hmap f)
  cases e
  rfl

theorem dfun_ext {E : DoubleCat} {C : SmallCat} {F G : DoubleFunctor E (commSqDoubleCat C)}
    (hobj : F.obj = G.obj)
    (hH : ∀ {a b : E.Obj} (f : E.HHom a b), HEq (F.mapH f) (G.mapH f))
    (hV : ∀ {a b : E.Obj} (u : E.VHom a b), HEq (F.mapV u) (G.mapV u)) : F = G := by
  obtain ⟨o₁, h₁, _, _, v₁, _, _, s₁, _, _, _, _⟩ := F
  obtain ⟨o₂, h₂, _, _, v₂, _, _, s₂, _, _, _, _⟩ := G
  cases hobj
  have eH : @h₁ = @h₂ := by
    funext a b f
    exact eq_of_heq (hH f)
  cases eH
  have eV : @v₁ = @v₂ := by
    funext a b u
    exact eq_of_heq (hV u)
  cases eV
  have eS : @s₁ = @s₂ := by
    funext a b c d t bt l r α
    exact plift_eq _ _
  cases eS
  rfl

theorem ev_piMapPath {E : DoubleCat} {C : SmallCat} (G : CatFunctor (piCat E) C)
    {a b : E.Obj} (p : DblPath E a b) :
    ev C (piMapPath (liftF G) p) = G.map (Quot.mk (DblPathEq E) p) := by
  induction p with
  | nil a => exact (G.map_id a).symm
  | consH f p ih =>
    show C.comp (G.map (Quot.mk (DblPathEq E) (DblPath.consH f (DblPath.nil _))))
      (ev C (piMapPath (liftF G) p)) = _
    refine (congrArg (C.comp _) ih).trans ?_
    exact (G.map_comp (Quot.mk (DblPathEq E) (DblPath.consH f (DblPath.nil _)))
      (Quot.mk (DblPathEq E) p)).symm
  | consV u p ih =>
    show C.comp (G.map (Quot.mk (DblPathEq E) (DblPath.consV u (DblPath.nil _))))
      (ev C (piMapPath (liftF G) p)) = _
    refine (congrArg (C.comp _) ih).trans ?_
    exact (G.map_comp (Quot.mk (DblPathEq E) (DblPath.consV u (DblPath.nil _)))
      (Quot.mk (DblPathEq E) p)).symm

theorem liftF_spec {E : DoubleCat} {C : SmallCat} (G : CatFunctor (piCat E) C) :
    CatFunctor.comp (piMap (liftF G)) (counitQ C) = G := by
  refine catFunctor_ext rfl (fun f => heq_of_eq ?_)
  refine Quot.inductionOn f (fun p => ?_)
  exact ev_piMapPath G p

theorem liftF_unique {E : DoubleCat} {C : SmallCat}
    (F : DoubleFunctor E (commSqDoubleCat C)) :
    F = liftF (CatFunctor.comp (piMap F) (counitQ C)) :=
  dfun_ext rfl (fun f => heq_of_eq (C.comp_id (F.mapH f)).symm)
    (fun u => heq_of_eq (C.comp_id (F.mapV u)).symm)

/-- `ℚ C` is a right-adjoint value of `π` at `C`. -/
def isRAV (C : SmallCat) : IsPiRightAdjointValue C (commSqDoubleCat C) where
  counit := counitQ C
  univ _ G := ⟨liftF G, liftF_spec G, fun F hF => by subst hF; exact liftF_unique F⟩

theorem piMapPath_comp {A B X : DoubleCat} (F : DoubleFunctor A B) (G : DoubleFunctor B X)
    {a b : A.Obj} (p : DblPath A a b) :
    piMapPath (F.comp G) p = piMapPath G (piMapPath F p) := by
  induction p with
  | nil a => rfl
  | consH f p ih => exact congrArg (DblPath.consH _) ih
  | consV u p ih => exact congrArg (DblPath.consV _) ih

theorem piMap_comp {A B X : DoubleCat} (F : DoubleFunctor A B) (G : DoubleFunctor B X) :
    piMap (F.comp G) = CatFunctor.comp (piMap F) (piMap G) := by
  refine catFunctor_ext rfl (fun f => heq_of_eq ?_)
  refine Quot.inductionOn f (fun p => ?_)
  exact congrArg (Quot.mk (DblPathEq X)) (piMapPath_comp F G p)

theorem piMapPath_id {X : DoubleCat} {a b : X.Obj} (p : DblPath X a b) :
    piMapPath (DoubleFunctor.id X) p = p := by
  induction p with
  | nil a => rfl
  | consH f p ih => exact congrArg (DblPath.consH f) ih
  | consV u p ih => exact congrArg (DblPath.consV u) ih

theorem comp_piMap_id {X : DoubleCat} {C : SmallCat} (c : CatFunctor (piCat X) C) :
    CatFunctor.comp (piMap (DoubleFunctor.id X)) c = c := by
  refine catFunctor_ext rfl (fun f => heq_of_eq ?_)
  refine Quot.inductionOn f (fun p => ?_)
  exact congrArg c.map (congrArg (Quot.mk (DblPathEq X)) (piMapPath_id p))

theorem uniq_iso (C : SmallCat) (X : DoubleCat) (hX : IsPiRightAdjointValue C X) :
    Nonempty (DoubleIso X (commSqDoubleCat C)) := by
  obtain ⟨F₁, hF₁, -⟩ := hX.univ (commSqDoubleCat C) (counitQ C)
  obtain ⟨F₂, hF₂, -⟩ := (isRAV C).univ X hX.counit
  have hF₂' : CatFunctor.comp (piMap F₂) (counitQ C) = hX.counit := hF₂
  refine ⟨⟨F₂, F₁, ?_, ?_⟩⟩
  · apply (hX.univ X hX.counit).unique
    · show CatFunctor.comp (piMap (DoubleFunctor.comp F₂ F₁)) hX.counit = hX.counit
      rw [piMap_comp]
      show CatFunctor.comp (piMap F₂) (CatFunctor.comp (piMap F₁) hX.counit) = hX.counit
      rw [hF₁, hF₂']
    · exact comp_piMap_id hX.counit
  · apply ((isRAV C).univ (commSqDoubleCat C) (counitQ C)).unique
    · show CatFunctor.comp (piMap (DoubleFunctor.comp F₁ F₂)) (counitQ C) = counitQ C
      rw [piMap_comp]
      show CatFunctor.comp (piMap F₁) (CatFunctor.comp (piMap F₂) (counitQ C)) = counitQ C
      rw [hF₂', hF₁]
    · exact comp_piMap_id (counitQ C)

/-! The two witnesses -/

def connQ : ConnectionPair quintetBool where
  plus _ := (PLift.up rfl, false)
  minus _ := (PLift.up rfl, false)
  plus_id _ := rfl
  minus_id _ := rfl
  plus_comp f g := by cases f <;> cases g <;> rfl
  minus_comp f g := by cases f <;> cases g <;> rfl
  cancelH f := by cases f <;> rfl
  cancelV f := by cases f <;> rfl

def cell {a b c d : boolXorCat.Obj} {t : boolXorCat.Hom a b} {bt : boolXorCat.Hom c d}
    {l : boolXorCat.Hom a c} {r : boolXorCat.Hom b d} (α : quintetBool.Sq t bt l r) : Bool :=
  Prod.snd α

theorem cell_compH {a b e c d f : boolXorCat.Obj}
    {t₁ : boolXorCat.Hom a b} {t₂ : boolXorCat.Hom b e}
    {b₁ : boolXorCat.Hom c d} {b₂ : boolXorCat.Hom d f}
    {l : boolXorCat.Hom a c} {m : boolXorCat.Hom b d} {r : boolXorCat.Hom e f}
    (α : quintetBool.Sq t₁ b₁ l m) (β : quintetBool.Sq t₂ b₂ m r) :
    cell (quintetBool.compH α β) = Bool.xor (cell α) (cell β) := rfl

theorem cell_compV {a b c d e f : boolXorCat.Obj}
    {t : boolXorCat.Hom a b} {m : boolXorCat.Hom c d} {bt : boolXorCat.Hom e f}
    {l₁ : boolXorCat.Hom a c} {l₂ : boolXorCat.Hom c e}
    {r₁ : boolXorCat.Hom b d} {r₂ : boolXorCat.Hom d f}
    (α : quintetBool.Sq t m l₁ r₁) (β : quintetBool.Sq m bt l₂ r₂) :
    cell (quintetBool.compV α β) = Bool.xor (cell α) (cell β) := rfl

theorem connQ_gen {a b c d : boolXorCat.Obj} {t : boolXorCat.Hom a b} {bt : boolXorCat.Hom c d}
    {l : boolXorCat.Hom a c} {r : boolXorCat.Hom b d} {α : quintetBool.Sq t bt l r}
    (h : GeneratedByConn quintetBool connQ α) : cell α = false := by
  induction h with
  | idV f => rfl
  | idH u => rfl
  | plus f => rfl
  | minus f => rfl
  | compH _ _ ih₁ ih₂ => rw [cell_compH, ih₁, ih₂] <;> rfl
  | compV _ _ ih₁ ih₂ => rw [cell_compV, ih₁, ih₂] <;> rfl

def qα : quintetBool.Sq (a := ()) (b := ()) (c := ()) (d := ()) true true false false :=
  (PLift.up rfl, true)

theorem connQ_not_gen : ¬ GeneratedByConn quintetBool connQ qα :=
  fun h => Bool.noConfusion (connQ_gen h)

theorem noConn_empty : IsEmpty (ConnectionPair noConnDoubleCat) :=
  ⟨fun Γ => by
    have h := PLift.down (Γ.plus (a := false) (b := true)
      (PLift.up (Or.inl rfl) : arrowCat.Hom false true))
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Bool.noConfusion h⟩

/-! Casts as heterogeneous equalities -/

theorem castSqCore_heq {Obj : Type} {HHom VHom : Obj → Obj → Type}
    {Sq : ∀ {a b c d : Obj}, HHom a b → HHom c d → VHom a c → VHom b d → Type}
    {a b c d : Obj} {t₁ t₂ : HHom a b} {b₁ b₂ : HHom c d}
    {l₁ l₂ : VHom a c} {r₁ r₂ : VHom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : Sq t₁ b₁ l₁ r₁) :
    HEq (castSqCore (Sq := @Sq) ht hb hl hr α) α := by
  subst ht; subst hb; subst hl; subst hr; exact HEq.rfl

theorem heq_of_cast_eq {Obj : Type} {HHom VHom : Obj → Obj → Type}
    {Sq : ∀ {a b c d : Obj}, HHom a b → HHom c d → VHom a c → VHom b d → Type}
    {a b c d : Obj} {t₁ t₂ : HHom a b} {b₁ b₂ : HHom c d}
    {l₁ l₂ : VHom a c} {r₁ r₂ : VHom b d}
    {ht : t₁ = t₂} {hb : b₁ = b₂} {hl : l₁ = l₂} {hr : r₁ = r₂}
    {α : Sq t₁ b₁ l₁ r₁} {β : Sq t₂ b₂ l₂ r₂}
    (h : castSqCore (Sq := @Sq) ht hb hl hr α = β) : HEq α β :=
  (castSqCore_heq ht hb hl hr α).symm.trans (heq_of_eq h)

section Conn

variable {C : SmallCat}

theorem compH_heq (D : EdgeSymDoubleCat C) {a b e c d f : C.Obj}
    {t₁ t₁' : C.Hom a b} {t₂ t₂' : C.Hom b e} {b₁ b₁' : C.Hom c d} {b₂ b₂' : C.Hom d f}
    {l l' : C.Hom a c} {m m' : C.Hom b d} {r r' : C.Hom e f}
    {α : D.Sq t₁ b₁ l m} {α' : D.Sq t₁' b₁' l' m'}
    {β : D.Sq t₂ b₂ m r} {β' : D.Sq t₂' b₂' m' r'}
    (hα : HEq α α') (hβ : HEq β β')
    (ht₁ : t₁ = t₁' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hb₁ : b₁ = b₁' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hl : l = l' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hm : m = m' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (ht₂ : t₂ = t₂' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hb₂ : b₂ = b₂' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hr : r = r' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc]) :
    HEq (D.compH α β) (D.compH α' β') := by
  subst ht₁ hb₁ hl hm ht₂ hb₂ hr
  cases hα; cases hβ; exact HEq.rfl

theorem compV_heq (D : EdgeSymDoubleCat C) {a b c d e f : C.Obj}
    {t t' : C.Hom a b} {m m' : C.Hom c d} {bt bt' : C.Hom e f}
    {l₁ l₁' : C.Hom a c} {l₂ l₂' : C.Hom c e} {r₁ r₁' : C.Hom b d} {r₂ r₂' : C.Hom d f}
    {α : D.Sq t m l₁ r₁} {α' : D.Sq t' m' l₁' r₁'}
    {β : D.Sq m bt l₂ r₂} {β' : D.Sq m' bt' l₂' r₂'}
    (hα : HEq α α') (hβ : HEq β β')
    (ht : t = t' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hm : m = m' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hbt : bt = bt' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hl₁ : l₁ = l₁' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hl₂ : l₂ = l₂' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hr₁ : r₁ = r₁' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc])
    (hr₂ : r₂ = r₂' := by
      first | rfl | simp only [SmallCat.id_comp, SmallCat.comp_id, SmallCat.comp_assoc]) :
    HEq (D.compV α β) (D.compV α' β') := by
  subst ht hm hbt hl₁ hl₂ hr₁ hr₂
  cases hα; cases hβ; exact HEq.rfl

theorem plus_heq {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D) {a b : C.Obj}
    {f g : C.Hom a b} (h : f = g) : HEq (Γ.plus f) (Γ.plus g) := by
  subst h; exact HEq.rfl

variable (D : EdgeSymDoubleCat C) (Γ : ConnectionPair D)

theorem H1 {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compH (D.idH l) α) α := heq_of_cast_eq (D.idH_compH α)

theorem H2 {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compH α (D.idH r)) α := heq_of_cast_eq (D.compH_idH α)

theorem H3 {a b e g c d f h : C.Obj}
    {t₁ : C.Hom a b} {t₂ : C.Hom b e} {t₃ : C.Hom e g}
    {b₁ : C.Hom c d} {b₂ : C.Hom d f} {b₃ : C.Hom f h}
    {l : C.Hom a c} {m₁ : C.Hom b d} {m₂ : C.Hom e f} {r : C.Hom g h}
    (α : D.Sq t₁ b₁ l m₁) (β : D.Sq t₂ b₂ m₁ m₂) (γ : D.Sq t₃ b₃ m₂ r) :
    HEq (D.compH (D.compH α β) γ) (D.compH α (D.compH β γ)) :=
  heq_of_cast_eq (D.compH_assoc α β γ)

theorem H4 {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compV (D.idV t) α) α := heq_of_cast_eq (D.idV_compV α)

theorem H5 {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compV α (D.idV bt)) α := heq_of_cast_eq (D.compV_idV α)

theorem H6 {a b c d e f g h : C.Obj}
    {t : C.Hom a b} {m₁ : C.Hom c d} {m₂ : C.Hom e f} {bt : C.Hom g h}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {l₃ : C.Hom e g}
    {r₁ : C.Hom b d} {r₂ : C.Hom d f} {r₃ : C.Hom f h}
    (α : D.Sq t m₁ l₁ r₁) (β : D.Sq m₁ m₂ l₂ r₂) (γ : D.Sq m₂ bt l₃ r₃) :
    HEq (D.compV (D.compV α β) γ) (D.compV α (D.compV β γ)) :=
  heq_of_cast_eq (D.compV_assoc α β γ)

theorem cH {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (Γ.plus f) (Γ.minus f)) (D.idV f) := heq_of_cast_eq (Γ.cancelH f)

theorem cV {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compV (Γ.plus f) (Γ.minus f)) (D.idH f) := heq_of_cast_eq (Γ.cancelV f)

theorem tP {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) :
    HEq (D.compV (Γ.plus f) (castSqCore (C.comp_id f) rfl rfl rfl (D.compH (D.idV f) (Γ.plus g))))
      (Γ.plus (C.comp f g)) := heq_of_cast_eq (Γ.plus_comp f g)

theorem tP' {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) :
    HEq (D.compH (Γ.plus f) (castSqCore rfl rfl (C.comp_id f) rfl (D.compV (D.idH f) (Γ.plus g))))
      (Γ.plus (C.comp f g)) := by
  refine HEq.trans (b := D.compH (D.compV (Γ.plus f) (D.idV f))
    (D.compV (D.idH f) (Γ.plus g))) ?_ ?_
  · exact compH_heq D (H5 D _).symm (castSqCore_heq _ _ _ _ _)
  refine HEq.trans (b := D.compV (D.compH (Γ.plus f) (D.idH f))
    (D.compH (D.idV f) (Γ.plus g))) ?_ ?_
  · exact heq_of_eq (D.interchange _ _ _ _).symm
  refine HEq.trans (b := D.compV (Γ.plus f)
    (castSqCore (C.comp_id f) rfl rfl rfl (D.compH (D.idV f) (Γ.plus g)))) ?_ (tP D Γ f g)
  exact compV_heq D (H2 D _) (castSqCore_heq _ _ _ _ _).symm

/-! Folding -/

/-- Folding a square onto a square with identity top and left edges. -/
def fold {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    D.Sq (C.comp (C.id a) (C.id a)) (C.comp l bt) (C.id a) (C.comp t r) :=
  D.compH (Γ.plus l) (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t) α))

/-- The transposed folding. -/
def fold' {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    D.Sq (C.id a) (C.comp l bt) (C.comp (C.id a) (C.id a)) (C.comp t r) :=
  D.compV (Γ.plus t) (castSqCore (C.id_comp t) rfl rfl rfl (D.compH (Γ.plus l) α))

/-- The thin square with a commutative boundary, obtained by unfolding a connection. -/
def thinSq {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (h : C.comp t r = C.comp l bt) : D.Sq t bt l r :=
  castSqCore (C.id_comp t) (C.comp_id bt) rfl (C.id_comp r)
    (D.compH
      (castSqCore rfl (C.id_comp bt) (C.id_comp l) (C.comp_id (C.comp t r))
        (D.compV (castSqCore rfl h rfl rfl (Γ.plus (C.comp t r)))
          (D.compH (Γ.minus l) (D.idV bt))))
      (D.compV (Γ.minus t) (D.idH r)))

theorem unfold1 {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (α : D.Sq t bt l r) :
    HEq (D.compV (fold D Γ α) (D.compH (Γ.minus l) (D.idV bt)))
      (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t) α)) := by
  unfold fold
  refine HEq.trans (b := D.compH (D.compV (Γ.plus l) (Γ.minus l))
    (D.compV (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t) α)) (D.idV bt))) ?_ ?_
  · exact heq_of_eq (D.interchange _ _ _ _)
  refine HEq.trans (b := D.compH (D.idH l)
    (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t) α))) ?_ (H1 D _)
  exact compH_heq D (cV D Γ l) (H5 D _)

theorem unfold2 {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (α : D.Sq t bt l r) :
    HEq (D.compH (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t) α))
      (D.compV (Γ.minus t) (D.idH r))) α := by
  refine HEq.trans (b := D.compH (D.compV (Γ.plus t) α) (D.compV (Γ.minus t) (D.idH r))) ?_ ?_
  · exact compH_heq D (castSqCore_heq _ _ _ _ _) HEq.rfl
  refine HEq.trans (b := D.compV (D.compH (Γ.plus t) (Γ.minus t)) (D.compH α (D.idH r))) ?_ ?_
  · exact heq_of_eq (D.interchange _ _ _ _).symm
  refine HEq.trans (b := D.compV (D.idV t) α) ?_ (H4 D α)
  exact compV_heq D (cH D Γ t) (H2 D α)

theorem thin_of_fold {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (α : D.Sq t bt l r) (h : C.comp t r = C.comp l bt)
    (hT : HEq (fold D Γ α) (Γ.plus (C.comp t r))) : α = thinSq D Γ h := by
  symm
  apply eq_of_heq
  unfold thinSq
  refine HEq.trans (castSqCore_heq _ _ _ _ _) ?_
  refine HEq.trans (b := D.compH (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t) α))
    (D.compV (Γ.minus t) (D.idH r))) ?_ (unfold2 D Γ α)
  refine compH_heq D ?_ HEq.rfl
  refine HEq.trans (castSqCore_heq _ _ _ _ _) ?_
  refine HEq.trans (b := D.compV (fold D Γ α) (D.compH (Γ.minus l) (D.idV bt))) ?_
    (unfold1 D Γ α)
  refine compV_heq D ?_ HEq.rfl
  exact (castSqCore_heq _ _ _ _ _).trans hT.symm

/-! Generators fold to connections -/

theorem genT_idV {a b : C.Obj} (f : C.Hom a b) :
    HEq (fold D Γ (D.idV f)) (Γ.plus (C.comp f (C.id b))) := by
  unfold fold
  refine HEq.trans (b := D.compH (D.idH (C.id a)) (Γ.plus f)) ?_ ?_
  · exact compH_heq D (heq_of_eq ((Γ.plus_id a).trans (D.idH_idV a).symm))
      ((castSqCore_heq _ _ _ _ _).trans (H5 D _))
  exact (H1 D _).trans (plus_heq Γ (C.comp_id f).symm)

theorem genT_idH {a c : C.Obj} (u : C.Hom a c) :
    HEq (fold D Γ (D.idH u)) (Γ.plus (C.comp (C.id a) u)) := by
  unfold fold
  refine HEq.trans (b := D.compH (Γ.plus u) (D.idH u)) ?_ ?_
  · refine compH_heq D HEq.rfl ((castSqCore_heq _ _ _ _ _).trans ?_)
    refine HEq.trans (b := D.compV (D.idV (C.id a)) (D.idH u)) ?_ (H4 D _)
    exact compV_heq D (heq_of_eq (Γ.plus_id a)) HEq.rfl
  exact (H2 D _).trans (plus_heq Γ (C.id_comp u).symm)

theorem genT_plus {a b : C.Obj} (f : C.Hom a b) :
    HEq (fold D Γ (Γ.plus f)) (Γ.plus (C.comp (C.id a) f)) := by
  unfold fold
  refine HEq.trans (b := D.compH (D.idH (C.id a)) (Γ.plus f)) ?_ ?_
  · refine compH_heq D (heq_of_eq ((Γ.plus_id a).trans (D.idH_idV a).symm))
      ((castSqCore_heq _ _ _ _ _).trans ?_)
    refine HEq.trans (b := D.compV (D.idV (C.id a)) (Γ.plus f)) ?_ (H4 D _)
    exact compV_heq D (heq_of_eq (Γ.plus_id a)) HEq.rfl
  exact (H1 D _).trans (plus_heq Γ (C.id_comp f).symm)

theorem genT_minus {a b : C.Obj} (f : C.Hom a b) :
    HEq (fold D Γ (Γ.minus f)) (Γ.plus (C.comp f (C.id b))) := by
  unfold fold
  refine HEq.trans (b := D.compH (Γ.plus f) (D.idH f)) ?_ ?_
  · exact compH_heq D HEq.rfl ((castSqCore_heq _ _ _ _ _).trans (cV D Γ f))
  exact (H2 D _).trans (plus_heq Γ (C.comp_id f).symm)

/-! Closure of the folding invariant under composition -/

theorem closH_A {a b e c d f : C.Obj} {t₁ : C.Hom a b} {t₂ : C.Hom b e} {b₁ : C.Hom c d}
    {b₂ : C.Hom d f} {l : C.Hom a c} {m : C.Hom b d} {r : C.Hom e f}
    (α : D.Sq t₁ b₁ l m) (β : D.Sq t₂ b₂ m r) :
    HEq (D.compV (Γ.plus (C.comp t₁ t₂)) (D.compH α β))
      (D.compH (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t₁) α))
        (D.compV (D.idH t₁) (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β)))) := by
  refine HEq.trans (b := D.compV (D.compV (Γ.plus t₁)
      (castSqCore (C.comp_id t₁) rfl rfl rfl (D.compH (D.idV t₁) (Γ.plus t₂))))
      (D.compH α β)) ?_ ?_
  · exact compV_heq D (tP D Γ t₁ t₂).symm HEq.rfl
  refine HEq.trans (H6 D _ _ _) ?_
  refine HEq.trans (b := D.compV (D.compH (Γ.plus t₁) (D.idH t₁))
      (D.compH α (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β)))) ?_ ?_
  · refine compV_heq D (H2 D _).symm ?_
    refine HEq.trans (b := D.compV (D.compH (D.idV t₁) (Γ.plus t₂)) (D.compH α β)) ?_ ?_
    · exact compV_heq D (castSqCore_heq _ _ _ _ _) HEq.rfl
    refine HEq.trans (b := D.compH (D.compV (D.idV t₁) α) (D.compV (Γ.plus t₂) β)) ?_ ?_
    · exact heq_of_eq (D.interchange _ _ _ _)
    exact compH_heq D (H4 D α) (castSqCore_heq _ _ _ _ _).symm
  refine HEq.trans (heq_of_eq (D.interchange _ _ _ _)) ?_
  exact compH_heq D (castSqCore_heq _ _ _ _ _).symm HEq.rfl

theorem closH_B {a b e d f : C.Obj} {t₂ : C.Hom b e} {b₂ : C.Hom d f} {m : C.Hom b d}
    {r : C.Hom e f} (β : D.Sq t₂ b₂ m r) (t₁ : C.Hom a b)
    (h₂ : C.comp t₂ r = C.comp m b₂)
    (hβ : HEq (fold D Γ β) (Γ.plus (C.comp t₂ r))) :
    HEq (D.compH (castSqCore rfl rfl (C.comp_id t₁) rfl (D.compV (D.idH t₁) (Γ.plus m)))
        (D.compV (D.idH t₁) (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β))))
      (castSqCore rfl rfl (C.comp_id t₁) rfl (D.compV (D.idH t₁) (Γ.plus (C.comp t₂ r)))) := by
  refine HEq.trans (b := D.compH (D.compV (D.idH t₁) (Γ.plus m))
      (D.compV (D.idH t₁) (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β)))) ?_ ?_
  · exact compH_heq D (castSqCore_heq _ _ _ _ _) HEq.rfl
  refine HEq.trans (heq_of_eq (D.interchange _ _ _ _).symm) ?_
  refine HEq.trans (b := D.compV (D.idH t₁) (Γ.plus (C.comp t₂ r))) ?_
    (castSqCore_heq _ _ _ _ _).symm
  exact compV_heq D (H1 D _) hβ (hbt := h₂.symm)

theorem closH {a b e c d f : C.Obj} {t₁ : C.Hom a b} {t₂ : C.Hom b e} {b₁ : C.Hom c d}
    {b₂ : C.Hom d f} {l : C.Hom a c} {m : C.Hom b d} {r : C.Hom e f}
    (α : D.Sq t₁ b₁ l m) (β : D.Sq t₂ b₂ m r)
    (h₁ : C.comp t₁ m = C.comp l b₁) (h₂ : C.comp t₂ r = C.comp m b₂)
    (hα : HEq (fold D Γ α) (Γ.plus (C.comp t₁ m)))
    (hβ : HEq (fold D Γ β) (Γ.plus (C.comp t₂ r))) :
    HEq (fold D Γ (D.compH α β)) (Γ.plus (C.comp (C.comp t₁ t₂) r)) := by
  refine HEq.trans (b := D.compH (Γ.plus l)
      (D.compH (castSqCore rfl rfl (C.id_comp l) rfl (D.compV (Γ.plus t₁) α))
        (D.compV (D.idH t₁)
          (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β))))) ?_ ?_
  · unfold fold
    exact compH_heq D HEq.rfl ((castSqCore_heq _ _ _ _ _).trans (closH_A D Γ α β))
  refine HEq.trans (H3 D _ _ _).symm ?_
  refine HEq.trans (b := D.compH (Γ.plus (C.comp t₁ m))
      (D.compV (D.idH t₁) (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β)))) ?_ ?_
  · exact compH_heq D hα HEq.rfl (hb₁ := h₁.symm)
  refine HEq.trans (b := D.compH (D.compH (Γ.plus t₁)
      (castSqCore rfl rfl (C.comp_id t₁) rfl (D.compV (D.idH t₁) (Γ.plus m))))
      (D.compV (D.idH t₁) (castSqCore rfl rfl (C.id_comp m) rfl (D.compV (Γ.plus t₂) β)))) ?_ ?_
  · exact compH_heq D (tP' D Γ t₁ m).symm HEq.rfl
  refine HEq.trans (H3 D _ _ _) ?_
  refine HEq.trans (b := D.compH (Γ.plus t₁)
      (castSqCore rfl rfl (C.comp_id t₁) rfl (D.compV (D.idH t₁) (Γ.plus (C.comp t₂ r))))) ?_ ?_
  · exact compH_heq D HEq.rfl (closH_B D Γ β t₁ h₂ hβ) (hb₂ := h₂.symm)
  exact (tP' D Γ t₁ (C.comp t₂ r)).trans (plus_heq Γ (C.comp_assoc _ _ _).symm)

theorem closV_A {a b c d e f : C.Obj} {t : C.Hom a b} {m : C.Hom c d} {bt : C.Hom e f}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {r₁ : C.Hom b d} {r₂ : C.Hom d f}
    (α : D.Sq t m l₁ r₁) (β : D.Sq m bt l₂ r₂) :
    HEq (D.compH (Γ.plus (C.comp l₁ l₂)) (D.compV α β))
      (D.compV (castSqCore (C.id_comp t) rfl rfl rfl (D.compH (Γ.plus l₁) α))
        (D.compH (D.idV l₁) (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β)))) := by
  refine HEq.trans (b := D.compH (D.compH (Γ.plus l₁)
      (castSqCore rfl rfl (C.comp_id l₁) rfl (D.compV (D.idH l₁) (Γ.plus l₂))))
      (D.compV α β)) ?_ ?_
  · exact compH_heq D (tP' D Γ l₁ l₂).symm HEq.rfl
  refine HEq.trans (H3 D _ _ _) ?_
  refine HEq.trans (b := D.compH (D.compV (Γ.plus l₁) (D.idV l₁))
      (D.compV α (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β)))) ?_ ?_
  · refine compH_heq D (H5 D _).symm ?_
    refine HEq.trans (b := D.compH (D.compV (D.idH l₁) (Γ.plus l₂)) (D.compV α β)) ?_ ?_
    · exact compH_heq D (castSqCore_heq _ _ _ _ _) HEq.rfl
    refine HEq.trans (heq_of_eq (D.interchange _ _ _ _).symm) ?_
    exact compV_heq D (H1 D α) (castSqCore_heq _ _ _ _ _).symm
  refine HEq.trans (heq_of_eq (D.interchange _ _ _ _).symm) ?_
  exact compV_heq D (castSqCore_heq _ _ _ _ _).symm HEq.rfl

theorem closV_B {a c d e f : C.Obj} {m : C.Hom c d} {bt : C.Hom e f} {l₂ : C.Hom c e}
    {r₂ : C.Hom d f} (β : D.Sq m bt l₂ r₂) (l₁ : C.Hom a c)
    (h₂ : C.comp m r₂ = C.comp l₂ bt)
    (hβ : HEq (fold' D Γ β) (Γ.plus (C.comp l₂ bt))) :
    HEq (D.compV (castSqCore (C.comp_id l₁) rfl rfl rfl (D.compH (D.idV l₁) (Γ.plus m)))
        (D.compH (D.idV l₁) (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β))))
      (castSqCore (C.comp_id l₁) rfl rfl rfl (D.compH (D.idV l₁) (Γ.plus (C.comp l₂ bt)))) := by
  refine HEq.trans (b := D.compV (D.compH (D.idV l₁) (Γ.plus m))
      (D.compH (D.idV l₁) (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β)))) ?_ ?_
  · exact compV_heq D (castSqCore_heq _ _ _ _ _) HEq.rfl
  refine HEq.trans (heq_of_eq (D.interchange _ _ _ _)) ?_
  refine HEq.trans (b := D.compH (D.idV l₁) (Γ.plus (C.comp l₂ bt))) ?_
    (castSqCore_heq _ _ _ _ _).symm
  exact compH_heq D (H4 D _) hβ (hr := h₂)

theorem closV {a b c d e f : C.Obj} {t : C.Hom a b} {m : C.Hom c d} {bt : C.Hom e f}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {r₁ : C.Hom b d} {r₂ : C.Hom d f}
    (α : D.Sq t m l₁ r₁) (β : D.Sq m bt l₂ r₂)
    (h₁ : C.comp t r₁ = C.comp l₁ m) (h₂ : C.comp m r₂ = C.comp l₂ bt)
    (hα : HEq (fold' D Γ α) (Γ.plus (C.comp l₁ m)))
    (hβ : HEq (fold' D Γ β) (Γ.plus (C.comp l₂ bt))) :
    HEq (fold' D Γ (D.compV α β)) (Γ.plus (C.comp (C.comp l₁ l₂) bt)) := by
  refine HEq.trans (b := D.compV (Γ.plus t)
      (D.compV (castSqCore (C.id_comp t) rfl rfl rfl (D.compH (Γ.plus l₁) α))
        (D.compH (D.idV l₁)
          (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β))))) ?_ ?_
  · unfold fold'
    exact compV_heq D HEq.rfl ((castSqCore_heq _ _ _ _ _).trans (closV_A D Γ α β))
  refine HEq.trans (H6 D _ _ _).symm ?_
  refine HEq.trans (b := D.compV (Γ.plus (C.comp l₁ m))
      (D.compH (D.idV l₁) (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β)))) ?_ ?_
  · exact compV_heq D hα HEq.rfl (hr₁ := h₁)
  refine HEq.trans (b := D.compV (D.compV (Γ.plus l₁)
      (castSqCore (C.comp_id l₁) rfl rfl rfl (D.compH (D.idV l₁) (Γ.plus m))))
      (D.compH (D.idV l₁) (castSqCore (C.id_comp m) rfl rfl rfl (D.compH (Γ.plus l₂) β)))) ?_ ?_
  · exact compV_heq D (tP D Γ l₁ m).symm HEq.rfl
  refine HEq.trans (H6 D _ _ _) ?_
  refine HEq.trans (b := D.compV (Γ.plus l₁)
      (castSqCore (C.comp_id l₁) rfl rfl rfl (D.compH (D.idV l₁) (Γ.plus (C.comp l₂ bt))))) ?_ ?_
  · exact compV_heq D HEq.rfl (closV_B D Γ β l₁ h₂ hβ) (hr₂ := h₂)
  exact (tP D Γ l₁ (C.comp l₂ bt)).trans (plus_heq Γ (C.comp_assoc _ _ _).symm)

theorem fold_fold' {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (α : D.Sq t bt l r) : HEq (fold D Γ α) (fold' D Γ α) := by
  unfold fold fold'
  refine HEq.trans (b := D.compH (D.compV (D.idH (C.id a)) (Γ.plus l))
    (D.compV (Γ.plus t) α)) ?_ ?_
  · refine compH_heq D ?_ (castSqCore_heq _ _ _ _ _)
    rw [D.idH_idV]
    exact (H4 D _).symm
  refine HEq.trans (heq_of_eq (D.interchange _ _ _ _).symm) ?_
  exact compV_heq D (H1 D _) (castSqCore_heq _ _ _ _ _).symm

/-! Generated squares are thin -/

theorem comm_compH {a b e c d f : C.Obj} {t₁ : C.Hom a b} {t₂ : C.Hom b e} {b₁ : C.Hom c d}
    {b₂ : C.Hom d f} {l : C.Hom a c} {m : C.Hom b d} {r : C.Hom e f}
    (h₁ : C.comp t₁ m = C.comp l b₁) (h₂ : C.comp t₂ r = C.comp m b₂) :
    C.comp (C.comp t₁ t₂) r = C.comp l (C.comp b₁ b₂) := by
  rw [C.comp_assoc, h₂, ← C.comp_assoc, h₁, C.comp_assoc]

theorem comm_compV {a b c d e f : C.Obj} {t : C.Hom a b} {m : C.Hom c d} {bt : C.Hom e f}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {r₁ : C.Hom b d} {r₂ : C.Hom d f}
    (h₁ : C.comp t r₁ = C.comp l₁ m) (h₂ : C.comp m r₂ = C.comp l₂ bt) :
    C.comp t (C.comp r₁ r₂) = C.comp (C.comp l₁ l₂) bt := by
  rw [← C.comp_assoc, h₁, C.comp_assoc, h₂, ← C.comp_assoc]

theorem T'_of_T {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (α : D.Sq t bt l r) (h : C.comp t r = C.comp l bt)
    (hT : HEq (fold D Γ α) (Γ.plus (C.comp t r))) :
    HEq (fold' D Γ α) (Γ.plus (C.comp l bt)) :=
  (fold_fold' D Γ α).symm.trans (hT.trans (plus_heq Γ h))

theorem T_of_T' {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (α : D.Sq t bt l r) (h : C.comp t r = C.comp l bt)
    (hT : HEq (fold' D Γ α) (Γ.plus (C.comp l bt))) :
    HEq (fold D Γ α) (Γ.plus (C.comp t r)) :=
  (fold_fold' D Γ α).trans (hT.trans (plus_heq Γ h.symm))

theorem gen_inv {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} {α : D.Sq t bt l r} (hg : GeneratedByConn D Γ α) :
    C.comp t r = C.comp l bt ∧ HEq (fold D Γ α) (Γ.plus (C.comp t r)) := by
  induction hg with
  | idV f => exact ⟨by rw [C.comp_id, C.id_comp], genT_idV D Γ f⟩
  | idH u => exact ⟨by rw [C.id_comp, C.comp_id], genT_idH D Γ u⟩
  | plus f => exact ⟨rfl, genT_plus D Γ f⟩
  | minus f => exact ⟨rfl, genT_minus D Γ f⟩
  | compH _ _ ih₁ ih₂ =>
    exact ⟨comm_compH ih₁.1 ih₂.1, closH D Γ _ _ ih₁.1 ih₂.1 ih₁.2 ih₂.2⟩
  | compV _ _ ih₁ ih₂ =>
    have hc := comm_compV ih₁.1 ih₂.1
    exact ⟨hc, T_of_T' D Γ _ hc (closV D Γ _ _ ih₁.1 ih₂.1
      (T'_of_T D Γ _ ih₁.1 ih₁.2) (T'_of_T D Γ _ ih₂.1 ih₂.2))⟩

theorem gen_cast {a b c d : C.Obj} {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) {α : D.Sq t₁ b₁ l₁ r₁}
    (hg : GeneratedByConn D Γ α) : GeneratedByConn D Γ (castSqCore ht hb hl hr α) := by
  subst ht; subst hb; subst hl; subst hr; exact hg

theorem gen_thin {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (h : C.comp t r = C.comp l bt) : GeneratedByConn D Γ (thinSq D Γ h) := by
  unfold thinSq
  exact gen_cast D Γ _ _ _ _ (GeneratedByConn.compH
    (gen_cast D Γ _ _ _ _ (GeneratedByConn.compV
      (gen_cast D Γ _ _ _ _ (GeneratedByConn.plus _))
      (GeneratedByConn.compH (GeneratedByConn.minus _) (GeneratedByConn.idV _))))
    (GeneratedByConn.compV (GeneratedByConn.minus _) (GeneratedByConn.idH _)))

theorem gen_eq {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} {α : D.Sq t bt l r} {h : C.comp t r = C.comp l bt}
    (hg : GeneratedByConn D Γ α) : α = thinSq D Γ h :=
  thin_of_fold D Γ α h (gen_inv D Γ hg).2

/-- The thin structure determined by a connection pair. -/
def thinOf : ThinStructure D where
  thin h := thinSq D Γ h
  thin_idV f := (gen_eq D Γ (GeneratedByConn.idV f)).symm
  thin_idH u := (gen_eq D Γ (GeneratedByConn.idH u)).symm
  thin_compH h₁ h₂ := gen_eq D Γ (GeneratedByConn.compH (gen_thin D Γ h₁) (gen_thin D Γ h₂))
  thin_compV h₁ h₂ := gen_eq D Γ (GeneratedByConn.compV (gen_thin D Γ h₁) (gen_thin D Γ h₂))

end Conn

section Thin

variable {C : SmallCat} (D : EdgeSymDoubleCat C) (Θ : ThinStructure D)

/-- Squares in the image of a thin structure. -/
def Img {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : Prop :=
  ∃ h : C.comp t r = C.comp l bt, α = Θ.thin h

theorem img_thin {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} (h : C.comp t r = C.comp l bt) : Img D Θ (Θ.thin h) := ⟨h, rfl⟩

theorem img_idV {a b : C.Obj} (f : C.Hom a b) : Img D Θ (D.idV f) :=
  ⟨_, (Θ.thin_idV f).symm⟩

theorem img_idH {a c : C.Obj} (u : C.Hom a c) : Img D Θ (D.idH u) :=
  ⟨_, (Θ.thin_idH u).symm⟩

theorem img_compH {a b e c d f : C.Obj} {t₁ : C.Hom a b} {t₂ : C.Hom b e} {b₁ : C.Hom c d}
    {b₂ : C.Hom d f} {l : C.Hom a c} {m : C.Hom b d} {r : C.Hom e f}
    {α : D.Sq t₁ b₁ l m} {β : D.Sq t₂ b₂ m r} (hα : Img D Θ α) (hβ : Img D Θ β) :
    Img D Θ (D.compH α β) := by
  obtain ⟨h₁, rfl⟩ := hα
  obtain ⟨h₂, rfl⟩ := hβ
  exact ⟨_, Θ.thin_compH h₁ h₂⟩

theorem img_compV {a b c d e f : C.Obj} {t : C.Hom a b} {m : C.Hom c d} {bt : C.Hom e f}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {r₁ : C.Hom b d} {r₂ : C.Hom d f}
    {α : D.Sq t m l₁ r₁} {β : D.Sq m bt l₂ r₂} (hα : Img D Θ α) (hβ : Img D Θ β) :
    Img D Θ (D.compV α β) := by
  obtain ⟨h₁, rfl⟩ := hα
  obtain ⟨h₂, rfl⟩ := hβ
  exact ⟨_, Θ.thin_compV h₁ h₂⟩

theorem img_cast {a b c d : C.Obj} {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) {α : D.Sq t₁ b₁ l₁ r₁}
    (hα : Img D Θ α) : Img D Θ (castSqCore ht hb hl hr α) := by
  subst ht; subst hb; subst hl; subst hr; exact hα

theorem img_eq {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} {α : D.Sq t bt l r} {h : C.comp t r = C.comp l bt}
    (hα : Img D Θ α) : α = Θ.thin h := by
  obtain ⟨_, rfl⟩ := hα
  rfl

/-- The connection pair determined by a thin structure. -/
def connOf : ConnectionPair D where
  plus _ := Θ.thin rfl
  minus _ := Θ.thin rfl
  plus_id a := Θ.thin_idV (C.id a)
  minus_id a := Θ.thin_idV (C.id a)
  plus_comp f g := img_eq D Θ (img_cast D Θ _ _ _ _ (img_compV D Θ (img_thin D Θ _)
    (img_cast D Θ _ _ _ _ (img_compH D Θ (img_idV D Θ f) (img_thin D Θ _)))))
  minus_comp f g := img_eq D Θ (img_cast D Θ _ _ _ _ (img_compV D Θ
    (img_cast D Θ _ _ _ _ (img_compH D Θ (img_thin D Θ _) (img_idV D Θ g))) (img_thin D Θ _)))
  cancelH f := (img_eq D Θ (img_cast D Θ _ _ _ _
    (img_compH D Θ (img_thin D Θ _) (img_thin D Θ _)))).trans (Θ.thin_idV f)
  cancelV f := (img_eq D Θ (img_cast D Θ _ _ _ _
    (img_compV D Θ (img_thin D Θ _) (img_thin D Θ _)))).trans (Θ.thin_idH f)

theorem gen_img {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
    {r : C.Hom b d} {α : D.Sq t bt l r} (hg : GeneratedByConn D (connOf D Θ) α) :
    Img D Θ α := by
  induction hg with
  | idV f => exact img_idV D Θ f
  | idH u => exact img_idH D Θ u
  | plus f => exact img_thin D Θ _
  | minus f => exact img_thin D Θ _
  | compH _ _ ih₁ ih₂ => exact img_compH D Θ ih₁ ih₂
  | compV _ _ ih₁ ih₂ => exact img_compV D Θ ih₁ ih₂

end Thin

theorem conn_ext {C : SmallCat} {D : EdgeSymDoubleCat C} {Γ₁ Γ₂ : ConnectionPair D}
    (hp : ∀ {a b : C.Obj} (f : C.Hom a b), Γ₁.plus f = Γ₂.plus f)
    (hm : ∀ {a b : C.Obj} (f : C.Hom a b), Γ₁.minus f = Γ₂.minus f) : Γ₁ = Γ₂ := by
  obtain ⟨p₁, m₁, _, _, _, _, _, _⟩ := Γ₁
  obtain ⟨p₂, m₂, _, _, _, _, _, _⟩ := Γ₂
  have e₁ : @p₁ = @p₂ := by
    funext a b f
    exact hp f
  have e₂ : @m₁ = @m₂ := by
    funext a b f
    exact hm f
  subst e₁
  subst e₂
  rfl

theorem thin_ext {C : SmallCat} {D : EdgeSymDoubleCat C} {Θ₁ Θ₂ : ThinStructure D}
    (h : ∀ {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
      (p : C.comp t r = C.comp l bt), Θ₁.thin p = Θ₂.thin p) : Θ₁ = Θ₂ := by
  obtain ⟨th₁, _, _, _, _⟩ := Θ₁
  obtain ⟨th₂, _, _, _, _⟩ := Θ₂
  have e : @th₁ = @th₂ := by
    funext a b c d t bt l r p
    exact h p
  subst e
  rfl

/-- Brown–Mosa: connection pairs correspond to thin structures. -/
def bmEquiv {C : SmallCat} (D : EdgeSymDoubleCat C) : ConnectionPair D ≃ ThinStructure D where
  toFun Γ := thinOf D Γ
  invFun Θ := connOf D Θ
  left_inv Γ := conn_ext (fun f => (gen_eq D Γ (GeneratedByConn.plus f)).symm)
    (fun f => (gen_eq D Γ (GeneratedByConn.minus f)).symm)
  right_inv Θ := thin_ext (fun _ => img_eq D Θ (gen_img D Θ (gen_thin D (connOf D Θ) _)))

theorem part2 {C : SmallCat} (D : EdgeSymDoubleCat C) (Γ : ConnectionPair D) :
    ∃ Θ : ThinStructure D,
      (∀ {a b} (f : C.Hom a b),
        Θ.thin (rfl : C.comp (C.id a) f = C.comp (C.id a) f) = Γ.plus f) ∧
      (∀ {a b} (f : C.Hom a b),
        Θ.thin (rfl : C.comp f (C.id b) = C.comp f (C.id b)) = Γ.minus f) ∧
      (∀ {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
         {l : C.Hom a c} {r : C.Hom b d} (α : D.Sq t bt l r),
        GeneratedByConn D Γ α ↔ ∃ h : C.comp t r = C.comp l bt, α = Θ.thin h) := by
  refine ⟨thinOf D Γ, fun f => (gen_eq D Γ (GeneratedByConn.plus f)).symm,
    fun f => (gen_eq D Γ (GeneratedByConn.minus f)).symm, fun α => ⟨fun hg => ?_, ?_⟩⟩
  · exact ⟨(gen_inv D Γ hg).1, gen_eq D Γ hg⟩
  · rintro ⟨h, rfl⟩
    exact gen_thin D Γ h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_44707.main :=
  ⟨fun D => ⟨Sol.bmEquiv D⟩, fun D Γ => Sol.part2 D Γ, fun C => ⟨Sol.isRAV C⟩,
    fun C X hX => Sol.uniq_iso C X hX, ⟨Sol.connQ, Sol.qα, Sol.connQ_not_gen⟩,
    Sol.noConn_empty⟩
