import OMAStatements.S_mo_514550

namespace Sol

open OMA.S_mo_514550

/-! Bijections -/

theorem bij_inj {α β : Type} (e : Bijection α β) {a b : α} (h : e.toFun a = e.toFun b) :
    a = b :=
  (e.left_inv a).symm.trans ((congrArg e.invFun h).trans (e.left_inv b))

def bijSymm {α β : Type} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

theorem inv_natural {α β α' β' : Type} (e : Bijection α β) (e' : Bijection α' β')
    (f : α → α') (g : β → β') (h : ∀ a, e'.toFun (f a) = g (e.toFun a)) (b : β) :
    e'.invFun (g b) = f (e.invFun b) :=
  bij_inj e' ((e'.right_inv (g b)).trans
    ((congrArg g (e.right_inv b)).symm.trans (h (e.invFun b)).symm))

/-! Extensionality for cones and cocones -/

theorem cone_ext {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {X Y : C.Obj}
    {θ₁ θ₂ : Cone F X Y} (h : ∀ d, θ₁.leg d = θ₂.leg d) : θ₁ = θ₂ := by
  obtain ⟨l₁, c₁⟩ := θ₁
  obtain ⟨l₂, c₂⟩ := θ₂
  obtain rfl : l₁ = l₂ := funext h
  rfl

theorem cocone_ext {D : SmallCat} {C : Cat} {G : OpDiagramFunctor D C} {X Y : C.Obj}
    {ψ₁ ψ₂ : Cocone G X Y} (h : ∀ d, ψ₁.leg d = ψ₂.leg d) : ψ₁ = ψ₂ := by
  obtain ⟨l₁, c₁⟩ := ψ₁
  obtain ⟨l₂, c₂⟩ := ψ₂
  obtain rfl : l₁ = l₂ := funext h
  rfl

/-! Part 1: the duality condition versus the limit-colimit adjunction -/

section Part1
variable {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}

def adjOfStar (L : LimitData F) (K : ColimitData G) (S : StarEquiv F G) :
    Adjunction K.colimG L.limF where
  homEquiv X Y :=
    { toFun := fun h => (L.univ X Y).invFun ((S.equiv X Y).toFun ((K.univ X Y).toFun h))
      invFun := fun k => (K.univ X Y).invFun ((S.equiv X Y).invFun ((L.univ X Y).toFun k))
      left_inv := fun h => by simp only [Bijection.left_inv, Bijection.right_inv]
      right_inv := fun k => by simp only [Bijection.left_inv, Bijection.right_inv] }
  natural_left := by
    intro X' X Y f h
    show (L.univ X' Y).invFun ((S.equiv X' Y).toFun ((K.univ X' Y).toFun
        (C.comp (K.colimG.map f) h))) =
      C.comp f ((L.univ X Y).invFun ((S.equiv X Y).toFun ((K.univ X Y).toFun h)))
    rw [K.natural_left, S.natural_left]
    exact inv_natural (L.univ X Y) (L.univ X' Y) (fun k => C.comp f k)
      (fun θ => θ.precomp f) (fun k => L.natural_left f k) _
  natural_right := by
    intro X Y Y' h g
    show (L.univ X Y').invFun ((S.equiv X Y').toFun ((K.univ X Y').toFun (C.comp h g))) =
      C.comp ((L.univ X Y).invFun ((S.equiv X Y).toFun ((K.univ X Y).toFun h))) (L.limF.map g)
    rw [K.natural_right, S.natural_right]
    exact inv_natural (L.univ X Y) (L.univ X Y') (fun k => C.comp k (L.limF.map g))
      (fun θ => θ.postcomp g) (fun k => L.natural_right k g) _

def starOfAdj (L : LimitData F) (K : ColimitData G) (A : Adjunction K.colimG L.limF) :
    StarEquiv F G where
  equiv X Y :=
    { toFun := fun ψ => (L.univ X Y).toFun ((A.homEquiv X Y).toFun ((K.univ X Y).invFun ψ))
      invFun := fun θ => (K.univ X Y).toFun ((A.homEquiv X Y).invFun ((L.univ X Y).invFun θ))
      left_inv := fun ψ => by simp only [Bijection.left_inv, Bijection.right_inv]
      right_inv := fun θ => by simp only [Bijection.left_inv, Bijection.right_inv] }
  natural_left := by
    intro X' X Y f ψ
    have h1 : (K.univ X' Y).invFun (ψ.precomp f) =
        C.comp (K.colimG.map f) ((K.univ X Y).invFun ψ) :=
      inv_natural (K.univ X Y) (K.univ X' Y) (fun h => C.comp (K.colimG.map f) h)
        (fun ψ => ψ.precomp f) (fun h => K.natural_left f h) ψ
    show (L.univ X' Y).toFun ((A.homEquiv X' Y).toFun ((K.univ X' Y).invFun (ψ.precomp f))) =
      ((L.univ X Y).toFun ((A.homEquiv X Y).toFun ((K.univ X Y).invFun ψ))).precomp f
    rw [h1, A.natural_left, L.natural_left]
  natural_right := by
    intro X Y Y' ψ g
    have h1 : (K.univ X Y').invFun (ψ.postcomp g) = C.comp ((K.univ X Y).invFun ψ) g :=
      inv_natural (K.univ X Y) (K.univ X Y') (fun h => C.comp h g)
        (fun ψ => ψ.postcomp g) (fun h => K.natural_right h g) ψ
    show (L.univ X Y').toFun ((A.homEquiv X Y').toFun ((K.univ X Y').invFun (ψ.postcomp g))) =
      ((L.univ X Y).toFun ((A.homEquiv X Y).toFun ((K.univ X Y).invFun ψ))).postcomp g
    rw [h1, A.natural_right, L.natural_right]

end Part1

theorem part1 (D : SmallCat) (C : Cat) (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
    (L : LimitData F) (K : ColimitData G) :
    Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction K.colimG L.limF) :=
  ⟨fun ⟨S⟩ => ⟨adjOfStar L K S⟩, fun ⟨A⟩ => ⟨starOfAdj L K A⟩⟩

/-! Part 2a: adjunction diagrams satisfy the duality condition -/

theorem adjDiagram_inv_comm {D : SmallCat} {C : Cat} (A : AdjDiagram D C) {X Y : C.Obj}
    (θ : Cone A.F X Y) {d d' : D.Obj} (α : D.Hom d d') :
    C.comp (A.G.mapD α X) (((A.adj d).homEquiv X Y).invFun (θ.leg d)) =
      ((A.adj d').homEquiv X Y).invFun (θ.leg d') := by
  apply bij_inj ((A.adj d').homEquiv X Y)
  have s1 := A.mate α X Y (((A.adj d).homEquiv X Y).invFun (θ.leg d))
  have s2 := congrArg (fun (t : C.Hom X (A.F.obj d Y)) => C.comp t (A.F.mapD α Y))
    (Bijection.right_inv ((A.adj d).homEquiv X Y) (θ.leg d))
  exact s1.trans (s2.trans ((θ.comm α).trans
    (Bijection.right_inv ((A.adj d').homEquiv X Y) (θ.leg d')).symm))

def starOfAdjDiagram {D : SmallCat} {C : Cat} (A : AdjDiagram D C) : StarEquiv A.F A.G where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).toFun (ψ.leg d)
          comm := fun {d d'} α => (A.mate α X Y (ψ.leg d)).symm.trans
            (congrArg ((A.adj d').homEquiv X Y).toFun (ψ.comm α)) }
      invFun := fun θ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).invFun (θ.leg d)
          comm := fun {d d'} α => adjDiagram_inv_comm A θ α }
      left_inv := fun ψ => cocone_ext (fun d =>
        Bijection.left_inv ((A.adj d).homEquiv X Y) (ψ.leg d))
      right_inv := fun θ => cone_ext (fun d =>
        Bijection.right_inv ((A.adj d).homEquiv X Y) (θ.leg d)) }
  natural_left := fun {X' X Y} f ψ =>
    cone_ext (fun d => (A.adj d).natural_left f (ψ.leg d))
  natural_right := fun {X Y Y'} ψ g =>
    cone_ext (fun d => (A.adj d).natural_right (ψ.leg d) g)

/-! Part 2b: existence and uniqueness of the mate structure -/

section Part2b
variable {D : SmallCat} {C : Cat} (F : DiagramFunctor D C) (Gobj : D.Obj → EndoFunctor C)
  (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))

def unitP (d : D.Obj) (X : C.Obj) : C.Hom X (F.obj d ((Gobj d).obj X)) :=
  ((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id ((Gobj d).obj X))

def mateMap {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj) :
    C.Hom ((Gobj d').obj X) ((Gobj d).obj X) :=
  ((adj d').homEquiv X ((Gobj d).obj X)).invFun
    (C.comp (unitP F Gobj adj d X) (F.mapD α ((Gobj d).obj X)))

theorem toFun_eq_unit (d : D.Obj) {X Y : C.Obj} (h : C.Hom ((Gobj d).obj X) Y) :
    ((adj d).homEquiv X Y).toFun h = C.comp (unitP F Gobj adj d X) (F.mapC d h) :=
  (congrArg ((adj d).homEquiv X Y).toFun (C.id_comp h).symm).trans
    ((adj d).natural_right (C.id ((Gobj d).obj X)) h)

theorem toFun_map (d : D.Obj) {X Y : C.Obj} (f : C.Hom X Y) :
    ((adj d).homEquiv X ((Gobj d).obj Y)).toFun ((Gobj d).map f) =
      C.comp f (unitP F Gobj adj d Y) :=
  (congrArg ((adj d).homEquiv X ((Gobj d).obj Y)).toFun (C.comp_id ((Gobj d).map f)).symm).trans
    ((adj d).natural_left f (C.id ((Gobj d).obj Y)))

theorem toFun_mateMap {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj) :
    ((adj d').homEquiv X ((Gobj d).obj X)).toFun (mateMap F Gobj adj α X) =
      C.comp (unitP F Gobj adj d X) (F.mapD α ((Gobj d).obj X)) :=
  ((adj d').homEquiv X ((Gobj d).obj X)).right_inv
    (C.comp (unitP F Gobj adj d X) (F.mapD α ((Gobj d).obj X)))

theorem mateMap_mate {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj)
    (h : C.Hom ((Gobj d).obj X) Y) :
    ((adj d').homEquiv X Y).toFun (C.comp (mateMap F Gobj adj α X) h) =
      C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y) := by
  have s1 := (adj d').natural_right (mateMap F Gobj adj α X) h
  have s2 := congrArg (fun (t : C.Hom X (F.obj d' ((Gobj d).obj X))) => C.comp t (F.mapC d' h))
    (toFun_mateMap F Gobj adj α X)
  have s3 := C.comp_assoc (unitP F Gobj adj d X) (F.mapD α ((Gobj d).obj X)) (F.mapC d' h)
  have s4 := congrArg (C.comp (unitP F Gobj adj d X)) (F.interchange α h).symm
  have s5 := (C.comp_assoc (unitP F Gobj adj d X) (F.mapC d h) (F.mapD α Y)).symm
  have s6 := congrArg (fun (t : C.Hom X (F.obj d Y)) => C.comp t (F.mapD α Y))
    (toFun_eq_unit F Gobj adj d h).symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

theorem mate_determined {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj)
    (m : C.Hom ((Gobj d').obj X) ((Gobj d).obj X))
    (hm : ∀ (Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d').homEquiv X Y).toFun (C.comp m h) =
        C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) :
    m = mateMap F Gobj adj α X := by
  apply bij_inj ((adj d').homEquiv X ((Gobj d).obj X))
  have s1 := congrArg ((adj d').homEquiv X ((Gobj d).obj X)).toFun (C.comp_id m).symm
  have s2 := hm ((Gobj d).obj X) (C.id ((Gobj d).obj X))
  exact s1.trans (s2.trans (toFun_mateMap F Gobj adj α X).symm)

end Part2b

theorem part2b (D : SmallCat) (C : Cat) (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d)) :
    ∃ (mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj,
        C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
      (∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id ((Gobj d).obj X)) ∧
      (∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
        mapD (D.comp α β) X = C.comp (mapD β X) (mapD α X)) ∧
      (∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
        C.comp (mapD α X) ((Gobj d).map f) = C.comp ((Gobj d').map f) (mapD α Y)) ∧
      (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
        ((adj d').homEquiv X Y).toFun (C.comp (mapD α X) h) =
          C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) ∧
      (∀ (mapD' : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj,
          C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
        (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
          ((adj d').homEquiv X Y).toFun (C.comp (mapD' α X) h) =
            C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) →
        ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
          mapD' α X = mapD α X) := by
  refine ⟨fun {d d'} α X => mateMap F Gobj adj α X, ?_, ?_, ?_, ?_, ?_⟩
  · intro d X
    refine (mate_determined F Gobj adj (D.id d) X (C.id ((Gobj d).obj X))
      (fun Y h => ?_)).symm
    have s1 := congrArg ((adj d).homEquiv X Y).toFun (C.id_comp h)
    have s2 := (C.comp_id (((adj d).homEquiv X Y).toFun h)).symm
    have s3 := congrArg (C.comp (((adj d).homEquiv X Y).toFun h)) (F.mapD_id d Y).symm
    exact s1.trans (s2.trans s3)
  · intro a b c α β X
    refine (mate_determined F Gobj adj (D.comp α β) X
      (C.comp (mateMap F Gobj adj β X) (mateMap F Gobj adj α X)) (fun Y h => ?_)).symm
    have s1 := congrArg ((adj c).homEquiv X Y).toFun
      (C.comp_assoc (mateMap F Gobj adj β X) (mateMap F Gobj adj α X) h)
    have s2 := mateMap_mate F Gobj adj β X Y (C.comp (mateMap F Gobj adj α X) h)
    have s3 := congrArg (fun (t : C.Hom X (F.obj b Y)) => C.comp t (F.mapD β Y))
      (mateMap_mate F Gobj adj α X Y h)
    have s4 := C.comp_assoc (((adj a).homEquiv X Y).toFun h) (F.mapD α Y) (F.mapD β Y)
    have s5 := congrArg (C.comp (((adj a).homEquiv X Y).toFun h)) (F.mapD_comp α β Y).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  · intro d d' α X Y f
    apply bij_inj ((adj d').homEquiv X ((Gobj d).obj Y))
    have s1 := mateMap_mate F Gobj adj α X ((Gobj d).obj Y) ((Gobj d).map f)
    have s2 := congrArg (fun (t : C.Hom X (F.obj d ((Gobj d).obj Y))) =>
      C.comp t (F.mapD α ((Gobj d).obj Y))) (toFun_map F Gobj adj d f)
    have s3 := C.comp_assoc f (unitP F Gobj adj d Y) (F.mapD α ((Gobj d).obj Y))
    have s4 := congrArg (C.comp f) (toFun_mateMap F Gobj adj α Y).symm
    have s5 := ((adj d').natural_left f (mateMap F Gobj adj α Y)).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  · intro d d' α X Y h
    exact mateMap_mate F Gobj adj α X Y h
  · intro mapD' h' d d' α X
    exact mate_determined F Gobj adj α X (mapD' α X) (fun Y h => h' α X Y h)

/-! Part 3a: shapes with an initial object -/

section Init
variable {D : SmallCat} (I : InitialObj D) {C : Cat}

theorem initCone_comm (F : DiagramFunctor D C) {X Y : C.Obj} (k : C.Hom X (F.obj I.init Y))
    {d d' : D.Obj} (α : D.Hom d d') :
    C.comp (C.comp k (F.mapD (I.toObj d) Y)) (F.mapD α Y) = C.comp k (F.mapD (I.toObj d') Y) := by
  rw [C.comp_assoc, ← F.mapD_comp, I.unique d' (D.comp (I.toObj d) α)]

def initCone (F : DiagramFunctor D C) {X Y : C.Obj} (k : C.Hom X (F.obj I.init Y)) :
    Cone F X Y where
  leg d := C.comp k (F.mapD (I.toObj d) Y)
  comm α := initCone_comm I F k α

theorem initCone_self (F : DiagramFunctor D C) {X Y : C.Obj} (k : C.Hom X (F.obj I.init Y)) :
    C.comp k (F.mapD (I.toObj I.init) Y) = k := by
  rw [← I.unique I.init (D.id I.init), F.mapD_id, C.comp_id]

theorem initCone_post (F : DiagramFunctor D C) {X Y Y' : C.Obj} (h : C.Hom X (F.obj I.init Y))
    (g : C.Hom Y Y') (d : D.Obj) :
    C.comp (C.comp h (F.mapC I.init g)) (F.mapD (I.toObj d) Y') =
      C.comp (C.comp h (F.mapD (I.toObj d) Y)) (F.mapC d g) := by
  rw [C.comp_assoc, F.interchange, C.comp_assoc]

def initLimit (F : DiagramFunctor D C) : LimitData F where
  limF := F.eval I.init
  univ X Y :=
    { toFun := fun k => initCone I F k
      invFun := fun θ => θ.leg I.init
      left_inv := fun k => initCone_self I F k
      right_inv := fun θ => cone_ext (fun d => θ.comm (I.toObj d)) }
  natural_left := fun {X' X Y} f h =>
    cone_ext (fun d => C.comp_assoc f h (F.mapD (I.toObj d) Y))
  natural_right := fun {X Y Y'} h g =>
    cone_ext (fun d => initCone_post I F h g d)

theorem initCocone_comm (G : OpDiagramFunctor D C) {X Y : C.Obj}
    (h : C.Hom (G.obj I.init X) Y) {d d' : D.Obj} (α : D.Hom d d') :
    C.comp (G.mapD α X) (C.comp (G.mapD (I.toObj d) X) h) =
      C.comp (G.mapD (I.toObj d') X) h := by
  rw [← C.comp_assoc, ← G.mapD_comp, I.unique d' (D.comp (I.toObj d) α)]

def initCocone (G : OpDiagramFunctor D C) {X Y : C.Obj} (h : C.Hom (G.obj I.init X) Y) :
    Cocone G X Y where
  leg d := C.comp (G.mapD (I.toObj d) X) h
  comm α := initCocone_comm I G h α

theorem initCocone_self (G : OpDiagramFunctor D C) {X Y : C.Obj}
    (h : C.Hom (G.obj I.init X) Y) :
    C.comp (G.mapD (I.toObj I.init) X) h = h := by
  rw [← I.unique I.init (D.id I.init), G.mapD_id, C.id_comp]

theorem initCocone_pre (G : OpDiagramFunctor D C) {X' X Y : C.Obj} (f : C.Hom X' X)
    (h : C.Hom (G.obj I.init X) Y) (d : D.Obj) :
    C.comp (G.mapD (I.toObj d) X') (C.comp (G.mapC I.init f) h) =
      C.comp (G.mapC d f) (C.comp (G.mapD (I.toObj d) X) h) := by
  rw [← C.comp_assoc, G.interchange, C.comp_assoc]

def initColimit (G : OpDiagramFunctor D C) : ColimitData G where
  colimG := G.eval I.init
  univ X Y :=
    { toFun := fun h => initCocone I G h
      invFun := fun ψ => ψ.leg I.init
      left_inv := fun h => initCocone_self I G h
      right_inv := fun ψ => cocone_ext (fun d => ψ.comm (I.toObj d)) }
  natural_left := fun {X' X Y} f h =>
    cocone_ext (fun d => initCocone_pre I G f h d)
  natural_right := fun {X Y Y'} h g =>
    cocone_ext (fun d => (C.comp_assoc (G.mapD (I.toObj d) X) h g).symm)

end Init

theorem part3a (D : SmallCat) (I : InitialObj D) (C : Cat)
    (F : DiagramFunctor D C) (G : OpDiagramFunctor D C) :
    Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction (G.eval I.init) (F.eval I.init)) :=
  part1 D C F G (initLimit I F) (initColimit I G)

/-! Part 3b: the product-exponential adjunction diagram on the walking arrow -/

def expF : DiagramFunctor arrowCat typeCat where
  obj := fun _ (X : Type) => Bool → X
  mapD := fun {_ _} _ (X : Type) (φ : Bool → X) => φ
  mapC := fun _ {X Y : Type} (f : X → Y) (φ : Bool → X) (b : Bool) => f (φ b)
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => rfl
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} _ => rfl

def expG : OpDiagramFunctor arrowCat typeCat where
  obj := fun _ (X : Type) => X × Bool
  mapD := fun {_ _} _ (X : Type) (p : X × Bool) => p
  mapC := fun _ {X Y : Type} (f : X → Y) (p : X × Bool) => (f p.1, p.2)
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => rfl
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} _ => rfl

def expAdj (d : Bool) : Adjunction (expG.eval d) (expF.eval d) where
  homEquiv := fun (X Y : Type) =>
    { toFun := fun (h : X × Bool → Y) (x : X) (b : Bool) => h (x, b)
      invFun := fun (k : X → Bool → Y) (p : X × Bool) => k p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left := fun {_ _ _} _ _ => rfl
  natural_right := fun {_ _ _} _ _ => rfl

def expDiagram : AdjDiagram arrowCat typeCat where
  F := expF
  G := expG
  adj := expAdj
  mate := by
    intro _ _ _ _ _ _
    rfl

theorem bool_pigeon (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem no_bij_fun_bool : ¬Nonempty (Bijection (Bool → Bool) Bool) := by
  rintro ⟨e⟩
  rcases bool_pigeon (e.toFun (fun _ => true)) (e.toFun (fun _ => false))
      (e.toFun (fun b => b)) with h | h | h
  · exact absurd (congrFun (bij_inj e h) true) (by decide)
  · exact absurd (congrFun (bij_inj e h) false) (by decide)
  · exact absurd (congrFun (bij_inj e h) true) (by decide)

theorem no_bij_fun_unit : ¬Nonempty (Bijection (Bool → Bool) Unit) := by
  rintro ⟨e⟩
  have h : e.toFun (fun _ => true) = e.toFun (fun _ => false) := rfl
  exact absurd (congrFun (bij_inj e h) true) (by decide)

/-! Part 3c: a pair satisfying the duality condition but not adjoint at the terminal end -/

def arrowInit : InitialObj arrowCat where
  init := false
  toObj := fun _ => PLift.up (Or.inl rfl)
  unique := fun _ _ => rfl

theorem arrow_back {d d' : Bool} (α : PLift (d = false ∨ d' = true)) (h : PLift (d' = false)) :
    d = false := by
  rcases α with ⟨hα | hα⟩
  · exact hα
  · exact absurd (hα.symm.trans h.down) (by decide)

def cutF : DiagramFunctor arrowCat typeCat where
  obj := fun (d : Bool) (X : Type) => PLift (d = false) → X
  mapD := fun {d d'} α (X : Type) (φ : PLift (d = false) → X) (h : PLift (d' = false)) =>
    φ ⟨arrow_back α h⟩
  mapC := fun d {X Y : Type} (f : X → Y) (φ : PLift (d = false) → X)
    (h : PLift (d = false)) => f (φ h)
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => rfl
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} _ => rfl

def idG : OpDiagramFunctor arrowCat typeCat where
  obj := fun _ (X : Type) => X
  mapD := fun {_ _} _ (X : Type) (x : X) => x
  mapC := fun _ {X Y : Type} (f : X → Y) => f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => rfl
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} _ => rfl

def cutAdj : Adjunction (idG.eval false) (cutF.eval false) where
  homEquiv := fun (X Y : Type) =>
    { toFun := fun (h : X → Y) (x : X) (_ : PLift (false = false)) => h x
      invFun := fun (k : X → PLift (false = false) → Y) (x : X) => k x ⟨rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left := fun {_ _ _} _ _ => rfl
  natural_right := fun {_ _ _} _ _ => rfl

theorem cutStar : Nonempty (StarEquiv cutF idG) :=
  (part3a arrowCat arrowInit typeCat cutF idG).2 ⟨cutAdj⟩

theorem no_adj_true : ¬Nonempty (Adjunction (idG.eval true) (cutF.eval true)) := by
  rintro ⟨A⟩
  have k : typeCat.Hom ((idG.eval true).obj Unit) Empty :=
    (A.homEquiv Unit Empty).invFun (fun _ (h : PLift (true = false)) => absurd h.down (by decide))
  exact (k () : Empty).elim

/-! Part 4: span, discrete diagonal, pointed rigidity -/

def starOfSingletons {D : SmallCat} {C : Cat} {F : DiagramFunctor D C}
    {G : OpDiagramFunctor D C}
    (c : ∀ X Y : C.Obj, Cone F X Y) (hc : ∀ (X Y : C.Obj) (θ₁ θ₂ : Cone F X Y), θ₁ = θ₂)
    (k : ∀ X Y : C.Obj, Cocone G X Y) (hk : ∀ (X Y : C.Obj) (ψ₁ ψ₂ : Cocone G X Y), ψ₁ = ψ₂) :
    StarEquiv F G where
  equiv X Y :=
    { toFun := fun _ => c X Y
      invFun := fun _ => k X Y
      left_inv := fun _ => hk X Y _ _
      right_inv := fun _ => hc X Y _ _ }
  natural_left := fun {X' _ Y} _ _ => hc X' Y _ _
  natural_right := fun {X _ Y'} _ _ => hc X Y' _ _

def spanConeLeg (P : PointedCat) (X Y : P.cat.Obj) :
    (d : SpanObj) → P.cat.Hom X ((pointedSpanF P).obj d Y)
  | SpanObj.left => P.toZero X
  | SpanObj.right => P.toZero X
  | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)

theorem spanConeLeg_comm (P : PointedCat) (X Y : P.cat.Obj) {d d' : SpanObj}
    (α : SpanHom d d') :
    P.cat.comp (spanConeLeg P X Y d) ((pointedSpanF P).mapD α Y) = spanConeLeg P X Y d' := by
  cases α with
  | id => cases d <;> exact P.cat.comp_id _
  | leftToCenter => rfl
  | rightToCenter => rfl

def spanCone (P : PointedCat) (X Y : P.cat.Obj) : Cone (pointedSpanF P) X Y where
  leg := spanConeLeg P X Y
  comm := fun {_ _} α => spanConeLeg_comm P X Y α

theorem spanCone_leg (P : PointedCat) {X Y : P.cat.Obj} (θ : Cone (pointedSpanF P) X Y)
    (d : SpanObj) : θ.leg d = spanConeLeg P X Y d := by
  have hl : θ.leg SpanObj.left = P.toZero X := P.toZero_unique X (θ.leg SpanObj.left)
  cases d with
  | left => exact hl
  | right => exact P.toZero_unique X (θ.leg SpanObj.right)
  | center =>
    exact (θ.comm SpanHom.leftToCenter).symm.trans
      (congrArg (fun (t : P.cat.Hom X P.zero) => P.cat.comp t (P.fromZero Y)) hl)

theorem spanCone_unique (P : PointedCat) (X Y : P.cat.Obj)
    (θ₁ θ₂ : Cone (pointedSpanF P) X Y) : θ₁ = θ₂ :=
  cone_ext (fun d => (spanCone_leg P θ₁ d).trans (spanCone_leg P θ₂ d).symm)

def spanCoconeLeg (P : PointedCat) (X Y : P.cat.Obj) :
    (d : SpanObj) → P.cat.Hom ((pointedSpanG P).obj d X) Y
  | SpanObj.left => P.fromZero Y
  | SpanObj.right => P.fromZero Y
  | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)

theorem spanCoconeLeg_comm (P : PointedCat) (X Y : P.cat.Obj) {d d' : SpanObj}
    (α : SpanHom d d') :
    P.cat.comp ((pointedSpanG P).mapD α X) (spanCoconeLeg P X Y d) = spanCoconeLeg P X Y d' := by
  cases α with
  | id => cases d <;> exact P.cat.id_comp _
  | leftToCenter => rfl
  | rightToCenter => rfl

def spanCocone (P : PointedCat) (X Y : P.cat.Obj) : Cocone (pointedSpanG P) X Y where
  leg := spanCoconeLeg P X Y
  comm := fun {_ _} α => spanCoconeLeg_comm P X Y α

theorem spanCocone_leg (P : PointedCat) {X Y : P.cat.Obj} (ψ : Cocone (pointedSpanG P) X Y)
    (d : SpanObj) : ψ.leg d = spanCoconeLeg P X Y d := by
  have hl : ψ.leg SpanObj.left = P.fromZero Y := P.fromZero_unique Y (ψ.leg SpanObj.left)
  cases d with
  | left => exact hl
  | right => exact P.fromZero_unique Y (ψ.leg SpanObj.right)
  | center =>
    exact (ψ.comm SpanHom.leftToCenter).symm.trans
      (congrArg (fun (t : P.cat.Hom P.zero Y) => P.cat.comp (P.toZero X) t) hl)

theorem spanCocone_unique (P : PointedCat) (X Y : P.cat.Obj)
    (ψ₁ ψ₂ : Cocone (pointedSpanG P) X Y) : ψ₁ = ψ₂ :=
  cocone_ext (fun d => (spanCocone_leg P ψ₁ d).trans (spanCocone_leg P ψ₂ d).symm)

def spanStar (P : PointedCat) : StarEquiv (pointedSpanF P) (pointedSpanG P) :=
  starOfSingletons (fun X Y => spanCone P X Y) (spanCone_unique P)
    (fun X Y => spanCocone P X Y) (spanCocone_unique P)

def discreteStar (C : Cat) : StarEquiv (discreteDiagF C) (discreteDiagG C) where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := ψ.leg
          comm := fun {d d'} α =>
            (C.comp_id (ψ.leg d)).trans ((C.id_comp (ψ.leg d)).symm.trans (ψ.comm α)) }
      invFun := fun θ =>
        { leg := θ.leg
          comm := fun {d d'} α =>
            (C.id_comp (θ.leg d)).trans ((C.comp_id (θ.leg d)).symm.trans (θ.comm α)) }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left := fun {_ _ _} _ _ => rfl
  natural_right := fun {_ _ _} _ _ => rfl

def coconeToZero (P : PointedCat) {D : SmallCat} (G : OpDiagramFunctor D P.cat)
    (X : P.cat.Obj) : Cocone G X P.zero where
  leg d := P.toZero (G.obj d X)
  comm _ := P.toZero_unique _ _

theorem coconeToZero_unique (P : PointedCat) {D : SmallCat} {G : OpDiagramFunctor D P.cat}
    {X : P.cat.Obj} (ψ₁ ψ₂ : Cocone G X P.zero) : ψ₁ = ψ₂ :=
  cocone_ext (fun d => (P.toZero_unique _ (ψ₁.leg d)).trans (P.toZero_unique _ (ψ₂.leg d)).symm)

def coneFromZero (P : PointedCat) {D : SmallCat} (F : DiagramFunctor D P.cat)
    (Y : P.cat.Obj) : Cone F P.zero Y where
  leg d := P.fromZero (F.obj d Y)
  comm _ := P.fromZero_unique _ _

theorem coneFromZero_unique (P : PointedCat) {D : SmallCat} {F : DiagramFunctor D P.cat}
    {Y : P.cat.Obj} (θ₁ θ₂ : Cone F P.zero Y) : θ₁ = θ₂ :=
  cone_ext (fun d =>
    (P.fromZero_unique _ (θ₁.leg d)).trans (P.fromZero_unique _ (θ₂.leg d)).symm)

theorem pointed_rigid (P : PointedCat) (D : SmallCat) (F : DiagramFunctor D P.cat)
    (G : OpDiagramFunctor D P.cat) (S : StarEquiv F G) :
    (∀ X : P.cat.Obj, Nonempty (Cone F X P.zero) ∧ ∀ θ₁ θ₂ : Cone F X P.zero, θ₁ = θ₂) ∧
    (∀ Y : P.cat.Obj, Nonempty (Cocone G P.zero Y) ∧ ∀ ψ₁ ψ₂ : Cocone G P.zero Y, ψ₁ = ψ₂) :=
  ⟨fun X => ⟨⟨(S.equiv X P.zero).toFun (coconeToZero P G X)⟩,
      fun θ₁ θ₂ => bij_inj (bijSymm (S.equiv X P.zero)) (coconeToZero_unique P _ _)⟩,
   fun Y => ⟨⟨(S.equiv P.zero Y).invFun (coneFromZero P F Y)⟩,
      fun ψ₁ ψ₂ => bij_inj (S.equiv P.zero Y) (coneFromZero_unique P _ _)⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_514550.main :=
  ⟨fun D C F G L K => Sol.part1 D C F G L K,
   ⟨fun _ _ A => ⟨Sol.starOfAdjDiagram A⟩,
    fun D C F Gobj adj => Sol.part2b D C F Gobj adj⟩,
   ⟨fun D I C F G => Sol.part3a D I C F G,
    ⟨Sol.expDiagram, ⟨Bool, Sol.no_bij_fun_bool, Sol.no_bij_fun_unit⟩,
      ⟨Sol.starOfAdjDiagram Sol.expDiagram⟩⟩,
    ⟨Sol.cutF, Sol.idG, Sol.cutStar, Sol.no_adj_true⟩⟩,
   ⟨fun P => ⟨Sol.spanStar P⟩, fun C => ⟨Sol.discreteStar C⟩,
    fun P D F G hS => hS.elim (Sol.pointed_rigid P D F G)⟩⟩
