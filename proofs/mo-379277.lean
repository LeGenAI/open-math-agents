import OMAStatements.S_mo_379277

namespace Sol

open OMA.S_mo_379277

universe u v

-- Group lemmas

theorem g_cancel_right {G : Grp.{u}} {a b c : G.Carrier} (h : G.mul b a = G.mul c a) :
    b = c := by
  have h1 : G.mul (G.mul b a) (G.inv a) = G.mul (G.mul c a) (G.inv a) := by rw [h]
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_one] at h1
  exact h1

theorem g_inv_mul_of_mul_eq {G : Grp.{u}} {a b c : G.Carrier} (h : G.mul a b = c) :
    b = G.mul (G.inv a) c := by
  rw [← h, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul]

def conjBy (G : Grp.{u}) (a c : G.Carrier) : G.Carrier := G.mul (G.mul a c) (G.inv a)

theorem g_conj_aux {G : Grp.{u}} (a b c : G.Carrier) (hc : G.mul c b = G.mul b c) :
    G.mul (conjBy G a c) (G.mul a b) = G.mul (G.mul a b) c := by
  show G.mul (G.mul (G.mul a c) (G.inv a)) (G.mul a b) = G.mul (G.mul a b) c
  rw [G.mul_assoc (G.mul a c) (G.inv a), ← G.mul_assoc (G.inv a) a b, G.inv_mul_cancel,
    G.one_mul, G.mul_assoc a c b, hc, ← G.mul_assoc]

-- Groupoid lemmas

theorem grpd_inv_unique (C : Groupoid.{u}) {X Y : C.Obj} (a : C.Hom X Y) (b : C.Hom Y X)
    (h : C.comp a b = C.id X) : b = C.inv a := by
  calc b = C.comp (C.id Y) b := (C.id_comp b).symm
    _ = C.comp (C.comp (C.inv a) a) b := by rw [C.inv_comp]
    _ = C.comp (C.inv a) (C.comp a b) := C.comp_assoc _ _ _
    _ = C.comp (C.inv a) (C.id X) := by rw [h]
    _ = C.inv a := C.comp_id _

theorem functor_map_inv {C : Groupoid.{u}} {D : Groupoid.{v}} (F : GrpoidFunctor C D)
    {X Y : C.Obj} (a : C.Hom X Y) : F.map (C.inv a) = D.inv (F.map a) := by
  apply grpd_inv_unique
  rw [← F.map_comp, C.comp_inv, F.map_id]

theorem grpd_cancel_right (C : Groupoid.{u}) {X Y Z : C.Obj} (f f' : C.Hom X Y)
    (h : C.Hom Y Z) (e : C.comp f h = C.comp f' h) : f = f' := by
  calc f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp h (C.inv h)) := by rw [C.comp_inv]
    _ = C.comp (C.comp f h) (C.inv h) := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp f' h) (C.inv h) := by rw [e]
    _ = C.comp f' (C.comp h (C.inv h)) := C.comp_assoc _ _ _
    _ = C.comp f' (C.id Y) := by rw [C.comp_inv]
    _ = f' := C.comp_id f'

theorem iso_rel_congr {C : Groupoid.{u}} (X : C.Obj) (a b : C.Obj) (hab : IsoRel C a b) :
    Nonempty (C.Hom X a) = Nonempty (C.Hom X b) := by
  obtain ⟨k⟩ := hab
  apply propext
  refine Iff.intro ?_ ?_
  · intro hg
    obtain ⟨g⟩ := hg
    exact ⟨C.comp g k⟩
  · intro hg
    obtain ⟨g⟩ := hg
    exact ⟨C.comp g (C.inv k)⟩

theorem quot_iso {C : Groupoid.{u}} {X Y : C.Obj}
    (h : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y) : Nonempty (C.Hom X Y) := by
  have hP := congrArg (Quot.lift (fun Z => Nonempty (C.Hom X Z)) (iso_rel_congr X)) h
  exact Eq.mp hP ⟨C.id X⟩

-- Part 1

theorem part1 (C : Groupoid.{u}) (D : Groupoid.{v}) (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔
      (Bijective (pi0Map F) ∧ ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α)) := by
  refine Iff.intro ?_ ?_
  · intro hF
    obtain ⟨hff, hes⟩ := hF
    refine And.intro (And.intro ?_ ?_) (fun X => And.intro ?_ ?_)
    · intro a₁ a₂ h
      obtain ⟨X, rfl⟩ := Quot.exists_rep a₁
      obtain ⟨Y, rfl⟩ := Quot.exists_rep a₂
      have h' : Quot.mk (IsoRel D) (F.obj X) = Quot.mk (IsoRel D) (F.obj Y) := h
      obtain ⟨g⟩ := quot_iso h'
      obtain ⟨f, _, _⟩ := hff X Y g
      exact Quot.sound ⟨f⟩
    · intro b
      obtain ⟨Y, rfl⟩ := Quot.exists_rep b
      obtain ⟨X, hX⟩ := hes Y
      obtain ⟨g⟩ := hX
      exact ⟨Quot.mk (IsoRel C) X,
        (Quot.sound ⟨g⟩ : Quot.mk (IsoRel D) (F.obj X) = Quot.mk (IsoRel D) Y)⟩
    · intro α β h
      have h' : F.map α = F.map β := h
      obtain ⟨f, _, hu⟩ := hff X X (F.map α)
      exact (hu α rfl).trans (hu β h'.symm).symm
    · intro g
      obtain ⟨f, hf, _⟩ := hff X X g
      exact ⟨f, hf⟩
  · intro hP
    obtain ⟨⟨hinj, hsurj⟩, haut⟩ := hP
    refine And.intro ?_ ?_
    · intro X Y g
      have hq : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y :=
        hinj (Quot.mk (IsoRel C) X) (Quot.mk (IsoRel C) Y)
          (Quot.sound ⟨g⟩ : Quot.mk (IsoRel D) (F.obj X) = Quot.mk (IsoRel D) (F.obj Y))
      obtain ⟨h⟩ := quot_iso hq
      obtain ⟨α, hα⟩ := (haut X).2 (D.comp g (D.inv (F.map h)))
      have hα' : F.map α = D.comp g (D.inv (F.map h)) := hα
      refine ⟨C.comp α h, ?_, ?_⟩
      · rw [F.map_comp, hα', D.comp_assoc, D.inv_comp, D.comp_id]
      · intro f' hf'
        have key : C.comp f' (C.inv h) = α := by
          apply (haut X).1
          show F.map (C.comp f' (C.inv h)) = F.map α
          rw [F.map_comp, functor_map_inv F h, hf', hα']
        apply grpd_cancel_right C f' (C.comp α h) (C.inv h)
        rw [key, C.comp_assoc, C.comp_inv, C.comp_id]
    · intro Y
      obtain ⟨q, hq⟩ := hsurj (Quot.mk (IsoRel D) Y)
      obtain ⟨X, rfl⟩ := Quot.exists_rep q
      exact ⟨X, quot_iso (C := D) (X := F.obj X) (Y := Y) hq⟩

-- Extensionality

theorem pbunHom_ext {G : Grp.{u}} {M : Groupoid.{u}} {P Q : PBun G M} :
    ∀ {φ ψ : PBunHom P Q}, φ.map = ψ.map → φ = ψ
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

theorem pbunIso_ext {G : Grp.{u}} {M : Groupoid.{u}} {P Q : PBun G M} :
    ∀ {φ ψ : PBunIso P Q}, φ.toFun = ψ.toFun → φ.invFun = ψ.invFun → φ = ψ
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl => rfl

theorem chom_ext {G : Grp.{u}} {M : Groupoid.{u}} {f f' : ClassifyingFun G M} :
    ∀ {η θ : ClassifyingHom f f'}, η.atObj = θ.atObj → η = θ
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem sub_ext {α : Type u} {p : α → Prop} : ∀ {a b : Subtype p}, a.1 = b.1 → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

-- Part 2: full faithfulness

theorem hom_map_eq {G : Grp.{u}} {M : Groupoid.{u}} {f f' : ClassifyingFun G M}
    (h : PBunHom (pullbackPBun f) (pullbackPBun f')) (x : M.Obj) (g : G.Carrier) :
    h.map x g = G.mul (h.map x G.one) g := by
  have e : h.map x (G.mul G.one g) = G.mul (h.map x G.one) g := h.equivar x G.one g
  rw [G.one_mul] at e
  exact e

def etaOf {G : Grp.{u}} {M : Groupoid.{u}} {f f' : ClassifyingFun G M}
    (φ : PBunIso (pullbackPBun f) (pullbackPBun f')) : ClassifyingHom f f' where
  atObj x := φ.toFun.map x G.one
  nat {x y} γ := by
    show G.mul (φ.toFun.map y G.one) (f.map γ) = G.mul (f'.map γ) (φ.toFun.map x G.one)
    have e : φ.toFun.map y (G.mul (f.map γ) G.one) =
        G.mul (f'.map γ) (φ.toFun.map x G.one) := φ.toFun.comm_trans γ G.one
    rw [hom_map_eq φ.toFun y (G.mul (f.map γ) G.one), G.mul_one] at e
    exact e

theorem pf_map_etaOf {G : Grp.{u}} {M : Groupoid.{u}} {f f' : ClassifyingFun G M}
    (φ : PBunIso (pullbackPBun f) (pullbackPBun f')) :
    (pullbackFunctor G M).map (X := f) (Y := f') (etaOf φ) = ULift.up φ := by
  apply congrArg ULift.up
  apply pbunIso_ext
  · apply pbunHom_ext
    funext x g
    show G.mul (φ.toFun.map x G.one) g = φ.toFun.map x g
    exact (hom_map_eq φ.toFun x g).symm
  · apply pbunHom_ext
    funext x g
    show G.mul (G.inv (φ.toFun.map x G.one)) g = φ.invFun.map x g
    have e := φ.right_inv x g
    rw [hom_map_eq φ.toFun x (φ.invFun.map x g)] at e
    exact (g_inv_mul_of_mul_eq e).symm

theorem part2_ff {G : Grp.{u}} {M : Groupoid.{u}} (f f' : ClassifyingFun G M)
    (φ : PBunIso (pullbackPBun f) (pullbackPBun f')) (η : ClassifyingHom f f')
    (h : (pullbackFunctor G M).map (X := f) (Y := f') η = ULift.up φ) : η = etaOf φ := by
  apply chom_ext
  funext x
  have e : G.mul (η.atObj x) G.one = φ.toFun.map x G.one :=
    congrArg (fun (ψ : ULift.{u+1} (PBunIso (pullbackPBun f) (pullbackPBun f'))) =>
      ψ.down.toFun.map x G.one) h
  rw [G.mul_one] at e
  exact e

-- Part 2: essential surjectivity

noncomputable def tdiv {G : Grp.{u}} (T : GTorsor G) (p q : T.Carrier) : G.Carrier :=
  Classical.choose (T.free_trans p q)

theorem tdiv_spec {G : Grp.{u}} (T : GTorsor G) (p q : T.Carrier) : T.act p (tdiv T p q) = q :=
  (Classical.choose_spec (T.free_trans p q)).1

theorem tdiv_unique {G : Grp.{u}} (T : GTorsor G) (p q : T.Carrier) (g : G.Carrier)
    (h : T.act p g = q) : g = tdiv T p q :=
  (Classical.choose_spec (T.free_trans p q)).2 g h

noncomputable def sec {G : Grp.{u}} {M : Groupoid.{u}} (P : PBun G M) (x : M.Obj) :
    (P.fiber x).Carrier :=
  Classical.choice (P.fiber x).nonempty

noncomputable def classOf {G : Grp.{u}} {M : Groupoid.{u}} (P : PBun G M) :
    ClassifyingFun G M where
  map {x y} γ := tdiv (P.fiber y) (sec P y) (P.trans γ (sec P x))
  map_id x := by
    show tdiv (P.fiber x) (sec P x) (P.trans (M.id x) (sec P x)) = G.one
    refine (tdiv_unique _ _ _ _ ?_).symm
    rw [P.trans_id, (P.fiber x).act_one]
  map_comp {x y z} γ₁ γ₂ := by
    show tdiv (P.fiber z) (sec P z) (P.trans (M.comp γ₁ γ₂) (sec P x)) =
      G.mul (tdiv (P.fiber z) (sec P z) (P.trans γ₂ (sec P y)))
        (tdiv (P.fiber y) (sec P y) (P.trans γ₁ (sec P x)))
    refine (tdiv_unique _ _ _ _ ?_).symm
    rw [← (P.fiber z).act_mul, tdiv_spec, ← P.trans_act, tdiv_spec, P.trans_comp]

theorem classOf_spec {G : Grp.{u}} {M : Groupoid.{u}} (P : PBun G M) {x y : M.Obj}
    (γ : M.Hom x y) : (P.fiber y).act (sec P y) ((classOf P).map γ) = P.trans γ (sec P x) :=
  tdiv_spec _ _ _

noncomputable def isoOf {G : Grp.{u}} {M : Groupoid.{u}} (P : PBun G M) :
    PBunIso (pullbackPBun (classOf P)) P where
  toFun :=
    { map := fun x g => (P.fiber x).act (sec P x) g
      equivar := fun x (p : G.Carrier) g => by
        show (P.fiber x).act (sec P x) (G.mul p g) =
          (P.fiber x).act ((P.fiber x).act (sec P x) p) g
        rw [(P.fiber x).act_mul]
      comm_trans := fun {x y} γ (p : G.Carrier) => by
        show (P.fiber y).act (sec P y) (G.mul ((classOf P).map γ) p) =
          P.trans γ ((P.fiber x).act (sec P x) p)
        rw [← (P.fiber y).act_mul, classOf_spec, P.trans_act] }
  invFun :=
    { map := fun x q => tdiv (P.fiber x) (sec P x) q
      equivar := fun x q g => by
        show tdiv (P.fiber x) (sec P x) ((P.fiber x).act q g) =
          G.mul (tdiv (P.fiber x) (sec P x) q) g
        refine (tdiv_unique _ _ _ _ ?_).symm
        rw [← (P.fiber x).act_mul, tdiv_spec]
      comm_trans := fun {x y} γ q => by
        show tdiv (P.fiber y) (sec P y) (P.trans γ q) =
          G.mul ((classOf P).map γ) (tdiv (P.fiber x) (sec P x) q)
        refine (tdiv_unique _ _ _ _ ?_).symm
        rw [← (P.fiber y).act_mul, classOf_spec, ← P.trans_act, tdiv_spec] }
  left_inv := fun x g => by
    show tdiv (P.fiber x) (sec P x) ((P.fiber x).act (sec P x) g) = g
    exact (tdiv_unique _ _ _ g rfl).symm
  right_inv := fun x q => by
    show (P.fiber x).act (sec P x) (tdiv (P.fiber x) (sec P x) q) = q
    exact tdiv_spec _ _ _

theorem part2 (G : Grp.{u}) (M : Groupoid.{u}) : IsEquivFunctor (pullbackFunctor G M) := by
  refine And.intro ?_ ?_
  · intro f f' φ
    let ψ : PBunIso (pullbackPBun f) (pullbackPBun f') := ULift.down φ
    exact ⟨etaOf ψ, pf_map_etaOf ψ, fun η h => part2_ff f f' ψ η h⟩
  · intro P
    exact ⟨classOf (G := G) (M := M) P, ⟨ULift.up (isoOf P)⟩⟩

-- Part 3

theorem chom_eq_of_base {G : Grp.{u}} {M : Groupoid.{u}} (x₀ : M.Obj)
    (hM : ∀ x y : M.Obj, Nonempty (M.Hom x y)) {f : ClassifyingFun G M}
    (η θ : ClassifyingHom f f) (h : η.atObj x₀ = θ.atObj x₀) : η = θ := by
  apply chom_ext
  funext y
  obtain ⟨γ⟩ := hM x₀ y
  apply g_cancel_right (a := f.map γ)
  rw [η.nat γ, θ.nat γ, h]

theorem conj_key {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M) (x₀ : M.Obj)
    (c : G.Carrier) (hc : ∀ ℓ : M.Hom x₀ x₀, G.mul c (f.map ℓ) = G.mul (f.map ℓ) c)
    (p : ∀ y, M.Hom x₀ y) (y : M.Obj) (γ : M.Hom x₀ y) :
    G.mul (conjBy G (f.map (p y)) c) (f.map γ) = G.mul (f.map γ) c := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : M.Hom x₀ x₀, M.comp ℓ (p y) = γ :=
    ⟨M.comp γ (M.inv (p y)), by rw [M.comp_assoc, M.inv_comp, M.comp_id]⟩
  rw [f.map_comp]
  exact g_conj_aux _ _ _ (hc ℓ)

theorem nat_of_key {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M) (x₀ : M.Obj)
    (e : M.Obj → G.Carrier) (c : G.Carrier) (p : ∀ y, M.Hom x₀ y)
    (hkey : ∀ y (γ : M.Hom x₀ y), G.mul (e y) (f.map γ) = G.mul (f.map γ) c)
    {y z : M.Obj} (δ : M.Hom y z) : G.mul (e z) (f.map δ) = G.mul (f.map δ) (e y) := by
  have h1 := hkey z (M.comp (p y) δ)
  rw [f.map_comp] at h1
  have h2 := hkey y (p y)
  apply g_cancel_right (a := f.map (p y))
  rw [G.mul_assoc, h1, G.mul_assoc, ← h2, ← G.mul_assoc]

noncomputable def centHom {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M)
    (x₀ : M.Obj) (hM : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (c : G.Carrier)
    (hc : ∀ ℓ : M.Hom x₀ x₀, G.mul c (f.map ℓ) = G.mul (f.map ℓ) c) : ClassifyingHom f f where
  atObj y := conjBy G (f.map (Classical.choice (hM x₀ y))) c
  nat δ := nat_of_key f x₀ (fun y => conjBy G (f.map (Classical.choice (hM x₀ y))) c) c
    (fun y => Classical.choice (hM x₀ y))
    (conj_key f x₀ c hc (fun y => Classical.choice (hM x₀ y))) δ

theorem centHom_base {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M)
    (x₀ : M.Obj) (hM : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (c : G.Carrier)
    (hc : ∀ ℓ : M.Hom x₀ x₀, G.mul c (f.map ℓ) = G.mul (f.map ℓ) c) :
    (centHom f x₀ hM c hc).atObj x₀ = c := by
  have h := conj_key f x₀ c hc (fun y => Classical.choice (hM x₀ y)) x₀ (M.id x₀)
  rw [f.map_id, G.mul_one, G.one_mul] at h
  exact h

def autToCent {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M) (x₀ : M.Obj)
    (φ : PBunIso (pullbackPBun f) (pullbackPBun f)) : MonodromyCentralizer f x₀ :=
  ⟨(etaOf φ).atObj x₀, fun γ => (etaOf φ).nat γ⟩

theorem part3 (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj)
    (hM : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
        MonodromyCentralizer f x₀,
      Bijective e := by
  refine ⟨fun φ => autToCent f x₀ (ULift.down φ), And.intro ?_ ?_⟩
  · intro φ ψ h
    have h1 : (etaOf (f := f) (f' := f) (ULift.down φ)).atObj x₀ =
        (etaOf (f := f) (f' := f) (ULift.down ψ)).atObj x₀ :=
      congrArg Subtype.val h
    have h2 := chom_eq_of_base x₀ hM _ _ h1
    have h3 := pf_map_etaOf (f := f) (f' := f) (ULift.down φ)
    have h4 := pf_map_etaOf (f := f) (f' := f) (ULift.down ψ)
    have h5 := congrArg (fun η => (pullbackFunctor G M).map (X := f) (Y := f) η) h2
    exact h3.symm.trans (h5.trans h4)
  · intro c
    obtain ⟨c, hc⟩ := c
    refine ⟨(pullbackFunctor G M).map (X := f) (Y := f) (centHom f x₀ hM c hc), ?_⟩
    apply sub_ext
    show G.mul ((centHom f x₀ hM c hc).atObj x₀) G.one = c
    rw [G.mul_one]
    exact centHom_base f x₀ hM c hc

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_379277.main := by
  exact ⟨fun C D F => Sol.part1 C D F, fun G M => Sol.part2 G M,
    fun G M x₀ hM f => Sol.part3 G M x₀ hM f⟩
