import OMAStatements.S_mo_415320

namespace Sol

open OMA.S_mo_415320

noncomputable section

/-! Dependent equalities over the base -/

theorem overEq_inj {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f f' : S.Hom a₁ b₁} {g : S.Hom a₂ b₂} (h : OverEq ha hb f g) (h' : OverEq ha hb f' g) :
    f = f' := by
  subst ha hb
  have e1 : f = g := h
  have e2 : f' = g := h'
  exact e1.trans e2.symm

theorem overEq_comp {S : Cat} {a₁ a₂ b₁ b₂ c₁ c₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {hc : c₁ = c₂} {f : S.Hom a₁ b₁} {f' : S.Hom a₂ b₂} {g : S.Hom b₁ c₁} {g' : S.Hom b₂ c₂}
    (hf : OverEq ha hb f f') (hg : OverEq hb hc g g') :
    OverEq ha hc (S.comp g f) (S.comp g' f') := by
  subst ha hb hc
  have e1 : f = f' := hf
  have e2 : g = g' := hg
  subst e1 e2
  exact rfl

theorem overEq_trans {S : Cat} {a₁ a₂ a₃ b₁ b₂ b₃ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {ha' : a₂ = a₃} {hb' : b₂ = b₃} {f : S.Hom a₁ b₁} {g : S.Hom a₂ b₂} {k : S.Hom a₃ b₃}
    (h1 : OverEq ha hb f g) (h2 : OverEq ha' hb' g k) :
    OverEq (ha.trans ha') (hb.trans hb') f k := by
  subst ha hb ha' hb'
  have e1 : f = g := h1
  have e2 : g = k := h2
  subst e1 e2
  exact rfl

theorem overEq_retarget {S : Cat} {a₀ b₀ s : S.Obj} {hb : b₀ = a₀} {f : S.Hom a₀ b₀}
    (h : OverEq rfl hb f (S.id a₀)) (hs : a₀ = s) (hb' : b₀ = s) :
    OverEq hs hb' f (S.id s) := by
  subst hs
  subst hb
  exact h

theorem overEq_retarget' {S : Cat} {a₀ b₀ s : S.Obj} {hb : b₀ = a₀} {g : S.Hom b₀ a₀}
    (h : OverEq hb rfl g (S.id a₀)) (hs : a₀ = s) (hb' : b₀ = s) :
    OverEq hb' hs g (S.id s) := by
  subst hs
  subst hb
  exact h

theorem overEq_inv {S : Cat} {a₀ b₀ : S.Obj} {hb : b₀ = a₀} {f : S.Hom a₀ b₀}
    {g : S.Hom b₀ a₀} (hf : OverEq rfl hb f (S.id a₀)) (hgf : S.comp g f = S.id a₀) :
    OverEq hb rfl g (S.id a₀) := by
  subst hb
  have e : f = S.id _ := hf
  subst e
  rw [S.comp_id] at hgf
  exact hgf

theorem overEq_inv' {S : Cat} {a₀ b₀ : S.Obj} {hb : b₀ = a₀} {g : S.Hom b₀ a₀}
    {f : S.Hom a₀ b₀} (hg : OverEq hb rfl g (S.id a₀)) (hgf : S.comp g f = S.id a₀) :
    OverEq rfl hb f (S.id a₀) := by
  subst hb
  have e : g = S.id _ := hg
  subst e
  rw [S.id_comp] at hgf
  exact hgf

theorem over_comp {E S : Cat} {p : Fun E S} {X Y Z : E.Obj} {a b c : S.Obj}
    {hX : p.obj X = a} {hY : p.obj Y = b} {hZ : p.obj Z = c}
    {u : E.Hom X Y} {v : E.Hom Y Z} {f : S.Hom a b} {g : S.Hom b c}
    (hu : OverEq hX hY (p.map u) f) (hv : OverEq hY hZ (p.map v) g) :
    OverEq hX hZ (p.map (E.comp v u)) (S.comp g f) := by
  rw [p.map_comp]
  exact overEq_comp hu hv

theorem over_id {E S : Cat} {p : Fun E S} {X : E.Obj} {a : S.Obj} (hX : p.obj X = a) :
    OverEq hX hX (p.map (E.id X)) (S.id a) := by
  rw [p.map_id]
  subst hX
  exact rfl

theorem map_inv_comp {E S : Cat} (p : Fun E S) {X Y : E.Obj} (f : E.Hom X Y) (g : E.Hom Y X)
    (h : E.comp g f = E.id X) : S.comp (p.map g) (p.map f) = S.id (p.obj X) := by
  rw [← p.map_comp, h, p.map_id]

/-! Generic category lemmas -/

theorem fun_ext {C D : Cat} {F G : Fun C D} (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ {x y : C.Obj} (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  obtain ⟨Fo, Fm, Fid, Fcomp⟩ := F
  obtain ⟨Go, Gm, Gid, Gcomp⟩ := G
  obtain rfl : Fo = Go := funext hobj
  obtain rfl : @Fm = @Gm := by
    funext x y f
    exact eq_of_heq (hmap f)
  rfl

theorem natTrans_ext {C D : Cat} {F G : Fun C D} {α β : NatTrans F G}
    (h : ∀ x, α.app x = β.app x) : α = β := by
  obtain ⟨a1, n1⟩ := α
  obtain ⟨a2, n2⟩ := β
  obtain rfl : a1 = a2 := funext h
  rfl

def natIsoRefl {C D : Cat} (F : Fun C D) : NatIso F F where
  hom := ⟨fun x => D.id (F.obj x), fun f => (D.comp_id _).trans (D.id_comp _).symm⟩
  inv := ⟨fun x => D.id (F.obj x), fun f => (D.comp_id _).trans (D.id_comp _).symm⟩
  hom_inv x := D.id_comp _
  inv_hom x := D.id_comp _

def natIsoOfInv {C D : Cat} {F G : Fun C D} (η : NatTrans F G)
    (iv : ∀ x, D.Hom (G.obj x) (F.obj x))
    (h1 : ∀ x, D.comp (η.app x) (iv x) = D.id (G.obj x))
    (h2 : ∀ x, D.comp (iv x) (η.app x) = D.id (F.obj x)) : NatIso F G where
  hom := η
  inv :=
    { app := iv
      naturality := fun {x y} f => by
        calc D.comp (F.map f) (iv x)
            = D.comp (D.comp (iv y) (η.app y)) (D.comp (F.map f) (iv x)) := by
              rw [h2 y, D.id_comp]
          _ = D.comp (iv y) (D.comp (D.comp (η.app y) (F.map f)) (iv x)) := by
              simp only [D.comp_assoc]
          _ = D.comp (iv y) (D.comp (D.comp (G.map f) (η.app x)) (iv x)) := by
              rw [η.naturality f]
          _ = D.comp (iv y) (G.map f) := by
              rw [D.comp_assoc, h1 x, D.comp_id] }
  hom_inv := h1
  inv_hom := h2

/-! Fibres, cartesian and cocartesian morphisms -/

theorem fhom_ext {E S : Cat} {p : Fun E S} {s : S.Obj} {X Y : FiberObj p s}
    {f g : FiberHom p X Y} (h : f.mor = g.mor) : f = g := by
  obtain ⟨fm, fo⟩ := f
  obtain ⟨gm, go⟩ := g
  obtain rfl : fm = gm := h
  rfl

abbrev fid {E S : Cat} {p : Fun E S} {s : S.Obj} (X : FiberObj p s) : FiberHom p X X :=
  ⟨E.id X.ob, over_id X.over⟩

theorem fcomp_over {E S : Cat} {p : Fun E S} {s : S.Obj} {X Y Z : FiberObj p s}
    (g : FiberHom p Y Z) (f : FiberHom p X Y) :
    OverEq X.over Z.over (p.map (E.comp g.mor f.mor)) (S.id s) := by
  have h := over_comp f.over g.over
  rw [S.id_comp] at h
  exact h

abbrev fcomp {E S : Cat} {p : Fun E S} {s : S.Obj} {X Y Z : FiberObj p s}
    (g : FiberHom p Y Z) (f : FiberHom p X Y) : FiberHom p X Z :=
  ⟨E.comp g.mor f.mor, fcomp_over g f⟩

abbrev sid {S : Cat} {s : S.Obj} (a : SliceObj S s) : SliceHom a a :=
  ⟨S.id a.dom, S.comp_id a.hom⟩

abbrev scomp {S : Cat} {s : S.Obj} {a b c : SliceObj S s} (β : SliceHom b c)
    (α : SliceHom a b) : SliceHom a c :=
  ⟨S.comp β.mor α.mor, by rw [← S.comp_assoc, β.comm, α.comm]⟩

theorem fib_cart_ext {E S : Cat} {p : Fun E S} {s : S.Obj} {Z X : FiberObj p s} {W : E.Obj}
    {c : E.Hom X.ob W} (hc : CartesianData p c) {v₁ v₂ : FiberHom p Z X}
    (h : E.comp c v₁.mor = E.comp c v₂.mor) : v₁ = v₂ :=
  fhom_ext (hc.factor_uniq (E.comp c v₁.mor) (p.map v₁.mor) v₁.mor v₂.mor rfl rfl h.symm
    (overEq_inj v₂.over v₁.over))

theorem fib_cocart_ext {E S : Cat} {p : Fun E S} {s : S.Obj} {Y Z : FiberObj p s} {W : E.Obj}
    {k : E.Hom W Y.ob} (hk : CocartesianData p k) {v₁ v₂ : FiberHom p Y Z}
    (h : E.comp v₁.mor k = E.comp v₂.mor k) : v₁ = v₂ :=
  fhom_ext (hk.factor_uniq (E.comp v₁.mor k) (p.map v₁.mor) v₁.mor v₂.mor rfl rfl h.symm
    (overEq_inj v₂.over v₁.over))

theorem cart_uniq {E S : Cat} {p : Fun E S} {X Y Z : E.Obj} {c : E.Hom X Y}
    (hc : CartesianData p c) {a z : S.Obj} {hX : p.obj X = a} {hZ : p.obj Z = z}
    {g : S.Hom z a} {v₁ v₂ : E.Hom Z X} (h : E.comp c v₁ = E.comp c v₂)
    (h1 : OverEq hZ hX (p.map v₁) g) (h2 : OverEq hZ hX (p.map v₂) g) : v₁ = v₂ :=
  hc.factor_uniq (E.comp c v₁) (p.map v₁) v₁ v₂ rfl rfl h.symm (overEq_inj h2 h1)

theorem cart_gen {E S : Cat} {p : Fun E S} {a b z : S.Obj} {X : FiberObj p a}
    {Y : FiberObj p b} {Z : FiberObj p z} {f : S.Hom a b} {c : E.Hom X.ob Y.ob}
    (hc : CartesianData p c) (hcf : OverEq X.over Y.over (p.map c) f)
    (g : S.Hom z a) (u : E.Hom Z.ob Y.ob) (hu : OverEq Z.over Y.over (p.map u) (S.comp f g)) :
    ∃ v : E.Hom Z.ob X.ob, E.comp c v = u ∧ OverEq Z.over X.over (p.map v) g := by
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  obtain ⟨Z, hZ⟩ := Z
  subst hX hY hZ
  have hcf' : p.map c = f := hcf
  subst hcf'
  have hu' : S.comp (p.map c) g = p.map u :=
    (show p.map u = S.comp (p.map c) g from hu).symm
  exact ⟨hc.factor u g hu', hc.factor_comp u g hu', hc.factor_over u g hu'⟩

theorem cocart_gen {E S : Cat} {p : Fun E S} {a b z : S.Obj} {X : FiberObj p a}
    {Y : FiberObj p b} {Z : FiberObj p z} {f : S.Hom a b} {k : E.Hom X.ob Y.ob}
    (hk : CocartesianData p k) (hkf : OverEq X.over Y.over (p.map k) f)
    (g : S.Hom b z) (u : E.Hom X.ob Z.ob) (hu : OverEq X.over Z.over (p.map u) (S.comp g f)) :
    ∃ v : E.Hom Y.ob Z.ob, E.comp v k = u ∧ OverEq Y.over Z.over (p.map v) g := by
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  obtain ⟨Z, hZ⟩ := Z
  subst hX hY hZ
  have hkf' : p.map k = f := hkf
  subst hkf'
  have hu' : S.comp g (p.map k) = p.map u :=
    (show p.map u = S.comp g (p.map k) from hu).symm
  exact ⟨hk.factor u g hu', hk.factor_comp u g hu', hk.factor_over u g hu'⟩

theorem cart_vert {E S : Cat} {p : Fun E S} {a b : S.Obj} {X Z : FiberObj p a}
    {Y : FiberObj p b} {f : S.Hom a b} {c : E.Hom X.ob Y.ob} (hc : CartesianData p c)
    (hcf : OverEq X.over Y.over (p.map c) f) (u : E.Hom Z.ob Y.ob)
    (hu : OverEq Z.over Y.over (p.map u) f) :
    ∃ v : FiberHom p Z X, E.comp c v.mor = u := by
  obtain ⟨v, h1, h2⟩ := cart_gen hc hcf (S.id a) u (by rw [S.comp_id]; exact hu)
  exact ⟨⟨v, h2⟩, h1⟩

theorem cocart_vert {E S : Cat} {p : Fun E S} {a b : S.Obj} {X : FiberObj p a}
    {Y Z : FiberObj p b} {f : S.Hom a b} {k : E.Hom X.ob Y.ob} (hk : CocartesianData p k)
    (hkf : OverEq X.over Y.over (p.map k) f) (u : E.Hom X.ob Z.ob)
    (hu : OverEq X.over Z.over (p.map u) f) :
    ∃ v : FiberHom p Y Z, E.comp v.mor k = u := by
  obtain ⟨v, h1, h2⟩ := cocart_gen hk hkf (S.id b) u (by rw [S.id_comp]; exact hu)
  exact ⟨⟨v, h2⟩, h1⟩

theorem heq_of_cocart {E S : Cat} {p : Fun E S} {s : S.Obj} {W₁ W₂ T₁ T₂ : FiberObj p s}
    (h₁ : W₁ = T₁) (h₂ : W₂ = T₂) (m : FiberHom p W₁ W₂) (m' : FiberHom p T₁ T₂)
    {e e₂ : E.Obj} (k : E.Hom e T₁.ob) (hk : CocartesianData p k)
    (k₂ : E.Hom e₂ T₂.ob) (u : E.Hom e e₂)
    (hm : E.comp m.mor (Eq.ndrec (motive := fun w => E.Hom e w.ob) k h₁.symm) =
      E.comp (Eq.ndrec (motive := fun w => E.Hom e₂ w.ob) k₂ h₂.symm) u)
    (hm' : E.comp m'.mor k = E.comp k₂ u) : HEq m m' := by
  subst h₁ h₂
  exact heq_of_eq (fib_cocart_ext hk (hm.trans hm'.symm))

theorem bm_over {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) {X Y : P.total.Obj}
    {a b : S.Obj} {hX : P.proj.obj X = a} {hY : P.proj.obj Y = b} {f : S.Hom a b}
    {u : P.total.Hom X Y} (h : OverEq hX hY (P.proj.map u) f) :
    OverEq ((H.comm_obj X).trans hX) ((H.comm_obj Y).trans hY) (Q.proj.map (H.toFun.map u)) f :=
  overEq_trans (H.comm_map u) h

abbrev fob {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) (s : S.Obj)
    (X : FiberObj P.proj s) : FiberObj Q.proj s :=
  ⟨H.toFun.obj X.ob, (H.comm_obj X.ob).trans X.over⟩

abbrev fmap {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) (s : S.Obj)
    {X Y : FiberObj P.proj s} (f : FiberHom P.proj X Y) : FiberHom Q.proj (fob H s X) (fob H s Y) :=
  ⟨H.toFun.map f.mor, bm_over H f.over⟩

/-! Part 1: pushforward and pullback functors and their adjunction -/

section Part1

variable {S : Cat} (P : BicartFib S) {a b : S.Obj} (ψ : S.Hom a b)

theorem pb_map_ex {X X' : FiberObj P.proj b} (f : FiberHom P.proj X X') :
    ∃ v : FiberHom P.proj (P.pbObj ψ X) (P.pbObj ψ X'),
      P.total.comp (P.pbMor ψ X') v.mor = P.total.comp f.mor (P.pbMor ψ X) := by
  have h := over_comp (P.pbOver ψ X) f.over
  rw [S.id_comp] at h
  exact cart_vert (P.pbCart ψ X') (P.pbOver ψ X') _ h

def pbMap {X X' : FiberObj P.proj b} (f : FiberHom P.proj X X') :
    FiberHom P.proj (P.pbObj ψ X) (P.pbObj ψ X') :=
  Classical.choose (pb_map_ex P ψ f)

theorem pbMap_spec {X X' : FiberObj P.proj b} (f : FiberHom P.proj X X') :
    P.total.comp (P.pbMor ψ X') (pbMap P ψ f).mor = P.total.comp f.mor (P.pbMor ψ X) :=
  Classical.choose_spec (pb_map_ex P ψ f)

theorem pbMap_id (X : FiberObj P.proj b) :
    pbMap P ψ (fid X) = fid (P.pbObj ψ X) := by
  apply fib_cart_ext (P.pbCart ψ X)
  show P.total.comp (P.pbMor ψ X) (pbMap P ψ (fid X)).mor =
    P.total.comp (P.pbMor ψ X) (P.total.id (P.pbObj ψ X).ob)
  rw [pbMap_spec]
  show P.total.comp (P.total.id X.ob) (P.pbMor ψ X) =
    P.total.comp (P.pbMor ψ X) (P.total.id (P.pbObj ψ X).ob)
  rw [P.total.id_comp, P.total.comp_id]

theorem pbMap_comp {X Y Z : FiberObj P.proj b} (g : FiberHom P.proj Y Z)
    (f : FiberHom P.proj X Y) :
    pbMap P ψ (fcomp g f) =
      fcomp (pbMap P ψ g) (pbMap P ψ f) := by
  apply fib_cart_ext (P.pbCart ψ Z)
  show P.total.comp (P.pbMor ψ Z) (pbMap P ψ (fcomp g f)).mor =
    P.total.comp (P.pbMor ψ Z) (P.total.comp (pbMap P ψ g).mor (pbMap P ψ f).mor)
  rw [pbMap_spec]
  show P.total.comp (P.total.comp g.mor f.mor) (P.pbMor ψ X) =
    P.total.comp (P.pbMor ψ Z) (P.total.comp (pbMap P ψ g).mor (pbMap P ψ f).mor)
  rw [← P.total.comp_assoc (P.pbMor ψ Z), pbMap_spec, P.total.comp_assoc g.mor (P.pbMor ψ Y),
    pbMap_spec, P.total.comp_assoc]

theorem pf_map_ex {Y Y' : FiberObj P.proj a} (f : FiberHom P.proj Y Y') :
    ∃ v : FiberHom P.proj (P.pfObj ψ Y) (P.pfObj ψ Y'),
      P.total.comp v.mor (P.pfMor ψ Y) = P.total.comp (P.pfMor ψ Y') f.mor := by
  have h := over_comp f.over (P.pfOver ψ Y')
  rw [S.comp_id] at h
  exact cocart_vert (P.pfCocart ψ Y) (P.pfOver ψ Y) _ h

def pfMap {Y Y' : FiberObj P.proj a} (f : FiberHom P.proj Y Y') :
    FiberHom P.proj (P.pfObj ψ Y) (P.pfObj ψ Y') :=
  Classical.choose (pf_map_ex P ψ f)

theorem pfMap_spec {Y Y' : FiberObj P.proj a} (f : FiberHom P.proj Y Y') :
    P.total.comp (pfMap P ψ f).mor (P.pfMor ψ Y) = P.total.comp (P.pfMor ψ Y') f.mor :=
  Classical.choose_spec (pf_map_ex P ψ f)

theorem pfMap_id (Y : FiberObj P.proj a) :
    pfMap P ψ (fid Y) = fid (P.pfObj ψ Y) := by
  apply fib_cocart_ext (P.pfCocart ψ Y)
  show P.total.comp (pfMap P ψ (fid Y)).mor (P.pfMor ψ Y) =
    P.total.comp (P.total.id (P.pfObj ψ Y).ob) (P.pfMor ψ Y)
  rw [pfMap_spec]
  show P.total.comp (P.pfMor ψ Y) (P.total.id Y.ob) =
    P.total.comp (P.total.id (P.pfObj ψ Y).ob) (P.pfMor ψ Y)
  rw [P.total.id_comp, P.total.comp_id]

theorem pfMap_comp {X Y Z : FiberObj P.proj a} (g : FiberHom P.proj Y Z)
    (f : FiberHom P.proj X Y) :
    pfMap P ψ (fcomp g f) =
      fcomp (pfMap P ψ g) (pfMap P ψ f) := by
  apply fib_cocart_ext (P.pfCocart ψ X)
  show P.total.comp (pfMap P ψ (fcomp g f)).mor (P.pfMor ψ X) =
    P.total.comp (P.total.comp (pfMap P ψ g).mor (pfMap P ψ f).mor) (P.pfMor ψ X)
  rw [pfMap_spec]
  show P.total.comp (P.pfMor ψ Z) (P.total.comp g.mor f.mor) =
    P.total.comp (P.total.comp (pfMap P ψ g).mor (pfMap P ψ f).mor) (P.pfMor ψ X)
  rw [P.total.comp_assoc (pfMap P ψ g).mor, pfMap_spec,
    ← P.total.comp_assoc (pfMap P ψ g).mor (P.pfMor ψ Y), pfMap_spec, P.total.comp_assoc]

def pfFun : Fun (fiberCat P.proj a) (fiberCat P.proj b) where
  obj Y := P.pfObj ψ Y
  map f := pfMap P ψ f
  map_id Y := pfMap_id P ψ Y
  map_comp g f := pfMap_comp P ψ g f

def pbFun : Fun (fiberCat P.proj b) (fiberCat P.proj a) where
  obj X := P.pbObj ψ X
  map f := pbMap P ψ f
  map_id X := pbMap_id P ψ X
  map_comp g f := pbMap_comp P ψ g f

theorem unit_ex (Y : FiberObj P.proj a) :
    ∃ v : FiberHom P.proj Y (P.pbObj ψ (P.pfObj ψ Y)),
      P.total.comp (P.pbMor ψ (P.pfObj ψ Y)) v.mor = P.pfMor ψ Y :=
  cart_vert (Z := Y) (P.pbCart ψ (P.pfObj ψ Y)) (P.pbOver ψ (P.pfObj ψ Y)) (P.pfMor ψ Y)
    (P.pfOver ψ Y)

def unitM (Y : FiberObj P.proj a) : FiberHom P.proj Y (P.pbObj ψ (P.pfObj ψ Y)) :=
  Classical.choose (unit_ex P ψ Y)

theorem unitM_spec (Y : FiberObj P.proj a) :
    P.total.comp (P.pbMor ψ (P.pfObj ψ Y)) (unitM P ψ Y).mor = P.pfMor ψ Y :=
  Classical.choose_spec (unit_ex P ψ Y)

theorem counit_ex (X : FiberObj P.proj b) :
    ∃ v : FiberHom P.proj (P.pfObj ψ (P.pbObj ψ X)) X,
      P.total.comp v.mor (P.pfMor ψ (P.pbObj ψ X)) = P.pbMor ψ X :=
  cocart_vert (Z := X) (P.pfCocart ψ (P.pbObj ψ X)) (P.pfOver ψ (P.pbObj ψ X)) (P.pbMor ψ X)
    (P.pbOver ψ X)

def counitM (X : FiberObj P.proj b) : FiberHom P.proj (P.pfObj ψ (P.pbObj ψ X)) X :=
  Classical.choose (counit_ex P ψ X)

theorem counitM_spec (X : FiberObj P.proj b) :
    P.total.comp (counitM P ψ X).mor (P.pfMor ψ (P.pbObj ψ X)) = P.pbMor ψ X :=
  Classical.choose_spec (counit_ex P ψ X)

theorem unit_nat {Y Y' : FiberObj P.proj a} (f : FiberHom P.proj Y Y') :
    fcomp (pbMap P ψ (pfMap P ψ f)) (unitM P ψ Y) =
      fcomp (unitM P ψ Y') f := by
  apply fib_cart_ext (P.pbCart ψ (P.pfObj ψ Y'))
  show P.total.comp (P.pbMor ψ (P.pfObj ψ Y'))
      (P.total.comp (pbMap P ψ (pfMap P ψ f)).mor (unitM P ψ Y).mor) =
    P.total.comp (P.pbMor ψ (P.pfObj ψ Y')) (P.total.comp (unitM P ψ Y').mor f.mor)
  rw [← P.total.comp_assoc _ (pbMap P ψ (pfMap P ψ f)).mor, pbMap_spec, P.total.comp_assoc,
    unitM_spec, pfMap_spec, ← P.total.comp_assoc _ (unitM P ψ Y').mor, unitM_spec]

theorem counit_nat {X X' : FiberObj P.proj b} (g : FiberHom P.proj X X') :
    fcomp g (counitM P ψ X) =
      fcomp (counitM P ψ X') (pfMap P ψ (pbMap P ψ g)) := by
  apply fib_cocart_ext (P.pfCocart ψ (P.pbObj ψ X))
  show P.total.comp (P.total.comp g.mor (counitM P ψ X).mor) (P.pfMor ψ (P.pbObj ψ X)) =
    P.total.comp (P.total.comp (counitM P ψ X').mor (pfMap P ψ (pbMap P ψ g)).mor)
      (P.pfMor ψ (P.pbObj ψ X))
  rw [P.total.comp_assoc g.mor, counitM_spec, P.total.comp_assoc (counitM P ψ X').mor,
    pfMap_spec, ← P.total.comp_assoc (counitM P ψ X').mor, counitM_spec, pbMap_spec]

theorem left_tri (Y : FiberObj P.proj a) :
    fcomp (counitM P ψ (P.pfObj ψ Y)) (pfMap P ψ (unitM P ψ Y)) =
      fid (P.pfObj ψ Y) := by
  apply fib_cocart_ext (P.pfCocart ψ Y)
  show P.total.comp (P.total.comp (counitM P ψ (P.pfObj ψ Y)).mor (pfMap P ψ (unitM P ψ Y)).mor)
      (P.pfMor ψ Y) = P.total.comp (P.total.id (P.pfObj ψ Y).ob) (P.pfMor ψ Y)
  rw [P.total.comp_assoc, pfMap_spec, ← P.total.comp_assoc, counitM_spec, unitM_spec,
    P.total.id_comp]

theorem right_tri (X : FiberObj P.proj b) :
    fcomp (pbMap P ψ (counitM P ψ X)) (unitM P ψ (P.pbObj ψ X)) =
      fid (P.pbObj ψ X) := by
  apply fib_cart_ext (P.pbCart ψ X)
  show P.total.comp (P.pbMor ψ X)
      (P.total.comp (pbMap P ψ (counitM P ψ X)).mor (unitM P ψ (P.pbObj ψ X)).mor) =
    P.total.comp (P.pbMor ψ X) (P.total.id (P.pbObj ψ X).ob)
  rw [← P.total.comp_assoc, pbMap_spec, P.total.comp_assoc, unitM_spec, counitM_spec,
    P.total.comp_id]

def adj : Adjunction (pfFun P ψ) (pbFun P ψ) where
  unit := { app := fun Y => unitM P ψ Y, naturality := fun f => unit_nat P ψ f }
  counit := { app := fun X => counitM P ψ X, naturality := fun g => counit_nat P ψ g }
  left_triangle Y := left_tri P ψ Y
  right_triangle X := right_tri P ψ X

end Part1

theorem part1 (S : Cat) (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    ∃ (F : Fun (fiberCat P.proj s') (fiberCat P.proj s))
      (G : Fun (fiberCat P.proj s) (fiberCat P.proj s')),
      (∀ y, F.obj y = P.pfObj ψ y) ∧
      (∀ x, G.obj x = P.pbObj ψ x) ∧
      Nonempty (Adjunction F G) :=
  ⟨pfFun P ψ, pbFun P ψ, fun _ => rfl, fun _ => rfl, ⟨adj P ψ⟩⟩

/-! Part 2: the canonical counit functor and its rigidity -/

section Part2

variable {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)

theorem ctr_ex {a b : SliceObj S s} (α : SliceHom a b) :
    ∃ v : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob,
      P.total.comp (P.pbMor b.hom x) v = P.pbMor a.hom x ∧
      OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map v) α.mor := by
  have h : OverEq (P.pbObj a.hom x).over x.over (P.proj.map (P.pbMor a.hom x))
      (S.comp b.hom α.mor) := by
    rw [α.comm]
    exact P.pbOver a.hom x
  exact cart_gen (Z := P.pbObj a.hom x) (P.pbCart b.hom x) (P.pbOver b.hom x) α.mor
    (P.pbMor a.hom x) h

def ctr {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob :=
  Classical.choose (ctr_ex P x α)

theorem ctr_spec {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (P.pbMor b.hom x) (ctr P x α) = P.pbMor a.hom x :=
  (Classical.choose_spec (ctr_ex P x α)).1

theorem ctr_over {a b : SliceObj S s} (α : SliceHom a b) :
    OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map (ctr P x α)) α.mor :=
  (Classical.choose_spec (ctr_ex P x α)).2

theorem ctr_unique {a b : SliceObj S s} (α : SliceHom a b)
    (u : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob)
    (h1 : P.total.comp (P.pbMor b.hom x) u = P.pbMor a.hom x)
    (h2 : OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map u) α.mor) :
    u = ctr P x α :=
  cart_uniq (P.pbCart b.hom x) (h1.trans (ctr_spec P x α).symm) h2 (ctr_over P x α)

theorem ctr_id (a : SliceObj S s) :
    ctr P x (sid a) = P.total.id (P.pbObj a.hom x).ob :=
  (ctr_unique P x (sid a) (P.total.id (P.pbObj a.hom x).ob)
    (P.total.comp_id _) (over_id (P.pbObj a.hom x).over)).symm

theorem ctr_comp {a b c : SliceObj S s} (β : SliceHom b c) (α : SliceHom a b) :
    ctr P x (scomp β α) = P.total.comp (ctr P x β) (ctr P x α) := by
  have h1 : P.total.comp (P.pbMor c.hom x) (P.total.comp (ctr P x β) (ctr P x α)) =
      P.pbMor a.hom x := by
    rw [← P.total.comp_assoc, ctr_spec, ctr_spec]
  exact (ctr_unique P x (scomp β α) _ h1
    (over_comp (ctr_over P x α) (ctr_over P x β))).symm

theorem cmap_ex {a b : SliceObj S s} (α : SliceHom a b) :
    ∃ v : FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) (P.pfObj b.hom (P.pbObj b.hom x)),
      P.total.comp v.mor (P.pfMor a.hom (P.pbObj a.hom x)) =
        P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (ctr P x α) := by
  have h := over_comp (ctr_over P x α) (P.pfOver b.hom (P.pbObj b.hom x))
  rw [α.comm] at h
  exact cocart_vert (P.pfCocart a.hom (P.pbObj a.hom x)) (P.pfOver a.hom (P.pbObj a.hom x)) _ h

def cmap {a b : SliceObj S s} (α : SliceHom a b) :
    FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) (P.pfObj b.hom (P.pbObj b.hom x)) :=
  Classical.choose (cmap_ex P x α)

theorem cmap_spec {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (cmap P x α).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
      P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (ctr P x α) :=
  Classical.choose_spec (cmap_ex P x α)

theorem cmap_id (a : SliceObj S s) :
    cmap P x (sid a) =
      fid (P.pfObj a.hom (P.pbObj a.hom x)) := by
  apply fib_cocart_ext (P.pfCocart a.hom (P.pbObj a.hom x))
  show P.total.comp (cmap P x (sid a)).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
    P.total.comp (P.total.id (P.pfObj a.hom (P.pbObj a.hom x)).ob)
      (P.pfMor a.hom (P.pbObj a.hom x))
  rw [cmap_spec, ctr_id, P.total.comp_id, P.total.id_comp]

theorem cmap_comp {a b c : SliceObj S s} (β : SliceHom b c) (α : SliceHom a b) :
    cmap P x (scomp β α) = fcomp (cmap P x β) (cmap P x α) := by
  apply fib_cocart_ext (P.pfCocart a.hom (P.pbObj a.hom x))
  show P.total.comp (cmap P x (scomp β α)).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
    P.total.comp (P.total.comp (cmap P x β).mor (cmap P x α).mor)
      (P.pfMor a.hom (P.pbObj a.hom x))
  rw [cmap_spec, ctr_comp, P.total.comp_assoc (cmap P x β).mor, cmap_spec,
    ← P.total.comp_assoc (cmap P x β).mor, cmap_spec, P.total.comp_assoc]

theorem ceps_ex (a : SliceObj S s) :
    ∃ v : FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) x,
      P.total.comp v.mor (P.pfMor a.hom (P.pbObj a.hom x)) = P.pbMor a.hom x :=
  cocart_vert (Z := x) (P.pfCocart a.hom (P.pbObj a.hom x)) (P.pfOver a.hom (P.pbObj a.hom x))
    (P.pbMor a.hom x) (P.pbOver a.hom x)

def ceps (a : SliceObj S s) : FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) x :=
  Classical.choose (ceps_ex P x a)

theorem ceps_spec (a : SliceObj S s) :
    P.total.comp (ceps P x a).mor (P.pfMor a.hom (P.pbObj a.hom x)) = P.pbMor a.hom x :=
  Classical.choose_spec (ceps_ex P x a)

def canCoun : Fun (sliceCat S s) (fiberCat P.proj s) where
  obj a := P.pfObj a.hom (P.pbObj a.hom x)
  map α := cmap P x α
  map_id a := cmap_id P x a
  map_comp β α := cmap_comp P x β α

theorem ceps_nat {a b : SliceObj S s} (α : SliceHom a b) :
    fcomp (fid x) (ceps P x a) =
      fcomp (ceps P x b) (cmap P x α) := by
  apply fib_cocart_ext (P.pfCocart a.hom (P.pbObj a.hom x))
  show P.total.comp (P.total.comp (P.total.id x.ob) (ceps P x a).mor)
      (P.pfMor a.hom (P.pbObj a.hom x)) =
    P.total.comp (P.total.comp (ceps P x b).mor (cmap P x α).mor)
      (P.pfMor a.hom (P.pbObj a.hom x))
  rw [P.total.id_comp, ceps_spec, P.total.comp_assoc, cmap_spec, ← P.total.comp_assoc,
    ceps_spec, ctr_spec]

def canEps : NatTrans (canCoun P x) (Fun.const (sliceCat S s) (fiberCat P.proj s) x) where
  app a := ceps P x a
  naturality α := ceps_nat P x α

theorem isCounit_can : IsCounitFunctor P s x (canCoun P x) (canEps P x) := by
  refine ⟨fun a => rfl, fun a => ceps_spec P x a, ?_⟩
  intro a b α u h1 h2
  have hu := ctr_unique P x α u h1 h2
  subst hu
  exact cmap_spec P x α

theorem rigid_coun {coun : Fun (sliceCat S s) (fiberCat P.proj s)}
    {eps : NatTrans coun (Fun.const (sliceCat S s) (fiberCat P.proj s) x)}
    (h : IsCounitFunctor P s x coun eps) : coun = canCoun P x := by
  obtain ⟨hobj, _, h2⟩ := h
  refine fun_ext (G := canCoun P x) hobj ?_
  intro a b α
  exact heq_of_cocart (hobj a) (hobj b) (coun.map α) (cmap P x α)
    (P.pfMor a.hom (P.pbObj a.hom x)) (P.pfCocart a.hom (P.pbObj a.hom x))
    (P.pfMor b.hom (P.pbObj b.hom x)) (ctr P x α)
    (h2 α (ctr P x α) (ctr_spec P x α) (ctr_over P x α)) (cmap_spec P x α)

theorem rigid_eps {eps : NatTrans (canCoun P x) (Fun.const (sliceCat S s) (fiberCat P.proj s) x)}
    (h : IsCounitFunctor P s x (canCoun P x) eps) : eps = canEps P x := by
  obtain ⟨hobj, h1, _⟩ := h
  apply natTrans_ext
  intro a
  apply fib_cocart_ext (P.pfCocart a.hom (P.pbObj a.hom x))
  exact (h1 a).trans (ceps_spec P x a).symm

end Part2

theorem part2 (S : Cat) (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    (∃ (coun : Fun (sliceCat S s) (fiberCat P.proj s))
       (eps : NatTrans coun (Fun.const (sliceCat S s) (fiberCat P.proj s) x)),
       IsCounitFunctor P s x coun eps) ∧
    (∀ (coun₁ : Fun (sliceCat S s) (fiberCat P.proj s))
        (eps₁ : NatTrans coun₁ (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
        (coun₂ : Fun (sliceCat S s) (fiberCat P.proj s))
        (eps₂ : NatTrans coun₂ (Fun.const (sliceCat S s) (fiberCat P.proj s) x)),
      IsCounitFunctor P s x coun₁ eps₁ →
      IsCounitFunctor P s x coun₂ eps₂ →
      ∃ Φ : NatIso coun₁ coun₂,
        ∀ a, (fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a) = eps₁.app a) := by
  refine ⟨⟨canCoun P x, canEps P x, isCounit_can P x⟩, ?_⟩
  intro coun₁ eps₁ coun₂ eps₂ h₁ h₂
  obtain rfl := rigid_coun P x h₁
  obtain rfl := rigid_eps P x h₁
  obtain rfl := rigid_coun P x h₂
  obtain rfl := rigid_eps P x h₂
  exact ⟨natIsoRefl _, fun a => (fiberCat P.proj s).comp_id _⟩

/-! Part 3: equivalences of bicartesian fibrations -/

section Part3

variable {S : Cat} {P Q : BicartFib S}

def unitHom (E : BicartEquiv P Q) (s : S.Obj) (X : FiberObj P.proj s) :
    FiberHom P.proj X ((fiberFun E.invMor s).obj ((fiberFun E.toMor s).obj X)) :=
  ⟨E.unitIso.hom.app X.ob, overEq_retarget (E.unit_over X.ob) X.over _⟩

def unitInv (E : BicartEquiv P Q) (s : S.Obj) (X : FiberObj P.proj s) :
    FiberHom P.proj ((fiberFun E.invMor s).obj ((fiberFun E.toMor s).obj X)) X :=
  ⟨E.unitIso.inv.app X.ob, overEq_retarget' (overEq_inv (E.unit_over X.ob)
    (map_inv_comp P.proj _ _ (E.unitIso.inv_hom X.ob))) X.over _⟩

def counitHom (E : BicartEquiv P Q) (s : S.Obj) (Y : FiberObj Q.proj s) :
    FiberHom Q.proj ((fiberFun E.toMor s).obj ((fiberFun E.invMor s).obj Y)) Y :=
  ⟨E.counitIso.hom.app Y.ob, overEq_retarget' (E.counit_over Y.ob) Y.over _⟩

def counitInv (E : BicartEquiv P Q) (s : S.Obj) (Y : FiberObj Q.proj s) :
    FiberHom Q.proj Y ((fiberFun E.toMor s).obj ((fiberFun E.invMor s).obj Y)) :=
  ⟨E.counitIso.inv.app Y.ob, overEq_retarget (overEq_inv' (E.counit_over Y.ob)
    (map_inv_comp Q.proj _ _ (E.counitIso.hom_inv Y.ob))) Y.over _⟩

def fibEquiv (E : BicartEquiv P Q) (s : S.Obj) :
    CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s) where
  toFun := fiberFun E.toMor s
  invFun := fiberFun E.invMor s
  unitIso :=
    { hom := { app := fun X => unitHom E s X
               naturality := fun f => fhom_ext (E.unitIso.hom.naturality f.mor) }
      inv := { app := fun X => unitInv E s X
               naturality := fun f => fhom_ext (E.unitIso.inv.naturality f.mor) }
      hom_inv := fun X => fhom_ext (E.unitIso.hom_inv X.ob)
      inv_hom := fun X => fhom_ext (E.unitIso.inv_hom X.ob) }
  counitIso :=
    { hom := { app := fun Y => counitHom E s Y
               naturality := fun f => fhom_ext (E.counitIso.hom.naturality f.mor) }
      inv := { app := fun Y => counitInv E s Y
               naturality := fun f => fhom_ext (E.counitIso.inv.naturality f.mor) }
      hom_inv := fun Y => fhom_ext (E.counitIso.hom_inv Y.ob)
      inv_hom := fun Y => fhom_ext (E.counitIso.inv_hom Y.ob) }

variable (H : BicartMor P Q) {s : S.Obj} (x : FiberObj P.proj s)

theorem th_ex (a : SliceObj S s) :
    ∃ v : FiberHom Q.proj (fob H a.dom (P.pbObj a.hom x))
        (Q.pbObj a.hom (fob H s x)),
      Q.total.comp (Q.pbMor a.hom (fob H s x)) v.mor =
        H.toFun.map (P.pbMor a.hom x) :=
  cart_vert (Z := fob H a.dom (P.pbObj a.hom x)) (Y := fob H s x)
    (Q.pbCart a.hom (fob H s x)) (Q.pbOver a.hom (fob H s x))
    (H.toFun.map (P.pbMor a.hom x)) (bm_over H (P.pbOver a.hom x))

def th (a : SliceObj S s) :
    FiberHom Q.proj (fob H a.dom (P.pbObj a.hom x))
      (Q.pbObj a.hom (fob H s x)) :=
  Classical.choose (th_ex H x a)

theorem th_spec (a : SliceObj S s) :
    Q.total.comp (Q.pbMor a.hom (fob H s x)) (th H x a).mor =
      H.toFun.map (P.pbMor a.hom x) :=
  Classical.choose_spec (th_ex H x a)

theorem thi_ex (a : SliceObj S s) :
    ∃ v : FiberHom Q.proj (Q.pbObj a.hom (fob H s x))
        (fob H a.dom (P.pbObj a.hom x)),
      Q.total.comp (H.toFun.map (P.pbMor a.hom x)) v.mor =
        Q.pbMor a.hom (fob H s x) :=
  cart_vert (X := fob H a.dom (P.pbObj a.hom x)) (Y := fob H s x)
    (Z := Q.pbObj a.hom (fob H s x))
    (H.preserves_cart _ (P.pbCart a.hom x)) (bm_over H (P.pbOver a.hom x))
    (Q.pbMor a.hom (fob H s x)) (Q.pbOver a.hom (fob H s x))

def thi (a : SliceObj S s) :
    FiberHom Q.proj (Q.pbObj a.hom (fob H s x))
      (fob H a.dom (P.pbObj a.hom x)) :=
  Classical.choose (thi_ex H x a)

theorem thi_spec (a : SliceObj S s) :
    Q.total.comp (H.toFun.map (P.pbMor a.hom x)) (thi H x a).mor =
      Q.pbMor a.hom (fob H s x) :=
  Classical.choose_spec (thi_ex H x a)

theorem th_thi (a : SliceObj S s) :
    fcomp (th H x a) (thi H x a) =
      fid (Q.pbObj a.hom (fob H s x)) := by
  apply fib_cart_ext (Q.pbCart a.hom (fob H s x))
  show Q.total.comp (Q.pbMor a.hom (fob H s x))
      (Q.total.comp (th H x a).mor (thi H x a).mor) =
    Q.total.comp (Q.pbMor a.hom (fob H s x))
      (Q.total.id (Q.pbObj a.hom (fob H s x)).ob)
  rw [← Q.total.comp_assoc, th_spec, thi_spec, Q.total.comp_id]

theorem thi_th (a : SliceObj S s) :
    fcomp (thi H x a) (th H x a) =
      fid (fob H a.dom (P.pbObj a.hom x)) := by
  apply fib_cart_ext (X := fob H a.dom (P.pbObj a.hom x))
    (H.preserves_cart _ (P.pbCart a.hom x))
  show Q.total.comp (H.toFun.map (P.pbMor a.hom x))
      (Q.total.comp (thi H x a).mor (th H x a).mor) =
    Q.total.comp (H.toFun.map (P.pbMor a.hom x))
      (Q.total.id (H.toFun.obj (P.pbObj a.hom x).ob))
  rw [← Q.total.comp_assoc, thi_spec, th_spec, Q.total.comp_id]

theorem th_thi_mor (a : SliceObj S s) :
    Q.total.comp (th H x a).mor (thi H x a).mor =
      Q.total.id (Q.pbObj a.hom (fob H s x)).ob :=
  congrArg FiberHom.mor (th_thi H x a)

theorem thi_th_mor (a : SliceObj S s) :
    Q.total.comp (thi H x a).mor (th H x a).mor =
      Q.total.id (H.toFun.obj (P.pbObj a.hom x).ob) :=
  congrArg FiberHom.mor (thi_th H x a)

theorem th_nat {a b : SliceObj S s} (α : SliceHom a b) :
    Q.total.comp (ctr Q (fob H s x) α) (th H x a).mor =
      Q.total.comp (th H x b).mor (H.toFun.map (ctr P x α)) := by
  have h1 := over_comp (th H x a).over (ctr_over Q (fob H s x) α)
  rw [S.comp_id] at h1
  have h2 := over_comp (bm_over H (ctr_over P x α)) (th H x b).over
  rw [S.id_comp] at h2
  refine cart_uniq (Q.pbCart b.hom (fob H s x)) ?_ h1 h2
  rw [← Q.total.comp_assoc _ (ctr Q (fob H s x) α), ctr_spec, th_spec,
    ← Q.total.comp_assoc _ (th H x b).mor, th_spec, ← H.toFun.map_comp, ctr_spec]

theorem phi_ex (a : SliceObj S s) :
    ∃ v : FiberHom Q.proj (fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
        (Q.pfObj a.hom (Q.pbObj a.hom (fob H s x))),
      Q.total.comp v.mor (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
        Q.total.comp (Q.pfMor a.hom (Q.pbObj a.hom (fob H s x))) (th H x a).mor := by
  have h := over_comp (th H x a).over (Q.pfOver a.hom (Q.pbObj a.hom (fob H s x)))
  rw [S.comp_id] at h
  exact cocart_vert (X := fob H a.dom (P.pbObj a.hom x))
    (Y := fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
    (Z := Q.pfObj a.hom (Q.pbObj a.hom (fob H s x)))
    (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
    (bm_over H (P.pfOver a.hom (P.pbObj a.hom x))) _ h

def phi (a : SliceObj S s) :
    FiberHom Q.proj (fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
      (Q.pfObj a.hom (Q.pbObj a.hom (fob H s x))) :=
  Classical.choose (phi_ex H x a)

theorem phi_spec (a : SliceObj S s) :
    Q.total.comp (phi H x a).mor (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
      Q.total.comp (Q.pfMor a.hom (Q.pbObj a.hom (fob H s x))) (th H x a).mor :=
  Classical.choose_spec (phi_ex H x a)

theorem phii_ex (a : SliceObj S s) :
    ∃ v : FiberHom Q.proj (Q.pfObj a.hom (Q.pbObj a.hom (fob H s x)))
        (fob H s (P.pfObj a.hom (P.pbObj a.hom x))),
      Q.total.comp v.mor (Q.pfMor a.hom (Q.pbObj a.hom (fob H s x))) =
        Q.total.comp (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (thi H x a).mor := by
  have h := over_comp (thi H x a).over (bm_over H (P.pfOver a.hom (P.pbObj a.hom x)))
  rw [S.comp_id] at h
  exact cocart_vert (X := Q.pbObj a.hom (fob H s x))
    (Y := Q.pfObj a.hom (Q.pbObj a.hom (fob H s x)))
    (Z := fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
    (Q.pfCocart a.hom (Q.pbObj a.hom (fob H s x)))
    (Q.pfOver a.hom (Q.pbObj a.hom (fob H s x))) _ h

def phii (a : SliceObj S s) :
    FiberHom Q.proj (Q.pfObj a.hom (Q.pbObj a.hom (fob H s x)))
      (fob H s (P.pfObj a.hom (P.pbObj a.hom x))) :=
  Classical.choose (phii_ex H x a)

theorem phii_spec (a : SliceObj S s) :
    Q.total.comp (phii H x a).mor (Q.pfMor a.hom (Q.pbObj a.hom (fob H s x))) =
      Q.total.comp (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (thi H x a).mor :=
  Classical.choose_spec (phii_ex H x a)

theorem phi_phii (a : SliceObj S s) :
    fcomp (phi H x a) (phii H x a) =
      fid (Q.pfObj a.hom (Q.pbObj a.hom (fob H s x))) := by
  apply fib_cocart_ext (Q.pfCocart a.hom (Q.pbObj a.hom (fob H s x)))
  show Q.total.comp (Q.total.comp (phi H x a).mor (phii H x a).mor)
      (Q.pfMor a.hom (Q.pbObj a.hom (fob H s x))) =
    Q.total.comp (Q.total.id (Q.pfObj a.hom (Q.pbObj a.hom (fob H s x))).ob)
      (Q.pfMor a.hom (Q.pbObj a.hom (fob H s x)))
  rw [Q.total.comp_assoc, phii_spec, ← Q.total.comp_assoc, phi_spec, Q.total.comp_assoc,
    th_thi_mor, Q.total.comp_id, Q.total.id_comp]

theorem phii_phi (a : SliceObj S s) :
    fcomp (phii H x a) (phi H x a) =
      fid (fob H s (P.pfObj a.hom (P.pbObj a.hom x))) := by
  apply fib_cocart_ext (Y := fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
    (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  show Q.total.comp (Q.total.comp (phii H x a).mor (phi H x a).mor)
      (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
    Q.total.comp (Q.total.id (H.toFun.obj (P.pfObj a.hom (P.pbObj a.hom x)).ob))
      (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x)))
  rw [Q.total.comp_assoc, phi_spec, ← Q.total.comp_assoc, phii_spec, Q.total.comp_assoc,
    thi_th_mor, Q.total.comp_id, Q.total.id_comp]

theorem phi_nat {a b : SliceObj S s} (α : SliceHom a b) :
    fcomp (cmap Q (fob H s x) α) (phi H x a) =
      fcomp (phi H x b) (fmap H s (cmap P x α)) := by
  apply fib_cocart_ext (Y := fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
    (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  show Q.total.comp (Q.total.comp (cmap Q (fob H s x) α).mor (phi H x a).mor)
      (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
    Q.total.comp (Q.total.comp (phi H x b).mor (H.toFun.map (cmap P x α).mor))
      (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x)))
  rw [Q.total.comp_assoc (cmap Q (fob H s x) α).mor, phi_spec,
    ← Q.total.comp_assoc (cmap Q (fob H s x) α).mor, cmap_spec,
    Q.total.comp_assoc (Q.pfMor b.hom (Q.pbObj b.hom (fob H s x))), th_nat,
    Q.total.comp_assoc (phi H x b).mor, ← H.toFun.map_comp, cmap_spec, H.toFun.map_comp,
    ← Q.total.comp_assoc (phi H x b).mor, phi_spec, Q.total.comp_assoc]

theorem phi_eps (a : SliceObj S s) :
    fcomp (ceps Q (fob H s x) a) (phi H x a) =
      fmap H s (ceps P x a) := by
  apply fib_cocart_ext (Y := fob H s (P.pfObj a.hom (P.pbObj a.hom x)))
    (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  show Q.total.comp (Q.total.comp (ceps Q (fob H s x) a).mor (phi H x a).mor)
      (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
    Q.total.comp (H.toFun.map (ceps P x a).mor) (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x)))
  rw [Q.total.comp_assoc, phi_spec, ← Q.total.comp_assoc, ceps_spec, th_spec,
    ← H.toFun.map_comp, ceps_spec]

def phiT : NatTrans (Fun.comp (fiberFun H s) (canCoun P x)) (canCoun Q (fob H s x)) where
  app a := phi H x a
  naturality α := phi_nat H x α

def phiIso : NatIso (Fun.comp (fiberFun H s) (canCoun P x)) (canCoun Q (fob H s x)) :=
  natIsoOfInv (phiT H x) (fun a => phii H x a) (fun a => phi_phii H x a)
    (fun a => phii_phi H x a)

end Part3

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_415320.main := by
  refine ⟨Sol.part1, Sol.part2, ?_⟩
  intro S P Q E s x counP epsP counQ epsQ hP hQ
  obtain rfl := Sol.rigid_coun P x hP
  obtain rfl := Sol.rigid_eps P x hP
  obtain rfl := Sol.rigid_coun Q _ hQ
  obtain rfl := Sol.rigid_eps Q _ hQ
  refine ⟨⟨Sol.fibEquiv E s, rfl⟩, ⟨Sol.phiIso E.toMor x, fun a => Sol.phi_eps E.toMor x a, ?_⟩⟩
  intro Ψ hΨ a
  have key := hΨ a rfl rfl (Sol.th E.toMor x a).mor (Sol.th_spec E.toMor x a)
    (Sol.th E.toMor x a).over
  exact Sol.fib_cocart_ext
    (Y := Sol.fob E.toMor s (P.pfObj a.hom (P.pbObj a.hom x)))
    (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
    (key.trans (Sol.phi_spec E.toMor x a).symm)
