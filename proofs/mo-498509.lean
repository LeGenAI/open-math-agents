import OMAStatements.S_mo_498509

namespace Sol

open OMA.S_mo_498509

/-! Generic lemmas on categories, functors and adjunctions -/

theorem tail {C : Cat} {W X Y Y' Z : C.Obj} {a : C.Hom Y Z} {b : C.Hom X Y}
    {c : C.Hom Y' Z} {d : C.Hom X Y'} (h : C.comp a b = C.comp c d) (r : C.Hom W X) :
    C.comp a (C.comp b r) = C.comp c (C.comp d r) := by
  rw [← C.comp_assoc, h, C.comp_assoc]

theorem map_eq {C D : Cat} (F : OMA.S_mo_498509.Functor C D) {X Y Y' Z : C.Obj}
    {a : C.Hom Y Z} {b : C.Hom X Y} {c : C.Hom Y' Z} {d : C.Hom X Y'}
    (h : C.comp a b = C.comp c d) :
    D.comp (F.map a) (F.map b) = D.comp (F.map c) (F.map d) := by
  rw [← F.map_comp, h, F.map_comp]

section adj

variable {C D : Cat} {L : OMA.S_mo_498509.Functor C D} {R : OMA.S_mo_498509.Functor D C}

theorem unit_nat (adj : Adjunction L R) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (R.map (L.map f)) (adj.unit.app A) = C.comp (adj.unit.app B) f :=
  adj.unit.naturality f

theorem counit_nat (adj : Adjunction L R) {X Y : D.Obj} (f : D.Hom X Y) :
    D.comp f (adj.counit.app X) = D.comp (adj.counit.app Y) (L.map (R.map f)) :=
  adj.counit.naturality f

theorem left_tri (adj : Adjunction L R) (A : C.Obj) :
    D.comp (adj.counit.app (L.obj A)) (L.map (adj.unit.app A)) = D.id (L.obj A) :=
  adj.left_triangle A

theorem right_tri (adj : Adjunction L R) (X : D.Obj) :
    C.comp (R.map (adj.counit.app X)) (adj.unit.app (R.obj X)) = C.id (R.obj X) :=
  adj.right_triangle X

theorem transpose_inv (adj : Adjunction L R) {A : C.Obj} {Y : D.Obj} (h : C.Hom A (R.obj Y)) :
    C.comp (R.map (D.comp (adj.counit.app Y) (L.map h))) (adj.unit.app A) = h := by
  erw [R.map_comp, C.comp_assoc, unit_nat adj h, ← C.comp_assoc, right_tri adj Y, C.id_comp]
  all_goals rfl

theorem transpose_inv' (adj : Adjunction L R) {A : C.Obj} {Y : D.Obj} (k : D.Hom (L.obj A) Y) :
    D.comp (adj.counit.app Y) (L.map (C.comp (R.map k) (adj.unit.app A))) = k := by
  erw [L.map_comp, ← D.comp_assoc, ← counit_nat adj k, D.comp_assoc, left_tri adj A, D.comp_id]
  all_goals rfl

end adj

/-! Composite adjunctions -/

section comp

variable {C D E : Cat} {L1 : OMA.S_mo_498509.Functor C D} {R1 : OMA.S_mo_498509.Functor D C}
  {L2 : OMA.S_mo_498509.Functor D E} {R2 : OMA.S_mo_498509.Functor E D}

theorem compAdj_unit_nat (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) {X Y : C.Obj}
    (f : C.Hom X Y) :
    C.comp (R1.map (R2.map (L2.map (L1.map f))))
      (C.comp (R1.map (a2.unit.app (L1.obj X))) (a1.unit.app X)) =
    C.comp (C.comp (R1.map (a2.unit.app (L1.obj Y))) (a1.unit.app Y)) f := by
  erw [C.comp_assoc, tail (map_eq R1 (unit_nat a2 (L1.map f))), unit_nat a1 f]
  all_goals rfl

theorem compAdj_counit_nat (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) {X Y : E.Obj}
    (g : E.Hom X Y) :
    E.comp g (E.comp (a2.counit.app X) (L2.map (a1.counit.app (R2.obj X)))) =
    E.comp (E.comp (a2.counit.app Y) (L2.map (a1.counit.app (R2.obj Y))))
      (L2.map (L1.map (R1.map (R2.map g)))) := by
  erw [← E.comp_assoc, counit_nat a2 g, E.comp_assoc, E.comp_assoc,
    map_eq L2 (counit_nat a1 (R2.map g))]
  all_goals rfl

theorem compAdj_left (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) (X : C.Obj) :
    E.comp (E.comp (a2.counit.app (L2.obj (L1.obj X)))
        (L2.map (a1.counit.app (R2.obj (L2.obj (L1.obj X))))))
      (L2.map (L1.map (C.comp (R1.map (a2.unit.app (L1.obj X))) (a1.unit.app X)))) =
    E.id (L2.obj (L1.obj X)) := by
  erw [L1.map_comp, L2.map_comp, E.comp_assoc,
    ← tail (map_eq L2 (counit_nat a1 (a2.unit.app (L1.obj X)))), ← E.comp_assoc,
    left_tri a2 (L1.obj X), E.id_comp, ← L2.map_comp, left_tri a1 X, L2.map_id]
  all_goals rfl

theorem compAdj_right (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) (Y : E.Obj) :
    C.comp (R1.map (R2.map (E.comp (a2.counit.app Y) (L2.map (a1.counit.app (R2.obj Y))))))
      (C.comp (R1.map (a2.unit.app (L1.obj (R1.obj (R2.obj Y)))))
        (a1.unit.app (R1.obj (R2.obj Y)))) =
    C.id (R1.obj (R2.obj Y)) := by
  erw [R2.map_comp, R1.map_comp, C.comp_assoc,
    tail (map_eq R1 (unit_nat a2 (a1.counit.app (R2.obj Y)))), ← C.comp_assoc, ← R1.map_comp,
    right_tri a2 Y, R1.map_id, C.id_comp, right_tri a1 (R2.obj Y)]
  all_goals rfl

def compAdj (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) :
    Adjunction (compFunctor L2 L1) (compFunctor R1 R2) where
  unit := ⟨fun X => C.comp (R1.map (a2.unit.app (L1.obj X))) (a1.unit.app X),
    fun f => compAdj_unit_nat a1 a2 f⟩
  counit := ⟨fun Y => E.comp (a2.counit.app Y) (L2.map (a1.counit.app (R2.obj Y))),
    fun g => compAdj_counit_nat a1 a2 g⟩
  left_triangle X := compAdj_left a1 a2 X
  right_triangle Y := compAdj_right a1 a2 Y

end comp

/-! Mates -/

section mate

variable {C D : Cat} {L1 L2 L3 : OMA.S_mo_498509.Functor C D}
  {R1 R2 R3 : OMA.S_mo_498509.Functor D C}

def mateApp (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2)
    (s : ∀ A, D.Hom (L1.obj A) (L2.obj A)) (X : D.Obj) : C.Hom (R2.obj X) (R1.obj X) :=
  C.comp (R1.map (D.comp (a2.counit.app X) (s (R2.obj X)))) (a1.unit.app (R2.obj X))

theorem mate_nat (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) (σ : NatTrans L1 L2)
    {X Y : D.Obj} (φ : D.Hom X Y) :
    C.comp (R1.map φ) (mateApp a1 a2 σ.app X) = C.comp (mateApp a1 a2 σ.app Y) (R2.map φ) := by
  have key : D.comp φ (D.comp (a2.counit.app X) (σ.app (R2.obj X))) =
      D.comp (D.comp (a2.counit.app Y) (σ.app (R2.obj Y))) (L1.map (R2.map φ)) := by
    erw [← D.comp_assoc, counit_nat a2 φ, D.comp_assoc, D.comp_assoc,
      ← σ.naturality (R2.map φ)]
    all_goals rfl
  simp only [mateApp]
  erw [C.comp_assoc, ← unit_nat a1 (R2.map φ), ← C.comp_assoc, ← C.comp_assoc,
    ← R1.map_comp, ← R1.map_comp, key]
  all_goals rfl

theorem mate_comp (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) (a3 : Adjunction L3 R3)
    (σ : NatTrans L1 L2) (τ : ∀ A, D.Hom (L2.obj A) (L3.obj A)) (X : D.Obj) :
    mateApp a1 a3 (fun A => D.comp (τ A) (σ.app A)) X =
      C.comp (mateApp a1 a2 σ.app X) (mateApp a2 a3 τ X) := by
  have key : D.comp (D.comp (a2.counit.app X) (σ.app (R2.obj X)))
      (L1.map (C.comp (R2.map (D.comp (a3.counit.app X) (τ (R3.obj X))))
        (a2.unit.app (R3.obj X)))) =
      D.comp (a3.counit.app X) (D.comp (τ (R3.obj X)) (σ.app (R3.obj X))) := by
    erw [D.comp_assoc, ← σ.naturality, ← D.comp_assoc, transpose_inv' a2, D.comp_assoc]
    all_goals rfl
  simp only [mateApp]
  erw [C.comp_assoc, ← unit_nat a1, ← C.comp_assoc, ← R1.map_comp, key]
  all_goals rfl

theorem mate_id (a : Adjunction L1 R1) (X : D.Obj) :
    mateApp a a (fun A => D.id (L1.obj A)) X = C.id (R1.obj X) := by
  simp only [mateApp]
  erw [D.comp_id, right_tri a X]
  all_goals rfl

end mate

/-! The Kashiwara-Schapira morphism -/

section ks

variable {CX CY CX' CY' : Cat}
  {f_shriek : OMA.S_mo_498509.Functor CY CX} {f_upper : OMA.S_mo_498509.Functor CX CY}
  {f'_shriek : OMA.S_mo_498509.Functor CY' CX'} {f'_upper : OMA.S_mo_498509.Functor CX' CY'}
  {g_inv : OMA.S_mo_498509.Functor CX CX'} {g'_inv : OMA.S_mo_498509.Functor CY CY'}

theorem ks_nat (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    {X Y : CX.Obj} (φ : CX.Hom X Y) :
    CY'.comp ((compFunctor f'_upper g_inv).map φ) (ksMorphismApp adj_f adj_f' γ X) =
    CY'.comp (ksMorphismApp adj_f adj_f' γ Y) ((compFunctor g'_inv f_upper).map φ) := by
  simp only [ksMorphismApp]
  repeat erw [Cat.comp_assoc]
  erw [← unit_nat adj_f' (g'_inv.map (f_upper.map φ)),
    ← tail (map_eq f'_upper (γ.naturality (f_upper.map φ))),
    ← tail (map_eq f'_upper (map_eq g_inv (counit_nat adj_f φ)))]
  all_goals rfl

def ksNat (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) :
    NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv) where
  app X := ksMorphismApp adj_f adj_f' γ X
  naturality φ := ks_nat adj_f adj_f' γ φ

theorem ks_transpose (adj_f : Adjunction f_shriek f_upper)
    (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) (X : CX.Obj) :
    CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ksMorphismApp adj_f adj_f' γ X)) =
    CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X)) := by
  simp only [ksMorphismApp]
  repeat erw [OMA.S_mo_498509.Functor.map_comp]
  repeat erw [Cat.comp_assoc]
  erw [← tail (counit_nat adj_f' (g_inv.map (adj_f.counit.app X))),
    ← tail (counit_nat adj_f' (γ.app (f_upper.obj X))),
    left_tri adj_f' (g'_inv.obj (f_upper.obj X)), CX'.comp_id]
  all_goals rfl

theorem ks_unique (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (ν : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv))
    (hν : ∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ν.app X)) =
      CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) (X : CX.Obj) :
    ν.app X = ksMorphismApp adj_f adj_f' γ X := by
  have h1 : CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ν.app X)) =
      CX'.comp (adj_f'.counit.app (g_inv.obj X))
        (f'_shriek.map (ksMorphismApp adj_f adj_f' γ X)) :=
    (hν X).trans (ks_transpose adj_f adj_f' γ X).symm
  have e1 := transpose_inv adj_f' (Y := g_inv.obj X) (ν.app X)
  have e2 := transpose_inv adj_f' (Y := g_inv.obj X) (ksMorphismApp adj_f adj_f' γ X)
  erw [h1] at e1
  exact e1.symm.trans e2

end ks

/-! The Sierpinski example -/

theorem abHom_ext {A B : AbGrp} : ∀ (f g : AbHom A B), (∀ a, f.toFun a = g.toFun a) → f = g
  | ⟨f, _, _⟩, ⟨g, _, _⟩, h => by
    have e : f = g := funext h
    subst e
    rfl

theorem sierpHom_ext {F G : SierpSheaf} :
    ∀ (φ ψ : SierpHom F G), φ.mapC = ψ.mapC → φ.mapO = ψ.mapO → φ = ψ
  | ⟨c1, o1, _⟩, ⟨c2, o2, _⟩, hC, hO => by
    change c1 = c2 at hC
    change o1 = o2 at hO
    subst hC
    subst hO
    rfl

def iUnit : NatTrans (idFunctor AbCat) (compFunctor iUpper iShriek) where
  app M := ⟨fun a => ⟨a, rfl⟩, fun _ _ => rfl, rfl⟩
  naturality _ := rfl

def iCounit : NatTrans (compFunctor iShriek iUpper) (idFunctor SierpCat) where
  app F := ⟨⟨fun x => x.1, fun _ _ => rfl, rfl⟩,
    ⟨fun _ => F.stalkO.zero, fun _ _ => (F.stalkO.zero_add F.stalkO.zero).symm, rfl⟩,
    fun x => x.2⟩
  naturality φ := by
    apply sierpHom_ext
    · rfl
    · exact abHom_ext _ _ fun _ => φ.mapO.map_zero

def iAdj : Adjunction iShriek iUpper where
  unit := iUnit
  counit := iCounit
  left_triangle M := by
    apply sierpHom_ext
    · exact abHom_ext _ _ fun _ => rfl
    · exact abHom_ext _ _ fun _ => rfl
  right_triangle F := abHom_ext _ _ fun _ => rfl

def idAdj : Adjunction (idFunctor AbCat) (idFunctor AbCat) where
  unit := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  counit := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  left_triangle _ := rfl
  right_triangle _ := rfl

def idIso : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat)) where
  hom := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  inv := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  inv_hom _ := rfl
  hom_inv _ := rfl

/-! Base change from a commuting square of left adjoints -/

section p3

variable {CX CY CX' CY' : Cat}
  {f_shriek : OMA.S_mo_498509.Functor CY CX} {f_upper : OMA.S_mo_498509.Functor CX CY}
  {f'_shriek : OMA.S_mo_498509.Functor CY' CX'} {f'_upper : OMA.S_mo_498509.Functor CX' CY'}
  {g_shriek : OMA.S_mo_498509.Functor CX' CX} {g_inv : OMA.S_mo_498509.Functor CX CX'}
  {g'_shriek : OMA.S_mo_498509.Functor CY' CY} {g'_inv : OMA.S_mo_498509.Functor CY CY'}

theorem ks_eq_canon (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatTrans (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    ksMorphismApp adj_f adj_f' (ksNat adj_g' adj_g α) X =
      canonicalRightMateApp adj_f adj_f' adj_g adj_g' α X := by
  simp only [ksMorphismApp, ksNat, canonicalRightMateApp]
  repeat erw [OMA.S_mo_498509.Functor.map_comp]
  repeat erw [Cat.comp_assoc]
  all_goals rfl

theorem canon_eq_mate (adj_f : Adjunction f_shriek f_upper)
    (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatTrans (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    canonicalRightMateApp adj_f adj_f' adj_g adj_g' α X =
      mateApp (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) α.app X := by
  simp only [canonicalRightMateApp, mateApp, compAdj]
  repeat erw [OMA.S_mo_498509.Functor.map_comp]
  repeat erw [Cat.comp_assoc]
  all_goals rfl

theorem ks_eq_mate (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatTrans (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    ksMorphismApp adj_f adj_f' (ksNat adj_g' adj_g α) X =
      mateApp (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) α.app X :=
  (ks_eq_canon adj_f adj_f' adj_g adj_g' α X).trans (canon_eq_mate adj_f adj_f' adj_g adj_g' α X)

theorem iso_inv_hom (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CY'.comp (mateApp (compAdj adj_g' adj_f) (compAdj adj_f' adj_g) α.inv.app X)
      (ksMorphismApp adj_f adj_f' (ksNat adj_g' adj_g α.hom) X) =
    CY'.id ((compFunctor g'_inv f_upper).obj X) := by
  erw [ks_eq_mate adj_f adj_f' adj_g adj_g' α.hom X,
    ← mate_comp (compAdj adj_g' adj_f) (compAdj adj_f' adj_g) (compAdj adj_g' adj_f)
      α.inv α.hom.app X]
  exact (congrArg (fun s => mateApp (compAdj adj_g' adj_f) (compAdj adj_g' adj_f) s X)
    (funext α.hom_inv)).trans (mate_id (compAdj adj_g' adj_f) X)

theorem iso_hom_inv (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CY'.comp (ksMorphismApp adj_f adj_f' (ksNat adj_g' adj_g α.hom) X)
      (mateApp (compAdj adj_g' adj_f) (compAdj adj_f' adj_g) α.inv.app X) =
    CY'.id ((compFunctor f'_upper g_inv).obj X) := by
  erw [ks_eq_mate adj_f adj_f' adj_g adj_g' α.hom X,
    ← mate_comp (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) (compAdj adj_f' adj_g)
      α.hom α.inv.app X]
  exact (congrArg (fun s => mateApp (compAdj adj_f' adj_g) (compAdj adj_f' adj_g) s X)
    (funext α.inv_hom)).trans (mate_id (compAdj adj_f' adj_g) X)

end p3

/-! Vertical pasting -/

section p4

variable {CX CY CZ CX' CY' CZ' : Cat}
  {f_shriek : OMA.S_mo_498509.Functor CY CX} {f_upper : OMA.S_mo_498509.Functor CX CY}
  {h_shriek : OMA.S_mo_498509.Functor CZ CY} {h_upper : OMA.S_mo_498509.Functor CY CZ}
  {f'_shriek : OMA.S_mo_498509.Functor CY' CX'} {f'_upper : OMA.S_mo_498509.Functor CX' CY'}
  {h'_shriek : OMA.S_mo_498509.Functor CZ' CY'} {h'_upper : OMA.S_mo_498509.Functor CY' CZ'}
  {g_inv : OMA.S_mo_498509.Functor CX CX'} {g'_inv : OMA.S_mo_498509.Functor CY CY'}
  {g''_inv : OMA.S_mo_498509.Functor CZ CZ'}

theorem paste_nat (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek))
    {Z1 Z2 : CZ.Obj} (φ : CZ.Hom Z1 Z2) :
    CX'.comp ((compFunctor g_inv (compFunctor f_shriek h_shriek)).map φ)
      (CX'.comp (γ_f.app (h_shriek.obj Z1)) (f'_shriek.map (γ_h.app Z1))) =
    CX'.comp (CX'.comp (γ_f.app (h_shriek.obj Z2)) (f'_shriek.map (γ_h.app Z2)))
      ((compFunctor (compFunctor f'_shriek h'_shriek) g''_inv).map φ) := by
  erw [← CX'.comp_assoc, γ_f.naturality (h_shriek.map φ), CX'.comp_assoc,
    map_eq f'_shriek (γ_h.naturality φ), CX'.comp_assoc]
  all_goals rfl

def pasteNat (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)) :
    NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
      (compFunctor g_inv (compFunctor f_shriek h_shriek)) where
  app Z := CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z))
  naturality φ := paste_nat γ_f γ_h φ

theorem ks_paste (adj_f : Adjunction f_shriek f_upper) (adj_h : Adjunction h_shriek h_upper)
    (adj_f' : Adjunction f'_shriek f'_upper) (adj_h' : Adjunction h'_shriek h'_upper)
    (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)) (X : CX.Obj) :
    ksMorphismApp (compAdj adj_h adj_f) (compAdj adj_h' adj_f') (pasteNat γ_f γ_h) X =
      CZ'.comp (h'_upper.map (ksMorphismApp adj_f adj_f' γ_f X))
        (ksMorphismApp adj_h adj_h' γ_h (f_upper.obj X)) := by
  simp only [ksMorphismApp, compAdj, pasteNat]
  repeat erw [OMA.S_mo_498509.Functor.map_comp]
  repeat erw [Cat.comp_assoc]
  erw [tail (map_eq h'_upper (unit_nat adj_f' (γ_h.app (h_upper.obj (f_upper.obj X))))),
    tail (map_eq h'_upper (map_eq f'_upper
      (γ_f.naturality (adj_h.counit.app (f_upper.obj X))))),
    tail (map_eq h'_upper (unit_nat adj_f' (g'_inv.map (adj_h.counit.app (f_upper.obj X)))))]
  all_goals rfl

end p4

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_498509.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro CX CY CX' CY' f_shriek f_upper adj_f f'_shriek f'_upper adj_f' g_inv g'_inv γ
    exact ⟨Sol.ksNat adj_f adj_f' γ, fun _ => rfl, fun X => Sol.ks_transpose adj_f adj_f' γ X,
      fun ν hν X => Sol.ks_unique adj_f adj_f' γ ν hν X⟩
  · refine ⟨Sol.iAdj, Sol.idAdj, Sol.idIso, fun _ _ => rfl, ?_⟩
    rintro ⟨ψ, hψ⟩
    have h1 := congrArg
      (fun φ : OMA.S_mo_498509.AbHom OMA.S_mo_498509.intAbGrp OMA.S_mo_498509.intAbGrp =>
        φ.toFun (1 : Int)) hψ
    have h2 : Subtype.val (ψ.toFun (1 : Int)) = (0 : Int) := Subtype.property (ψ.toFun (1 : Int))
    have h3 : (1 : Int) = 0 := h1.symm.trans h2
    exact absurd h3 (by decide)
  · intro CX CY CX' CY' f_shriek f_upper adj_f f'_shriek f'_upper adj_f' g_shriek g_inv adj_g
      g'_shriek g'_inv adj_g' α
    refine ⟨Sol.ksNat adj_g' adj_g α.hom,
      ⟨Sol.ksNat adj_f adj_f' (Sol.ksNat adj_g' adj_g α.hom),
        ⟨fun X => Sol.mateApp (Sol.compAdj adj_g' adj_f) (Sol.compAdj adj_f' adj_g) α.inv.app X,
          fun φ => Sol.mate_nat (Sol.compAdj adj_g' adj_f) (Sol.compAdj adj_f' adj_g) α.inv φ⟩,
        fun X => Sol.iso_inv_hom adj_f adj_f' adj_g adj_g' α X,
        fun X => Sol.iso_hom_inv adj_f adj_f' adj_g adj_g' α X⟩,
      fun _ => rfl, fun _ => rfl, fun X => Sol.ks_eq_canon adj_f adj_f' adj_g adj_g' α.hom X⟩
  · intro CX CY CZ CX' CY' CZ' f_shriek f_upper adj_f h_shriek h_upper adj_h f'_shriek f'_upper
      adj_f' h'_shriek h'_upper adj_h' g_inv g'_inv g''_inv γ_f γ_h
    exact ⟨Sol.compAdj adj_h adj_f, Sol.compAdj adj_h' adj_f', Sol.pasteNat γ_f γ_h, fun _ => rfl,
      fun X => Sol.ks_paste adj_f adj_h adj_f' adj_h' γ_f γ_h X⟩
