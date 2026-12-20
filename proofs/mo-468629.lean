import OMAStatements.S_mo_468629

open OMA.S_mo_468629

namespace Sol

/-! ## Part 1: left adjoints preserve compact objects -/

theorem toLeft_nat {C D : SmallCat} (adj : Adjunction C D) {X : C.Obj} {Y Z : D.Obj}
    (g : C.Hom X (adj.R.obj Y)) (k : D.Hom Y Z) :
    D.comp k (adj.toLeft g) = adj.toLeft (C.comp (adj.R.map k) g) := by
  have h := adj.nat_right (adj.toLeft g) k
  rw [adj.right_inv] at h
  rw [← h, adj.left_inv]

theorem toRight_inj {C D : SmallCat} (adj : Adjunction C D) {X : C.Obj} {Y : D.Obj}
    (f g : D.Hom (adj.L.obj X) Y) (h : adj.toRight f = adj.toRight g) : f = g := by
  rw [← adj.left_inv f, h, adj.left_inv]

theorem part1 (C D : SmallCat) (adj : Adjunction C D) (hR : PreservesFilteredColimits adj.R)
    (X : C.Obj) (hX : IsCompact C X) : IsCompact D (adj.L.obj X) := by
  intro F c hc
  have hc' := hR F c hc
  obtain ⟨h1, h2⟩ := hX (mapDirDiag adj.R F) (mapCocone adj.R F c) hc'
  refine ⟨fun f => ?_, fun i j g1 g2 hg => ?_⟩
  · obtain ⟨i, g, hg⟩ := h1 (adj.toRight f)
    refine ⟨i, adj.toLeft g, ?_⟩
    have hg' : C.comp (adj.R.map (c.ι i)) g = adj.toRight f := hg
    rw [toLeft_nat adj g (c.ι i), hg', adj.left_inv]
  · obtain ⟨k, hi, hj, e⟩ := h2 i j (adj.toRight g1) (adj.toRight g2) (by
      show C.comp (adj.R.map (c.ι i)) (adj.toRight g1) =
        C.comp (adj.R.map (c.ι j)) (adj.toRight g2)
      rw [← adj.nat_right, ← adj.nat_right, hg])
    refine ⟨k, hi, hj, toRight_inj adj _ _ ?_⟩
    rw [adj.nat_right, adj.nat_right]
    exact e

/-! ## Part 2: closure under finite colimits and retracts -/

theorem initial_compact (C : SmallCat) (I : C.Obj) (hI : IsInitial C I) : IsCompact C I := by
  intro F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 _ => ?_⟩
  · obtain ⟨g, -⟩ := hI (F.obj F.I.base)
    obtain ⟨f0, hf0⟩ := hI c.apex
    exact ⟨F.I.base, g, (hf0 _).trans (hf0 f).symm⟩
  · obtain ⟨k, hi, hj⟩ := F.I.directed i j
    obtain ⟨g, hg⟩ := hI (F.obj k)
    exact ⟨k, hi, hj, (hg _).trans (hg _).symm⟩

theorem coprod_compact (C : SmallCat) (A B S : C.Obj) (hA : IsCompact C A)
    (hB : IsCompact C B) (hS : IsBinaryCoproduct C A B S) : IsCompact C S := by
  obtain ⟨inl, inr, hu⟩ := hS
  have ext : ∀ {Y : C.Obj} (a b : C.Hom S Y), C.comp a inl = C.comp b inl →
      C.comp a inr = C.comp b inr → a = b := by
    intro Y a b h1 h2
    obtain ⟨m, -, hm⟩ := hu Y (C.comp b inl) (C.comp b inr)
    exact (hm a h1 h2).trans (hm b rfl rfl).symm
  intro F c hc
  obtain ⟨hA1, hA2⟩ := hA F c hc
  obtain ⟨hB1, hB2⟩ := hB F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 hg => ?_⟩
  · obtain ⟨i, gA, hgA⟩ := hA1 (C.comp f inl)
    obtain ⟨j, gB, hgB⟩ := hB1 (C.comp f inr)
    obtain ⟨k, hik, hjk⟩ := F.I.directed i j
    obtain ⟨h, ⟨hh1, hh2⟩, -⟩ :=
      hu (F.obj k) (C.comp (F.map hik) gA) (C.comp (F.map hjk) gB)
    refine ⟨k, h, ext _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, hh1, C.comp_assoc, c.comm, hgA]
    · rw [← C.comp_assoc, hh2, C.comp_assoc, c.comm, hgB]
  · obtain ⟨k1, hi1, hj1, e1⟩ := hA2 i j (C.comp g1 inl) (C.comp g2 inl)
      (by rw [C.comp_assoc, C.comp_assoc, hg])
    obtain ⟨k2, hi2, hj2, e2⟩ := hB2 i j (C.comp g1 inr) (C.comp g2 inr)
      (by rw [C.comp_assoc, C.comp_assoc, hg])
    obtain ⟨k, hk1, hk2⟩ := F.I.directed k1 k2
    refine ⟨k, F.I.le_trans hi1 hk1, F.I.le_trans hj1 hk1, ext _ _ ?_ ?_⟩
    · rw [F.map_comp hi1 hk1, F.map_comp hj1 hk1]
      simp only [← C.comp_assoc]
      rw [e1]
    · show C.comp (C.comp (F.map (F.I.le_trans hi2 hk2)) g1) inr =
        C.comp (C.comp (F.map (F.I.le_trans hj2 hk2)) g2) inr
      rw [F.map_comp hi2 hk2, F.map_comp hj2 hk2]
      simp only [← C.comp_assoc]
      rw [e2]

theorem coeq_compact (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B) (hA : IsCompact C A)
    (hB : IsCompact C B) (hQ : IsCoequalizer C A B Q u v) : IsCompact C Q := by
  obtain ⟨pr, hpr, hu⟩ := hQ
  have ext : ∀ {Y : C.Obj} (a b : C.Hom Q Y), C.comp a pr = C.comp b pr → a = b := by
    intro Y a b hab
    obtain ⟨m, -, hm⟩ := hu Y (C.comp b pr) (by rw [← C.comp_assoc, hpr, C.comp_assoc])
    exact (hm a hab).trans (hm b rfl).symm
  intro F c hc
  obtain ⟨-, hA2⟩ := hA F c hc
  obtain ⟨hB1, hB2⟩ := hB F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 hg => ?_⟩
  · obtain ⟨i, gB, hgB⟩ := hB1 (C.comp f pr)
    obtain ⟨k, hik, hik', e⟩ := hA2 i i (C.comp gB u) (C.comp gB v) (by
      rw [C.comp_assoc, C.comp_assoc, hgB, ← C.comp_assoc, ← C.comp_assoc, hpr])
    obtain ⟨h, hh, -⟩ := hu (F.obj k) (C.comp (F.map hik) gB) (by
      rw [← C.comp_assoc, ← C.comp_assoc]
      exact e)
    refine ⟨k, h, ext _ _ ?_⟩
    rw [← C.comp_assoc, hh, C.comp_assoc, c.comm, hgB]
  · obtain ⟨k, hi, hj, e⟩ := hB2 i j (C.comp g1 pr) (C.comp g2 pr) (by
      rw [C.comp_assoc, C.comp_assoc, hg])
    refine ⟨k, hi, hj, ext _ _ ?_⟩
    rw [← C.comp_assoc, ← C.comp_assoc]
    exact e

theorem pushout_compact (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B)
    (hA : IsCompact C A) (hB : IsCompact C B) (hK : IsCompact C K)
    (hP : IsPushout C A B K P f g) : IsCompact C P := by
  obtain ⟨iA, iB, hsq, hu⟩ := hP
  have ext : ∀ {Y : C.Obj} (a b : C.Hom P Y), C.comp a iA = C.comp b iA →
      C.comp a iB = C.comp b iB → a = b := by
    intro Y a b h1 h2
    obtain ⟨m, -, hm⟩ := hu Y (C.comp b iA) (C.comp b iB)
      (by rw [← C.comp_assoc, hsq, C.comp_assoc])
    exact (hm a h1 h2).trans (hm b rfl rfl).symm
  intro F c hc
  obtain ⟨hA1, hA2⟩ := hA F c hc
  obtain ⟨hB1, hB2⟩ := hB F c hc
  obtain ⟨-, hK2⟩ := hK F c hc
  refine ⟨fun φ => ?_, fun i j g1 g2 hg => ?_⟩
  · obtain ⟨i, gA, hgA⟩ := hA1 (C.comp φ iA)
    obtain ⟨j, gB, hgB⟩ := hB1 (C.comp φ iB)
    obtain ⟨m, him, hjm⟩ := F.I.directed i j
    obtain ⟨k, hmk, hmk', e⟩ := hK2 m m (C.comp (C.comp (F.map him) gA) f)
        (C.comp (C.comp (F.map hjm) gB) g) (by
      simp only [C.comp_assoc]
      rw [c.comm, c.comm, hgA, hgB]
      simp only [← C.comp_assoc]
      rw [hsq])
    obtain ⟨h, ⟨hh1, hh2⟩, -⟩ := hu (F.obj k) (C.comp (F.map (F.I.le_trans him hmk)) gA)
        (C.comp (F.map (F.I.le_trans hjm hmk)) gB) (by
      rw [F.map_comp him hmk, F.map_comp hjm hmk]
      simp only [← C.comp_assoc]
      simp only [← C.comp_assoc] at e
      exact e)
    refine ⟨k, h, ext _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, hh1, C.comp_assoc, c.comm, hgA]
    · rw [← C.comp_assoc, hh2, C.comp_assoc, c.comm, hgB]
  · obtain ⟨k1, hi1, hj1, e1⟩ := hA2 i j (C.comp g1 iA) (C.comp g2 iA)
      (by rw [C.comp_assoc, C.comp_assoc, hg])
    obtain ⟨k2, hi2, hj2, e2⟩ := hB2 i j (C.comp g1 iB) (C.comp g2 iB)
      (by rw [C.comp_assoc, C.comp_assoc, hg])
    obtain ⟨k, hk1, hk2⟩ := F.I.directed k1 k2
    refine ⟨k, F.I.le_trans hi1 hk1, F.I.le_trans hj1 hk1, ext _ _ ?_ ?_⟩
    · rw [F.map_comp hi1 hk1, F.map_comp hj1 hk1]
      simp only [← C.comp_assoc]
      rw [e1]
    · show C.comp (C.comp (F.map (F.I.le_trans hi2 hk2)) g1) iB =
        C.comp (C.comp (F.map (F.I.le_trans hj2 hk2)) g2) iB
      rw [F.map_comp hi2 hk2, F.map_comp hj2 hk2]
      simp only [← C.comp_assoc]
      rw [e2]

theorem retract_compact (C : SmallCat) (X Y : C.Obj) (hY : IsCompact C Y)
    (hXY : IsRetract C X Y) : IsCompact C X := by
  obtain ⟨s, r, hrs⟩ := hXY
  intro F c hc
  obtain ⟨h1, h2⟩ := hY F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 hg => ?_⟩
  · obtain ⟨i, g, hg⟩ := h1 (C.comp f r)
    refine ⟨i, C.comp g s, ?_⟩
    rw [C.comp_assoc, hg, ← C.comp_assoc, hrs, C.comp_id]
  · obtain ⟨k, hi, hj, e⟩ := h2 i j (C.comp g1 r) (C.comp g2 r)
      (by rw [C.comp_assoc, C.comp_assoc, hg])
    refine ⟨k, hi, hj, ?_⟩
    have e' := congrArg (fun t => C.comp t s) e
    simp only [← C.comp_assoc, hrs, C.comp_id] at e'
    exact e'

/-! ## Part 3: the characterization -/

theorem closure_compact (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop)
    (hR : PreservesFilteredColimits adj.R) (hS : ∀ G : C.Obj, S G → IsCompact C G)
    (X : D.Obj) (hX : FinColimClosure D (ImagePred adj.L S) X) : IsCompact D X := by
  induction hX with
  | of_gen h =>
    obtain ⟨G, hG, rfl⟩ := h
    exact part1 C D adj hR G (hS G hG)
  | initial h => exact initial_compact D _ h
  | coprod _ _ h ihA ihB => exact coprod_compact D _ _ _ ihA ihB h
  | coeq _ _ h ihA ihB => exact coeq_compact D _ _ _ _ _ ihA ihB h
  | pushout _ _ _ h ihA ihB ihK => exact pushout_compact D _ _ _ _ _ _ ihA ihB ihK h

theorem part3 (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop)
    (hR : PreservesFilteredColimits adj.R) (hS : ∀ G : C.Obj, S G → IsCompact C G)
    (hgen : GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S)))
    (X : D.Obj) :
    IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X := by
  constructor
  · intro hX
    obtain ⟨F, c, hF, hcX, hc⟩ := hgen X
    subst hcX
    obtain ⟨i, g, hg⟩ := (hX F c hc).1 (D.id c.apex)
    exact ⟨F.obj i, hF i, g, c.ι i, hg⟩
  · rintro ⟨Y, hY, hXY⟩
    exact retract_compact D X Y (closure_compact C D adj S hR hS Y hY) hXY

/-! ## Directed colimits of sets -/

theorem pm_refl (G : DirDiag setCat) {i : G.I.Idx} (h : G.I.le i i) (a : G.obj i) :
    G.map h a = a :=
  congrFun (G.map_id i) a

theorem pm_trans (G : DirDiag setCat) {i j k : G.I.Idx} (h1 : G.I.le i j) (h2 : G.I.le j k)
    (h3 : G.I.le i k) (a : G.obj i) : G.map h2 (G.map h1 a) = G.map h3 a :=
  (congrFun (G.map_comp h1 h2) a).symm

def DRel (G : DirDiag setCat) (x y : (i : G.I.Idx) × G.obj i) : Prop :=
  ∃ (k : G.I.Idx) (hx : G.I.le x.1 k) (hy : G.I.le y.1 k), G.map hx x.2 = G.map hy y.2

theorem drel_refl (G : DirDiag setCat) (x : (i : G.I.Idx) × G.obj i) : DRel G x x :=
  ⟨x.1, G.I.le_refl x.1, G.I.le_refl x.1, rfl⟩

theorem drel_symm (G : DirDiag setCat) {x y : (i : G.I.Idx) × G.obj i} (h : DRel G x y) :
    DRel G y x := by
  obtain ⟨k, hx, hy, e⟩ := h
  exact ⟨k, hy, hx, e.symm⟩

theorem drel_trans (G : DirDiag setCat) {x y z : (i : G.I.Idx) × G.obj i}
    (h1 : DRel G x y) (h2 : DRel G y z) : DRel G x z := by
  obtain ⟨k1, hx1, hy1, e1⟩ := h1
  obtain ⟨k2, hy2, hz2, e2⟩ := h2
  obtain ⟨k, h1k, h2k⟩ := G.I.directed k1 k2
  refine ⟨k, G.I.le_trans hx1 h1k, G.I.le_trans hz2 h2k, ?_⟩
  rw [← pm_trans G hx1 h1k (G.I.le_trans hx1 h1k) x.2, e1,
    pm_trans G hy1 h1k (G.I.le_trans hy2 h2k) y.2,
    ← pm_trans G hy2 h2k (G.I.le_trans hy2 h2k) y.2, e2,
    pm_trans G hz2 h2k (G.I.le_trans hz2 h2k) z.2]

def relSetoid (G : DirDiag setCat) : Setoid ((i : G.I.Idx) × G.obj i) where
  r := DRel G
  iseqv := ⟨fun x => drel_refl G x, fun h => drel_symm G h, fun h1 h2 => drel_trans G h1 h2⟩

theorem rel_push_l (G : DirDiag setCat) {i j : G.I.Idx} (h : G.I.le i j) (a : G.obj i) :
    DRel G ⟨j, G.map h a⟩ ⟨i, a⟩ :=
  ⟨j, G.I.le_refl j, h, pm_refl G (G.I.le_refl j) (G.map h a)⟩

def qCocone (G : DirDiag setCat) : Cocone setCat G where
  apex := Quotient (relSetoid G)
  ι := fun i a => Quotient.mk (relSetoid G) ⟨i, a⟩
  comm := fun {i j} h => by
    funext a
    show Quotient.mk (relSetoid G) ⟨j, G.map h a⟩ = Quotient.mk (relSetoid G) ⟨i, a⟩
    exact Quotient.sound (rel_push_l G h a)

theorem cocone_wd (G : DirDiag setCat) (c : Cocone setCat G) (x y : (i : G.I.Idx) × G.obj i)
    (h : DRel G x y) : c.ι x.1 x.2 = c.ι y.1 y.2 := by
  obtain ⟨k, hx, hy, e⟩ := h
  have e1 : c.ι k (G.map hx x.2) = c.ι x.1 x.2 := congrFun (c.comm hx) x.2
  have e2 : c.ι k (G.map hy y.2) = c.ι y.1 y.2 := congrFun (c.comm hy) y.2
  rw [← e1, ← e2, e]

def qLift (G : DirDiag setCat) (c : Cocone setCat G) : Quotient (relSetoid G) → c.apex :=
  Quotient.lift (fun x => c.ι x.1 x.2) (fun x y h => cocone_wd G c x y h)

theorem set_JE (G : DirDiag setCat) (c : Cocone setCat G) (hc : IsColimit setCat G c) :
    (∀ x : c.apex, ∃ (i : G.I.Idx) (a : G.obj i), c.ι i a = x) ∧
    (∀ (i j : G.I.Idx) (a : G.obj i) (b : G.obj j), c.ι i a = c.ι j b →
      DRel G ⟨i, a⟩ ⟨j, b⟩) := by
  obtain ⟨φ, hφ, -⟩ := hc (qCocone G)
  have hφ' : ∀ (i : G.I.Idx) (a : G.obj i),
      φ (c.ι i a) = Quotient.mk (relSetoid G) ⟨i, a⟩ :=
    fun i a => congrFun (hφ i) a
  have hid : ∀ x : c.apex, qLift G c (φ x) = x := by
    obtain ⟨m, -, hm⟩ := hc c
    have e1 : setCat.id c.apex = m := hm (setCat.id c.apex) (fun i => rfl)
    have e2 : (fun x => qLift G c (φ x)) = m :=
      hm (fun x => qLift G c (φ x)) (fun i => funext fun a => congrArg (qLift G c) (hφ' i a))
    intro x
    exact congrFun (e2.trans e1.symm) x
  refine ⟨fun x => ?_, fun i j a b h => ?_⟩
  · obtain ⟨⟨i, a⟩, ha⟩ := Quotient.exists_rep (φ x)
    refine ⟨i, a, ?_⟩
    have := hid x
    rw [← ha] at this
    exact this
  · have e : Quotient.mk (relSetoid G) ⟨i, a⟩ = Quotient.mk (relSetoid G) ⟨j, b⟩ := by
      rw [← hφ' i a, ← hφ' j b, h]
    exact Quotient.exact e

theorem JE_colim (G : DirDiag setCat) (c : Cocone setCat G)
    (hJ : ∀ x : c.apex, ∃ (i : G.I.Idx) (a : G.obj i), c.ι i a = x)
    (hE : ∀ (i j : G.I.Idx) (a : G.obj i) (b : G.obj j), c.ι i a = c.ι j b →
      DRel G ⟨i, a⟩ ⟨j, b⟩) :
    IsColimit setCat G c := by
  intro d
  refine ⟨fun x => d.ι (Classical.choose (hJ x)) (Classical.choose (Classical.choose_spec (hJ x))),
    fun i => ?_, fun m' hm' => ?_⟩
  · funext a
    have hs := Classical.choose_spec (Classical.choose_spec (hJ (c.ι i a)))
    exact cocone_wd G d ⟨Classical.choose (hJ (c.ι i a)),
      Classical.choose (Classical.choose_spec (hJ (c.ι i a)))⟩ ⟨i, a⟩ (hE _ _ _ _ hs)
  · funext x
    have hs := Classical.choose_spec (Classical.choose_spec (hJ x))
    have h2 := congrFun (hm' (Classical.choose (hJ x)))
      (Classical.choose (Classical.choose_spec (hJ x)))
    exact (congrArg m' hs).symm.trans h2

/-! ## Directed colimits of monoids -/

theorem monHom_ext {M N : MonoidData} (f g : MonHom M N)
    (h : ∀ a, MonHom.toFun f a = MonHom.toFun g a) : f = g := by
  cases f with
  | mk f1 f2 f3 =>
    cases g with
    | mk g1 g2 g3 =>
      have e : f1 = g1 := funext h
      subst e
      rfl

def Ob (F : DirDiag monCat) (i : F.I.Idx) : MonoidData := F.obj i

def Mp (F : DirDiag monCat) {i j : F.I.Idx} (h : F.I.le i j) : MonHom (Ob F i) (Ob F j) :=
  F.map h

def Ap {F : DirDiag monCat} (c : Cocone monCat F) : MonoidData := c.apex

def Ci {F : DirDiag monCat} (c : Cocone monCat F) (i : F.I.Idx) : MonHom (Ob F i) (Ap c) :=
  c.ι i

theorem iotaPush (F : DirDiag monCat) (c : Cocone monCat F) {i k : F.I.Idx} (h : F.I.le i k)
    (a : (Ob F i).Carrier) :
    MonHom.toFun (Ci c k) (MonHom.toFun (Mp F h) a) = MonHom.toFun (Ci c i) a :=
  congrFun (congrArg MonHom.toFun (c.comm h)) a

theorem img_mul (F : DirDiag monCat) (c : Cocone monCat F) (x y : (Ap c).Carrier)
    (hx : ∃ (i : F.I.Idx) (a : (Ob F i).Carrier), MonHom.toFun (Ci c i) a = x)
    (hy : ∃ (j : F.I.Idx) (b : (Ob F j).Carrier), MonHom.toFun (Ci c j) b = y) :
    ∃ (k : F.I.Idx) (e : (Ob F k).Carrier),
      MonHom.toFun (Ci c k) e = MonoidData.mul (Ap c) x y := by
  obtain ⟨i, a, rfl⟩ := hx
  obtain ⟨j, b, rfl⟩ := hy
  obtain ⟨k, hik, hjk⟩ := F.I.directed i j
  refine ⟨k, MonoidData.mul (Ob F k) (MonHom.toFun (Mp F hik) a)
    (MonHom.toFun (Mp F hjk) b), ?_⟩
  rw [MonHom.map_mul, iotaPush F c hik a, iotaPush F c hjk b]

def imgMon (F : DirDiag monCat) (c : Cocone monCat F) : MonoidData where
  Carrier := {x : (Ap c).Carrier //
    ∃ (i : F.I.Idx) (a : (Ob F i).Carrier), MonHom.toFun (Ci c i) a = x}
  one := ⟨(Ap c).one, F.I.base, (Ob F F.I.base).one, MonHom.map_one (Ci c F.I.base)⟩
  mul := fun x y => ⟨(Ap c).mul x.1 y.1, img_mul F c x.1 y.1 x.2 y.2⟩
  one_mul := fun x => Subtype.ext ((Ap c).one_mul x.1)
  mul_one := fun x => Subtype.ext ((Ap c).mul_one x.1)
  mul_assoc := fun x y z => Subtype.ext ((Ap c).mul_assoc x.1 y.1 z.1)

def imgCocone (F : DirDiag monCat) (c : Cocone monCat F) : Cocone monCat F where
  apex := imgMon F c
  ι := fun i => (⟨fun a => ⟨MonHom.toFun (Ci c i) a, i, a, rfl⟩,
    Subtype.ext (MonHom.map_one (Ci c i)),
    fun a b => Subtype.ext (MonHom.map_mul (Ci c i) a b)⟩ : MonHom (Ob F i) (imgMon F c))
  comm := fun {i k} h => monHom_ext _ _ (fun a => Subtype.ext (iotaPush F c h a))

def imgIncl (F : DirDiag monCat) (c : Cocone monCat F) :
    monCat.Hom (imgCocone F c).apex c.apex :=
  (⟨fun y => Subtype.val y, rfl, fun _ _ => rfl⟩ : MonHom (imgMon F c) (Ap c))

theorem mon_J (F : DirDiag monCat) (c : Cocone monCat F) (hc : IsColimit monCat F c)
    (x : (Ap c).Carrier) :
    ∃ (i : F.I.Idx) (a : (Ob F i).Carrier), MonHom.toFun (Ci c i) a = x := by
  obtain ⟨θ, hθ, -⟩ := hc (imgCocone F c)
  obtain ⟨m, -, hm⟩ := hc c
  have e1 : monCat.id c.apex = m := hm (monCat.id c.apex) (fun i => monCat.id_comp (c.ι i))
  have e2 : monCat.comp (imgIncl F c) θ = m := hm (monCat.comp (imgIncl F c) θ) (fun i =>
    monHom_ext _ _ (fun a => congrArg Subtype.val (congrFun (congrArg MonHom.toFun (hθ i)) a)))
  have e4 : Subtype.val (MonHom.toFun θ x) = x :=
    congrFun (congrArg MonHom.toFun (e2.trans e1.symm)) x
  obtain ⟨i, a, ha⟩ := Subtype.property (MonHom.toFun θ x)
  exact ⟨i, a, ha.trans e4⟩

abbrev under (F : DirDiag monCat) : DirDiag setCat := mapDirDiag freeMonAdj.R F

abbrev Sg (F : DirDiag monCat) : Type := (i : F.I.Idx) × (Ob F i).Carrier

def mrel (F : DirDiag monCat) : Setoid (Sg F) := relSetoid (under F)

noncomputable def ub (P : DirectedPoset) (i j : P.Idx) : P.Idx :=
  Classical.choose (P.directed i j)

theorem ub_l (P : DirectedPoset) (i j : P.Idx) : P.le i (ub P i j) :=
  (Classical.choose_spec (P.directed i j)).1

theorem ub_r (P : DirectedPoset) (i j : P.Idx) : P.le j (ub P i j) :=
  (Classical.choose_spec (P.directed i j)).2

theorem mpush_refl (F : DirDiag monCat) {i : F.I.Idx} (h : F.I.le i i)
    (a : (Ob F i).Carrier) : MonHom.toFun (Mp F h) a = a :=
  pm_refl (under F) h a

theorem mpush_trans (F : DirDiag monCat) {i j k : F.I.Idx} (h1 : F.I.le i j) (h2 : F.I.le j k)
    (h3 : F.I.le i k) (a : (Ob F i).Carrier) :
    MonHom.toFun (Mp F h2) (MonHom.toFun (Mp F h1) a) = MonHom.toFun (Mp F h3) a :=
  pm_trans (under F) h1 h2 h3 a

theorem push_mul (F : DirDiag monCat) {i j u K : F.I.Idx} (hi : F.I.le i u) (hj : F.I.le j u)
    (hu : F.I.le u K) (hiK : F.I.le i K) (hjK : F.I.le j K)
    (a : (Ob F i).Carrier) (b : (Ob F j).Carrier) :
    MonHom.toFun (Mp F hu)
      (MonoidData.mul (Ob F u) (MonHom.toFun (Mp F hi) a) (MonHom.toFun (Mp F hj) b)) =
      MonoidData.mul (Ob F K) (MonHom.toFun (Mp F hiK) a) (MonHom.toFun (Mp F hjK) b) := by
  rw [MonHom.map_mul, mpush_trans F hi hu hiK, mpush_trans F hj hu hjK]

noncomputable def actRep (F : DirDiag monCat) {i : F.I.Idx} (a : (Ob F i).Carrier)
    (y : Sg F) : Sg F :=
  ⟨ub F.I i y.1, MonoidData.mul (Ob F (ub F.I i y.1)) (MonHom.toFun (Mp F (ub_l F.I i y.1)) a)
    (MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2)⟩

theorem act_wd (F : DirDiag monCat) {i : F.I.Idx} (a : (Ob F i).Carrier)
    (y y' : Sg F) (h : DRel (under F) y y') :
    DRel (under F) (actRep F a y) (actRep F a y') := by
  obtain ⟨k0, h0, h0', e0⟩ := h
  have e0' : MonHom.toFun (Mp F h0) y.2 = MonHom.toFun (Mp F h0') y'.2 := e0
  obtain ⟨K1, hK1, hK1'⟩ := F.I.directed (ub F.I i y.1) (ub F.I i y'.1)
  obtain ⟨K, hK, hk0⟩ := F.I.directed K1 k0
  have hiK : F.I.le i K := F.I.le_trans (ub_l F.I i y.1) (F.I.le_trans hK1 hK)
  have hyK : F.I.le y.1 K := F.I.le_trans h0 hk0
  have hyK' : F.I.le y'.1 K := F.I.le_trans h0' hk0
  refine ⟨K, F.I.le_trans hK1 hK, F.I.le_trans hK1' hK, ?_⟩
  show MonHom.toFun (Mp F (F.I.le_trans hK1 hK))
      (MonoidData.mul (Ob F (ub F.I i y.1)) (MonHom.toFun (Mp F (ub_l F.I i y.1)) a)
        (MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2)) =
    MonHom.toFun (Mp F (F.I.le_trans hK1' hK))
      (MonoidData.mul (Ob F (ub F.I i y'.1)) (MonHom.toFun (Mp F (ub_l F.I i y'.1)) a)
        (MonHom.toFun (Mp F (ub_r F.I i y'.1)) y'.2))
  rw [push_mul F _ _ _ hiK hyK, push_mul F _ _ _ hiK hyK',
    ← mpush_trans F h0 hk0 hyK, ← mpush_trans F h0' hk0 hyK', e0']

noncomputable def act (F : DirDiag monCat) {i : F.I.Idx} (a : (Ob F i).Carrier) :
    Quotient (mrel F) → Quotient (mrel F) :=
  Quotient.lift (fun y => Quotient.mk (mrel F) (actRep F a y))
    (fun y y' h => Quotient.sound (act_wd F a y y' h))

theorem act_one (F : DirDiag monCat) (i : F.I.Idx) :
    act F (MonoidData.one (Ob F i)) = fun x => x := by
  funext x
  revert x
  apply Quotient.ind
  intro y
  show Quotient.mk (mrel F) (actRep F (MonoidData.one (Ob F i)) y) = Quotient.mk (mrel F) y
  apply Quotient.sound
  refine ⟨ub F.I i y.1, F.I.le_refl (ub F.I i y.1), ub_r F.I i y.1, ?_⟩
  show MonHom.toFun (Mp F (F.I.le_refl (ub F.I i y.1)))
      (MonoidData.mul (Ob F (ub F.I i y.1))
        (MonHom.toFun (Mp F (ub_l F.I i y.1)) (MonoidData.one (Ob F i)))
        (MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2)) =
    MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2
  rw [mpush_refl, MonHom.map_one, MonoidData.one_mul]

theorem act_mul (F : DirDiag monCat) {i : F.I.Idx} (a b : (Ob F i).Carrier) :
    act F (MonoidData.mul (Ob F i) a b) = fun x => act F a (act F b x) := by
  funext x
  revert x
  apply Quotient.ind
  intro y
  show Quotient.mk (mrel F) (actRep F (MonoidData.mul (Ob F i) a b) y) =
    Quotient.mk (mrel F) (actRep F a (actRep F b y))
  apply Quotient.sound
  have hw : F.I.le y.1 (ub F.I i (ub F.I i y.1)) :=
    F.I.le_trans (ub_r F.I i y.1) (ub_r F.I i (ub F.I i y.1))
  refine ⟨ub F.I i (ub F.I i y.1), ub_r F.I i (ub F.I i y.1),
    F.I.le_refl (ub F.I i (ub F.I i y.1)), ?_⟩
  show MonHom.toFun (Mp F (ub_r F.I i (ub F.I i y.1)))
      (MonoidData.mul (Ob F (ub F.I i y.1))
        (MonHom.toFun (Mp F (ub_l F.I i y.1)) (MonoidData.mul (Ob F i) a b))
        (MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2)) =
    MonHom.toFun (Mp F (F.I.le_refl (ub F.I i (ub F.I i y.1))))
      (MonoidData.mul (Ob F (ub F.I i (ub F.I i y.1)))
        (MonHom.toFun (Mp F (ub_l F.I i (ub F.I i y.1))) a)
        (MonHom.toFun (Mp F (ub_r F.I i (ub F.I i y.1)))
          (MonoidData.mul (Ob F (ub F.I i y.1)) (MonHom.toFun (Mp F (ub_l F.I i y.1)) b)
            (MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2))))
  rw [push_mul F _ _ _ (ub_l F.I i (ub F.I i y.1)) hw, MonHom.map_mul, mpush_refl,
    push_mul F _ _ _ (ub_l F.I i (ub F.I i y.1)) hw, MonoidData.mul_assoc]

theorem act_push (F : DirDiag monCat) {i k : F.I.Idx} (h : F.I.le i k)
    (a : (Ob F i).Carrier) : act F (MonHom.toFun (Mp F h) a) = act F a := by
  funext x
  revert x
  apply Quotient.ind
  intro y
  show Quotient.mk (mrel F) (actRep F (MonHom.toFun (Mp F h) a) y) =
    Quotient.mk (mrel F) (actRep F a y)
  apply Quotient.sound
  obtain ⟨K, h1, h2⟩ := F.I.directed (ub F.I k y.1) (ub F.I i y.1)
  have hkK : F.I.le k K := F.I.le_trans (ub_l F.I k y.1) h1
  have hyK : F.I.le y.1 K := F.I.le_trans (ub_r F.I k y.1) h1
  have hiK : F.I.le i K := F.I.le_trans h hkK
  refine ⟨K, h1, h2, ?_⟩
  show MonHom.toFun (Mp F h1)
      (MonoidData.mul (Ob F (ub F.I k y.1))
        (MonHom.toFun (Mp F (ub_l F.I k y.1)) (MonHom.toFun (Mp F h) a))
        (MonHom.toFun (Mp F (ub_r F.I k y.1)) y.2)) =
    MonHom.toFun (Mp F h2)
      (MonoidData.mul (Ob F (ub F.I i y.1)) (MonHom.toFun (Mp F (ub_l F.I i y.1)) a)
        (MonHom.toFun (Mp F (ub_r F.I i y.1)) y.2))
  rw [push_mul F _ _ _ hkK hyK, mpush_trans F h hkK hiK, push_mul F _ _ _ hiK hyK]

def endMon (X : Type) : MonoidData where
  Carrier := X → X
  one := fun x => x
  mul := fun f g x => f (g x)
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_assoc := fun _ _ _ => rfl

noncomputable def actCocone (F : DirDiag monCat) : Cocone monCat F where
  apex := endMon (Quotient (mrel F))
  ι := fun i => (⟨fun a => act F a, act_one F i, fun a b => act_mul F a b⟩ :
    MonHom (Ob F i) (endMon (Quotient (mrel F))))
  comm := fun {i k} h => monHom_ext _ _ (fun a => act_push F h a)

theorem rel_act1 (F : DirDiag monCat) {i : F.I.Idx} (a : (Ob F i).Carrier) :
    DRel (under F) ⟨i, a⟩ (actRep F a ⟨F.I.base, MonoidData.one (Ob F F.I.base)⟩) := by
  refine ⟨ub F.I i F.I.base, ub_l F.I i F.I.base, F.I.le_refl (ub F.I i F.I.base), ?_⟩
  show MonHom.toFun (Mp F (ub_l F.I i F.I.base)) a =
    MonHom.toFun (Mp F (F.I.le_refl (ub F.I i F.I.base)))
      (MonoidData.mul (Ob F (ub F.I i F.I.base)) (MonHom.toFun (Mp F (ub_l F.I i F.I.base)) a)
        (MonHom.toFun (Mp F (ub_r F.I i F.I.base)) (MonoidData.one (Ob F F.I.base))))
  rw [mpush_refl, MonHom.map_one, MonoidData.mul_one]

theorem mon_E (F : DirDiag monCat) (c : Cocone monCat F) (hc : IsColimit monCat F c)
    (i j : F.I.Idx) (a : (Ob F i).Carrier) (b : (Ob F j).Carrier)
    (h : MonHom.toFun (Ci c i) a = MonHom.toFun (Ci c j) b) :
    DRel (under F) ⟨i, a⟩ ⟨j, b⟩ := by
  obtain ⟨φ, hφ, -⟩ := hc (actCocone F)
  have h1 : MonHom.toFun φ (MonHom.toFun (Ci c i) a) = act F a :=
    congrFun (congrArg MonHom.toFun (hφ i)) a
  have h2 : MonHom.toFun φ (MonHom.toFun (Ci c j) b) = act F b :=
    congrFun (congrArg MonHom.toFun (hφ j)) b
  have e : act F a = act F b := h1.symm.trans ((congrArg (MonHom.toFun φ) h).trans h2)
  have e2 : Quotient.mk (mrel F) (actRep F a ⟨F.I.base, MonoidData.one (Ob F F.I.base)⟩) =
      Quotient.mk (mrel F) (actRep F b ⟨F.I.base, MonoidData.one (Ob F F.I.base)⟩) :=
    congrFun e (Quotient.mk (mrel F) ⟨F.I.base, MonoidData.one (Ob F F.I.base)⟩)
  have e3 : DRel (under F) (actRep F a ⟨F.I.base, MonoidData.one (Ob F F.I.base)⟩)
      (actRep F b ⟨F.I.base, MonoidData.one (Ob F F.I.base)⟩) := Quotient.exact e2
  exact drel_trans _ (drel_trans _ (rel_act1 F a) e3) (drel_symm _ (rel_act1 F b))

/-! ## Part 4: the free monoid adjunction -/

theorem forget_pres : PreservesFilteredColimits freeMonAdj.R := by
  intro F c hc
  exact JE_colim (mapDirDiag freeMonAdj.R F) (mapCocone freeMonAdj.R F c)
    (fun x => mon_J F c hc x) (fun i j a b h => mon_E F c hc i j a b h)

theorem punit_compact : IsCompact setCat PUnit := by
  intro F c hc
  obtain ⟨hJ, hE⟩ := set_JE F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 hg => ?_⟩
  · obtain ⟨i, a, ha⟩ := hJ (f PUnit.unit)
    refine ⟨i, fun _ => a, ?_⟩
    funext u
    cases u
    exact ha
  · obtain ⟨k, hi, hj, e⟩ := hE i j (g1 PUnit.unit) (g2 PUnit.unit) (congrFun hg PUnit.unit)
    refine ⟨k, hi, hj, ?_⟩
    funext u
    cases u
    exact e

def natPoset : DirectedPoset where
  Idx := Nat
  le := fun a b => a ≤ b
  le_refl := fun a => Nat.le_refl a
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  base := 0
  directed := fun i j => ⟨i + j, Nat.le_add_right i j, Nat.le_add_left j i⟩

def natDiag : DirDiag setCat where
  I := natPoset
  obj := fun (n : Nat) => {k : Nat // k < n}
  map := fun {i j} h x => ⟨Subtype.val x, Nat.lt_of_lt_of_le (Subtype.property x) h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def natCocone : Cocone setCat natDiag where
  apex := Nat
  ι := fun _ x => Subtype.val x
  comm := fun _ => rfl

theorem nat_colim : IsColimit setCat natDiag natCocone := by
  intro d
  refine ⟨fun (n : Nat) => d.ι (Nat.succ n) ⟨n, Nat.lt_succ_self n⟩, fun i => ?_,
    fun m' hm' => ?_⟩
  · funext x
    have e := congrFun (d.comm (show natPoset.le (Nat.succ (Subtype.val x)) i from
      Subtype.property x)) ⟨Subtype.val x, Nat.lt_succ_self (Subtype.val x)⟩
    exact e.symm
  · funext n
    exact congrFun (hm' (Nat.succ n)) ⟨n, Nat.lt_succ_self n⟩

theorem nat_not_compact : ¬ IsCompact setCat Nat := by
  intro h
  obtain ⟨i, g, hg⟩ := (h natDiag natCocone nat_colim).1 (fun (n : Nat) => n)
  have key : ∀ (n : Nat) (g : Nat → {k : Nat // k < n}),
      (fun x => Subtype.val (g x)) ≠ (fun x => x) := by
    intro n g hn
    have e1 : Subtype.val (g n) = n := congrFun hn n
    have e2 : Subtype.val (g n) < n := Subtype.property (g n)
    omega
  exact key i g hg

def transCocone (G : DirDiag setCat) (d : Cocone monCat (mapDirDiag freeMonAdj.L G)) :
    Cocone setCat G where
  apex := MonoidData.Carrier d.apex
  ι := fun i x => MonHom.toFun (d.ι i) [x]
  comm := fun {i j} h => funext fun x => congrFun (congrArg MonHom.toFun (d.comm h)) [x]

theorem free_pres (G : DirDiag setCat) (c : Cocone setCat G) (hc : IsColimit setCat G c) :
    IsColimit monCat (mapDirDiag freeMonAdj.L G) (mapCocone freeMonAdj.L G c) := by
  intro d
  obtain ⟨m, hm, hmu⟩ := hc (transCocone G d)
  refine ⟨@Adjunction.toLeft setCat monCat freeMonAdj c.apex d.apex m, fun i => ?_,
    fun M' hM' => ?_⟩
  · apply monHom_ext
    intro l
    induction l with
    | nil => exact (MonHom.map_one (d.ι i)).symm
    | cons x xs ih =>
      have ih' : @listEval c.apex d.apex m (List.map (c.ι i) xs) = MonHom.toFun (d.ι i) xs := ih
      have hx : m (c.ι i x) = MonHom.toFun (d.ι i) [x] := congrFun (hm i) x
      show MonoidData.mul d.apex (m (c.ι i x)) (@listEval c.apex d.apex m (List.map (c.ι i) xs)) =
        MonHom.toFun (d.ι i) (x :: xs)
      rw [hx, ih']
      exact (MonHom.map_mul (d.ι i) [x] xs).symm
  · have e : @Adjunction.toRight setCat monCat freeMonAdj c.apex d.apex M' = m :=
      hmu (@Adjunction.toRight setCat monCat freeMonAdj c.apex d.apex M')
        (fun i => funext fun x => congrFun (congrArg MonHom.toFun (hM' i)) [x])
    rw [← e]
    exact (freeMonAdj.left_inv M').symm

theorem listnat_not_compact : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro h
  obtain ⟨i, g, hg⟩ := (h _ _ (free_pres natDiag natCocone nat_colim)).1 (monCat.id (freeMonAdj.L.obj Nat))
  have key : ∀ (n : Nat) (g : List Nat → List {k : Nat // k < n}),
      List.map Subtype.val (g [n]) ≠ [n] := by
    intro n g hn
    generalize g [n] = l at hn
    cases l with
    | nil =>
      rw [List.map_nil] at hn
      cases hn
    | cons x xs =>
      rw [List.map_cons] at hn
      have e1 := (List.cons.inj hn).1
      have e2 : Subtype.val x < n := Subtype.property x
      omega
  exact key i (MonHom.toFun g) (congrFun (congrArg MonHom.toFun hg) [i])

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_468629.main :=
  ⟨Sol.part1,
    fun C => ⟨Sol.initial_compact C, Sol.coprod_compact C, Sol.coeq_compact C,
      Sol.pushout_compact C, Sol.retract_compact C⟩,
    Sol.part3, Sol.forget_pres, Sol.punit_compact,
    Sol.part1 setCat monCat freeMonAdj Sol.forget_pres PUnit Sol.punit_compact,
    Sol.nat_not_compact, Sol.listnat_not_compact⟩
