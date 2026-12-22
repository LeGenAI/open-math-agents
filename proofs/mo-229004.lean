import OMAStatements.S_mo_229004
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.CompactOpen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Constructions.SumProd

open scoped unitInterval

namespace Sol

open OMA.S_mo_229004

noncomputable section

-- Basic infrastructure

theorem pm_ext {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have : f = g := ContinuousMap.ext h
      subst this
      rfl

theorem ph_of {X Y : PointedSpace} (f g : PointedMap X Y) (H : I × X.carrier → Y.carrier)
    (hc : Continuous H) (h0 : ∀ x, H (0, x) = f.toFun x) (h1 : ∀ x, H (1, x) = g.toFun x)
    (hpt : ∀ t, H (t, X.pt) = Y.pt) : PointedHomotopic f g :=
  ⟨{ toFun := H
     continuous_toFun := hc
     map_zero_left := h0
     map_one_left := h1
     prop' := fun t x hx => by
       rw [Set.mem_singleton_iff] at hx
       subst hx
       exact (hpt t).trans f.map_pt.symm }⟩

theorem ph_refl {X Y : PointedSpace} (f : PointedMap X Y) : PointedHomotopic f f :=
  ContinuousMap.HomotopicRel.refl f.toFun

theorem ph_symm {X Y : PointedSpace} {f g : PointedMap X Y} (h : PointedHomotopic f g) :
    PointedHomotopic g f :=
  ContinuousMap.HomotopicRel.symm h

theorem ph_trans {X Y : PointedSpace} {f g k : PointedMap X Y} (h : PointedHomotopic f g)
    (h' : PointedHomotopic g k) : PointedHomotopic f k :=
  ContinuousMap.HomotopicRel.trans h h'

theorem ph_of_eq {X Y : PointedSpace} {f g : PointedMap X Y} (h : f = g) :
    PointedHomotopic f g := h ▸ ph_refl f

theorem ph_post {X Y Z : PointedSpace} (h : PointedMap Y Z) {f g : PointedMap X Y}
    (hfg : PointedHomotopic f g) : PointedHomotopic (h.comp f) (h.comp g) := by
  obtain ⟨H⟩ := hfg
  refine ph_of _ _ (fun p => h.toFun (H p)) (h.toFun.continuous.comp H.continuous) ?_ ?_ ?_
  · intro x
    show h.toFun (H (0, x)) = h.toFun (f.toFun x)
    rw [H.apply_zero]
  · intro x
    show h.toFun (H (1, x)) = h.toFun (g.toFun x)
    rw [H.apply_one]
  · intro t
    show h.toFun (H (t, X.pt)) = Z.pt
    rw [H.eq_fst t (Set.mem_singleton X.pt), f.map_pt, h.map_pt]

theorem ph_pre {X Y Z : PointedSpace} (k : PointedMap X Y) {f g : PointedMap Y Z}
    (hfg : PointedHomotopic f g) : PointedHomotopic (f.comp k) (g.comp k) := by
  obtain ⟨H⟩ := hfg
  refine ph_of _ _ (fun p => H (p.1, k.toFun p.2))
    (H.continuous.comp (continuous_fst.prodMk (k.toFun.continuous.comp continuous_snd)))
    ?_ ?_ ?_
  · intro x
    exact H.apply_zero (k.toFun x)
  · intro x
    exact H.apply_one (k.toFun x)
  · intro t
    show H (t, k.toFun X.pt) = Z.pt
    rw [k.map_pt, H.eq_fst t (Set.mem_singleton Y.pt), f.map_pt]

theorem comp_id' {X Y : PointedSpace} (f : PointedMap X Y) : f.comp (PointedMap.id X) = f :=
  pm_ext fun _ => rfl

theorem id_comp' {X Y : PointedSpace} (f : PointedMap X Y) : (PointedMap.id Y).comp f = f :=
  pm_ext fun _ => rfl

theorem comp_const' {W X Z : PointedSpace} (f : PointedMap X Z) :
    f.comp (PointedMap.const W X) = PointedMap.const W Z :=
  pm_ext fun _ => f.map_pt

theorem const_comp' {W X Z : PointedSpace} (f : PointedMap W X) :
    (PointedMap.const X Z).comp f = PointedMap.const W Z :=
  pm_ext fun _ => rfl

theorem cls_surj {X Y : PointedSpace} (q : PointedHomotopyClasses X Y) :
    ∃ f, pointedClass f = q :=
  Quotient.exists_rep q

theorem cls_out {X Y : PointedSpace} (q : PointedHomotopyClasses X Y) :
    pointedClass (Quotient.out (s := pointedHomotopicSetoid X Y) q) = q :=
  Quotient.out_eq q

theorem cls_sound {X Y : PointedSpace} {f g : PointedMap X Y} (h : PointedHomotopic f g) :
    pointedClass f = pointedClass g :=
  Quotient.sound h

theorem cls_exact {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : pointedClass f = pointedClass g) : PointedHomotopic f g :=
  Quotient.exact h

/-- precomposition on classes -/
def preCls {X Y Z : PointedSpace} (k : PointedMap X Y) :
    PointedHomotopyClasses Y Z → PointedHomotopyClasses X Z :=
  Quotient.lift (fun f => pointedClass (f.comp k)) fun _ _ h => Quotient.sound (ph_pre k h)

theorem preCls_post {X Y Z W : PointedSpace} (k : PointedMap X Y) (h : PointedMap Z W)
    (a : PointedHomotopyClasses Y Z) :
    preCls k (postCompClass h a) = postCompClass h (preCls k a) := by
  obtain ⟨f, rfl⟩ := cls_surj a
  rfl

theorem preCls_comp {X Y Y' Z : PointedSpace} (k : PointedMap X Y) (k' : PointedMap Y Y')
    (a : PointedHomotopyClasses Y' Z) : preCls k (preCls k' a) = preCls (k'.comp k) a := by
  obtain ⟨f, rfl⟩ := cls_surj a
  rfl

theorem preCls_of_hom {X Z : PointedSpace} {k : PointedMap X X}
    (hk : PointedHomotopic k (PointedMap.id X)) (a : PointedHomotopyClasses X Z) :
    preCls k a = a := by
  obtain ⟨f, rfl⟩ := cls_surj a
  show pointedClass (f.comp k) = pointedClass f
  rw [cls_sound (ph_post f hk), comp_id']

theorem preCls_const {X Y Z : PointedSpace} (k : PointedMap X Y) :
    preCls k (constClass Y Z) = constClass X Z := by
  show pointedClass ((PointedMap.const Y Z).comp k) = pointedClass (PointedMap.const X Z)
  rw [const_comp']

-- Quotient continuity

theorem cont_prod_quot {α Z : Type} [TopologicalSpace α] [TopologicalSpace Z] {s : Setoid α}
    {g : I × Quotient s → Z}
    (hg : Continuous fun p : I × α => g (p.1, Quotient.mk s p.2)) : Continuous g :=
  (isQuotientMap_quotient_mk' (s := s)).continuous_lift_prod_right hg

theorem cont_susp {Y : PointedSpace} {Z : Type} [TopologicalSpace Z]
    {g : I × (ReducedSusp Y).carrier → Z}
    (hg : Continuous fun p : I × (I × Y.carrier) => g (p.1, suspMk Y p.2.1 p.2.2)) :
    Continuous g :=
  cont_prod_quot (s := suspSetoid Y) hg

theorem cont_wedge {X Y : PointedSpace} {Z : Type} [TopologicalSpace Z]
    {g : I × (WedgeSum X Y).carrier → Z}
    (h1 : Continuous fun p : I × X.carrier => g (p.1, (wedgeInl X Y).toFun p.2))
    (h2 : Continuous fun p : I × Y.carrier => g (p.1, (wedgeInr X Y).toFun p.2)) :
    Continuous g := by
  apply cont_prod_quot (s := wedgeSetoid X Y)
  have hc := (h1.sumElim h2).comp
    (Homeomorph.prodSumDistrib (X := I) (Y := X.carrier) (Z := Y.carrier)).continuous
  convert hc using 1
  funext p
  rcases p with ⟨t, x | y⟩ <;> rfl

theorem susp_ind {Y : PointedSpace} {P : (ReducedSusp Y).carrier → Prop}
    (h : ∀ t y, P (suspMk Y t y)) (q : (ReducedSusp Y).carrier) : P q := by
  obtain ⟨⟨t, y⟩, rfl⟩ := Quotient.exists_rep (s := suspSetoid Y) q
  exact h t y

theorem wedge_ind {X Y : PointedSpace} {P : (WedgeSum X Y).carrier → Prop}
    (h1 : ∀ x, P ((wedgeInl X Y).toFun x)) (h2 : ∀ y, P ((wedgeInr X Y).toFun y))
    (q : (WedgeSum X Y).carrier) : P q := by
  obtain ⟨a | b, rfl⟩ := Quotient.exists_rep (s := wedgeSetoid X Y) q
  · exact h1 a
  · exact h2 b

theorem susp_zero (Y : PointedSpace) (y : Y.carrier) : suspMk Y 0 y = (ReducedSusp Y).pt :=
  Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

theorem susp_one (Y : PointedSpace) (y : Y.carrier) : suspMk Y 1 y = (ReducedSusp Y).pt :=
  Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)

theorem susp_pt (Y : PointedSpace) (t : I) : suspMk Y t Y.pt = (ReducedSusp Y).pt :=
  Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)

theorem path_cont {α : Type} [TopologicalSpace α] {Z : Type} [TopologicalSpace Z] {a b : Z}
    (F : α → Path a b) (h : Continuous fun q : α × I => F q.1 q.2) : Continuous F := by
  rw [continuous_induced_rng]
  exact ContinuousMap.continuous_of_continuous_uncurry _ h

theorem cont_loopEval {α : Type} [TopologicalSpace α] {Z : PointedSpace}
    {F : α → (LoopSpacePt Z).carrier} {r : α → I} (hF : Continuous F) (hr : Continuous r) :
    Continuous fun a => loopEval (F a) (r a) :=
  continuous_eval.comp ((continuous_induced_dom.comp hF).prodMk hr)

theorem loopEval_zero {Z : PointedSpace} (γ : (LoopSpacePt Z).carrier) : loopEval γ 0 = Z.pt :=
  Path.source γ

theorem loopEval_one {Z : PointedSpace} (γ : (LoopSpacePt Z).carrier) : loopEval γ 1 = Z.pt :=
  Path.target γ

-- Part (1): adjunction

theorem adj_from_to {Y Z : PointedSpace} (f : PointedMap (ReducedSusp Y) Z) :
    suspAdjFrom (suspAdjTo f) = f := by
  apply pm_ext
  intro q
  exact susp_ind (P := fun q => (suspAdjFrom (suspAdjTo f)).toFun q = f.toFun q)
    (fun _ _ => rfl) q

theorem adj_to_from {Y Z : PointedSpace} (g : PointedMap Y (LoopSpacePt Z)) :
    suspAdjTo (suspAdjFrom g) = g :=
  pm_ext fun _ => Path.ext (funext fun _ => rfl)

/-- the path family attached to a homotopy of maps out of a suspension -/
def adjHom {Y Z : PointedSpace} {f g : PointedMap (ReducedSusp Y) Z}
    (H : ContinuousMap.HomotopyRel f.toFun g.toFun {(ReducedSusp Y).pt}) (p : I × Y.carrier) :
    Path Z.pt Z.pt where
  toFun t := H (p.1, suspMk Y t p.2)
  continuous_toFun := H.continuous.comp ((continuous_const : Continuous fun _ : I => p.1).prodMk
    (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)))
  source' := by
    show H (p.1, suspMk Y 0 p.2) = Z.pt
    rw [susp_zero, H.eq_fst _ (Set.mem_singleton _), f.map_pt]
  target' := by
    show H (p.1, suspMk Y 1 p.2) = Z.pt
    rw [susp_one, H.eq_fst _ (Set.mem_singleton _), f.map_pt]

theorem adjTo_resp {Y Z : PointedSpace} {f g : PointedMap (ReducedSusp Y) Z}
    (h : PointedHomotopic f g) : PointedHomotopic (suspAdjTo f) (suspAdjTo g) := by
  obtain ⟨H⟩ := h
  refine ph_of _ _ (adjHom H) ?_ ?_ ?_ ?_
  · apply path_cont
    exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  · intro y
    exact Path.ext (funext fun t => H.apply_zero (suspMk Y t y))
  · intro y
    exact Path.ext (funext fun t => H.apply_one (suspMk Y t y))
  · intro s
    refine Path.ext (funext fun t => ?_)
    show H (s, suspMk Y t Y.pt) = Z.pt
    rw [susp_pt, H.eq_fst _ (Set.mem_singleton _), f.map_pt]

theorem loop_base_gen {Y Z : PointedSpace} (F : Y.carrier → (LoopSpacePt Z).carrier)
    (hF : F Y.pt = (LoopSpacePt Z).pt) (r : I × Y.carrier) (hr : SuspBase Y r) :
    loopEval (F r.2) r.1 = Z.pt := by
  rcases hr with h0 | h1 | hy
  · rw [h0]; exact loopEval_zero _
  · rw [h1]; exact loopEval_one _
  · rw [hy, hF]; rfl

/-- the homotopy of maps out of a suspension attached to a homotopy of adjoints -/
def adjFromH {Y Z : PointedSpace} {f g : PointedMap Y (LoopSpacePt Z)}
    (H : ContinuousMap.HomotopyRel f.toFun g.toFun {Y.pt}) (q : I × (ReducedSusp Y).carrier) :
    Z.carrier :=
  Quotient.lift (fun p : I × Y.carrier => loopEval (H (q.1, p.2)) p.1) (fun p p' hpp => by
    rcases hpp with rfl | ⟨hp, hq⟩
    · rfl
    · have hF : H (q.1, Y.pt) = (LoopSpacePt Z).pt :=
        (H.eq_fst q.1 (Set.mem_singleton Y.pt)).trans f.map_pt
      exact (loop_base_gen (fun y => H (q.1, y)) hF p hp).trans
        (loop_base_gen (fun y => H (q.1, y)) hF p' hq).symm) q.2

theorem adjFrom_resp {Y Z : PointedSpace} {f g : PointedMap Y (LoopSpacePt Z)}
    (h : PointedHomotopic f g) : PointedHomotopic (suspAdjFrom f) (suspAdjFrom g) := by
  obtain ⟨H⟩ := h
  refine ph_of _ _ (adjFromH H) ?_ ?_ ?_ ?_
  · apply cont_susp
    show Continuous fun p : I × (I × Y.carrier) => loopEval (H (p.1, p.2.2)) p.2.1
    exact cont_loopEval (H.continuous.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))) (continuous_fst.comp continuous_snd)
  · intro q
    exact susp_ind (P := fun q => adjFromH H (0, q) = (suspAdjFrom f).toFun q) (fun t y => by
      show loopEval (H (0, y)) t = loopEval (f.toFun y) t
      rw [H.apply_zero]) q
  · intro q
    exact susp_ind (P := fun q => adjFromH H (1, q) = (suspAdjFrom g).toFun q) (fun t y => by
      show loopEval (H (1, y)) t = loopEval (g.toFun y) t
      rw [H.apply_one]) q
  · intro s
    exact loopEval_zero _

/-- the adjunction bijection on homotopy classes -/
def adjCls {Y Z : PointedSpace} :
    PointedHomotopyClasses (ReducedSusp Y) Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z) where
  toFun := Quotient.lift (fun f => pointedClass (suspAdjTo f))
    fun _ _ h => Quotient.sound (adjTo_resp h)
  invFun := Quotient.lift (fun g => pointedClass (suspAdjFrom g))
    fun _ _ h => Quotient.sound (adjFrom_resp h)
  left_inv := fun q => by
    obtain ⟨f, rfl⟩ := cls_surj q
    exact congrArg pointedClass (adj_from_to f)
  right_inv := fun q => by
    obtain ⟨g, rfl⟩ := cls_surj q
    exact congrArg pointedClass (adj_to_from g)

theorem adjCls_cls {Y Z : PointedSpace} (f : PointedMap (ReducedSusp Y) Z) :
    adjCls (pointedClass f) = pointedClass (suspAdjTo f) := rfl

theorem part1d (Y : PointedSpace) :
    (suspCounit (ReducedSusp Y)).comp (suspMap (suspUnit Y)) = PointedMap.id (ReducedSusp Y) := by
  apply pm_ext
  intro q
  exact susp_ind (P := fun q => ((suspCounit (ReducedSusp Y)).comp
    (suspMap (suspUnit Y))).toFun q = (PointedMap.id (ReducedSusp Y)).toFun q)
    (fun _ _ => rfl) q

theorem part1e (X : PointedSpace) :
    (loopMap (suspCounit X)).comp (suspUnit (LoopSpacePt X)) = PointedMap.id (LoopSpacePt X) :=
  pm_ext fun _ => Path.ext (funext fun _ => rfl)

-- Part (4)

theorem part4a {X : PointedSpace} (C : CoHSpace X) :
    PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) := by
  obtain ⟨H1⟩ := C.counit_left
  obtain ⟨H2⟩ := C.counit_right
  refine ph_of _ _ (fun p => (H1 p, H2 p)) (H1.continuous.prodMk H2.continuous) ?_ ?_ ?_
  · intro x
    show (H1 (0, x), H2 (0, x)) = (wedgeIncl X X).toFun (C.comul.toFun x)
    rw [H1.apply_zero, H2.apply_zero]
    exact wedge_ind (P := fun w => ((wedgeProj₁ X X).toFun w, (wedgeProj₂ X X).toFun w) =
      (wedgeIncl X X).toFun w) (fun _ => rfl) (fun _ => rfl) (C.comul.toFun x)
  · intro x
    show (H1 (1, x), H2 (1, x)) = (x, x)
    rw [H1.apply_one, H2.apply_one]
    rfl
  · intro t
    exact Prod.ext ((H1.eq_fst t (Set.mem_singleton _)).trans
      ((wedgeProj₁ X X).comp C.comul).map_pt) ((H2.eq_fst t (Set.mem_singleton _)).trans
      ((wedgeProj₂ X X).comp C.comul).map_pt)

theorem part4b {X : PointedSpace} (C : CoHSpace X) (R : ReducedCohomologyCupData)
    (a b : R.H X) : R.cup a b = R.zero X := by
  rw [R.cup_eq_diag, ← R.map_homotopic (part4a C) (R.extProd a b), R.map_comp,
    R.wedge_vanish, R.map_zero]

-- Part (5a)

theorem part5a (X Y : PointedSpace) (hXY : Nonempty (PointedHomotopyEquiv X (ReducedSusp Y))) :
    ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
      PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X) := by
  obtain ⟨e⟩ := hXY
  refine ⟨(suspMap (loopMap e.invFun)).comp ((suspMap (suspUnit Y)).comp e.toFun), ?_⟩
  have key : (suspCounit X).comp ((suspMap (loopMap e.invFun)).comp
      ((suspMap (suspUnit Y)).comp e.toFun)) = e.invFun.comp e.toFun := by
    apply pm_ext
    intro x
    exact susp_ind (P := fun q => (suspCounit X).toFun ((suspMap (loopMap e.invFun)).toFun
      ((suspMap (suspUnit Y)).toFun q)) = e.invFun.toFun q) (fun _ _ => rfl) (e.toFun.toFun x)
  rw [key]
  exact e.left_inv

-- Wedge lemmas

theorem cod_inl {X Y Z : PointedSpace} (f : PointedMap X Z) (g : PointedMap Y Z) :
    (wedgeCod f g).comp (wedgeInl X Y) = f := pm_ext fun _ => rfl

theorem cod_inr {X Y Z : PointedSpace} (f : PointedMap X Z) (g : PointedMap Y Z) :
    (wedgeCod f g).comp (wedgeInr X Y) = g := pm_ext fun _ => rfl

theorem wedge_ext {X Y Z : PointedSpace} {F G : PointedMap (WedgeSum X Y) Z}
    (h1 : ∀ x, F.toFun ((wedgeInl X Y).toFun x) = G.toFun ((wedgeInl X Y).toFun x))
    (h2 : ∀ y, F.toFun ((wedgeInr X Y).toFun y) = G.toFun ((wedgeInr X Y).toFun y)) : F = G := by
  apply pm_ext
  intro q
  exact wedge_ind (P := fun q => F.toFun q = G.toFun q) h1 h2 q

theorem comp_cod {X Y Z W : PointedSpace} (h : PointedMap Z W) (f : PointedMap X Z)
    (g : PointedMap Y Z) : h.comp (wedgeCod f g) = wedgeCod (h.comp f) (h.comp g) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem cod_const_left {X Y Z : PointedSpace} (g : PointedMap Y Z) :
    wedgeCod (PointedMap.const X Z) g = g.comp (wedgeProj₂ X Y) :=
  wedge_ext (fun _ => g.map_pt.symm) (fun _ => rfl)

theorem cod_const_right {X Y Z : PointedSpace} (f : PointedMap X Z) :
    wedgeCod f (PointedMap.const Y Z) = f.comp (wedgeProj₁ X Y) :=
  wedge_ext (fun _ => rfl) (fun _ => f.map_pt.symm)

theorem cod_map_left {A B Y Z : PointedSpace} (k : PointedMap B Z) (c : PointedMap A B)
    (h : PointedMap Y Z) :
    wedgeCod (k.comp c) h = (wedgeCod k h).comp (wedgeMap c (PointedMap.id Y)) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem cod_map_right {A B X Z : PointedSpace} (f : PointedMap X Z) (k : PointedMap B Z)
    (c : PointedMap A B) :
    wedgeCod f (k.comp c) = (wedgeCod f k).comp (wedgeMap (PointedMap.id X) c) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem cod_assoc {X Y Z W : PointedSpace} (f : PointedMap X W) (g : PointedMap Y W)
    (h : PointedMap Z W) :
    wedgeCod (wedgeCod f g) h = (wedgeCod f (wedgeCod g h)).comp (wedgeAssoc X Y Z) := by
  apply pm_ext
  intro q
  refine wedge_ind (P := fun q => (wedgeCod (wedgeCod f g) h).toFun q =
    ((wedgeCod f (wedgeCod g h)).comp (wedgeAssoc X Y Z)).toFun q) (fun w => ?_) (fun _ => rfl) q
  exact wedge_ind (P := fun w => (wedgeCod (wedgeCod f g) h).toFun
    ((wedgeInl (WedgeSum X Y) Z).toFun w) = ((wedgeCod f (wedgeCod g h)).comp
    (wedgeAssoc X Y Z)).toFun ((wedgeInl (WedgeSum X Y) Z).toFun w)) (fun _ => rfl)
    (fun _ => rfl) w

theorem cod_fold_left {X Z : PointedSpace} (f : PointedMap X Z) (c : PointedMap X X) :
    wedgeCod (f.comp c) f = f.comp ((wedgeFold X).comp (wedgeMap c (PointedMap.id X))) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem cod_fold_right {X Z : PointedSpace} (f : PointedMap X Z) (c : PointedMap X X) :
    wedgeCod f (f.comp c) = f.comp ((wedgeFold X).comp (wedgeMap (PointedMap.id X) c)) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

/-- homotopy of copairings -/
def codH {X Y Z : PointedSpace} {f f' : PointedMap X Z} {g g' : PointedMap Y Z}
    (H : ContinuousMap.HomotopyRel f.toFun f'.toFun {X.pt})
    (G : ContinuousMap.HomotopyRel g.toFun g'.toFun {Y.pt}) (q : I × (WedgeSum X Y).carrier) :
    Z.carrier :=
  Quotient.lift (Sum.elim (fun x => H (q.1, x)) (fun y => G (q.1, y))) (fun a b hab => by
    have e1 : H (q.1, X.pt) = Z.pt := (H.eq_fst q.1 (Set.mem_singleton X.pt)).trans f.map_pt
    have e2 : G (q.1, Y.pt) = Z.pt := (G.eq_fst q.1 (Set.mem_singleton Y.pt)).trans g.map_pt
    rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact e1.trans e2.symm
    · exact e2.trans e1.symm) q.2

theorem cod_resp {X Y Z : PointedSpace} {f f' : PointedMap X Z} {g g' : PointedMap Y Z}
    (hf : PointedHomotopic f f') (hg : PointedHomotopic g g') :
    PointedHomotopic (wedgeCod f g) (wedgeCod f' g') := by
  obtain ⟨H⟩ := hf
  obtain ⟨G⟩ := hg
  refine ph_of _ _ (codH H G) ?_ ?_ ?_ ?_
  · apply cont_wedge
    · exact H.continuous.comp (continuous_fst.prodMk continuous_snd)
    · exact G.continuous.comp (continuous_fst.prodMk continuous_snd)
  · intro q
    exact wedge_ind (P := fun q => codH H G (0, q) = (wedgeCod f g).toFun q)
      (fun x => H.apply_zero x) (fun y => G.apply_zero y) q
  · intro q
    exact wedge_ind (P := fun q => codH H G (1, q) = (wedgeCod f' g').toFun q)
      (fun x => H.apply_one x) (fun y => G.apply_one y) q
  · intro t
    exact (H.eq_fst t (Set.mem_singleton X.pt)).trans f.map_pt

-- Part (3): Yoneda

/-- multiplication from a co-H-structure -/
def coMul {X : PointedSpace} (C : CoHSpace X) (Z : PointedSpace) :
    PointedHomotopyClasses X Z → PointedHomotopyClasses X Z → PointedHomotopyClasses X Z :=
  Quotient.lift₂ (fun f g => pointedClass ((wedgeCod f g).comp C.comul))
    fun _ _ _ _ hf hg => Quotient.sound (ph_pre C.comul (cod_resp hf hg))

theorem coMul_cls {X Z : PointedSpace} (C : CoHSpace X) (f g : PointedMap X Z) :
    coMul C Z (pointedClass f) (pointedClass g) = pointedClass ((wedgeCod f g).comp C.comul) :=
  rfl

def magmaOfCoH {X : PointedSpace} (C : CoHSpace X) : NaturalUnitalMagma X where
  mul := coMul C
  one_mul := fun Z a => by
    obtain ⟨g, rfl⟩ := cls_surj a
    show pointedClass ((wedgeCod (PointedMap.const X Z) g).comp C.comul) = pointedClass g
    rw [cod_const_left]
    show pointedClass (g.comp ((wedgeProj₂ X X).comp C.comul)) = pointedClass g
    rw [cls_sound (ph_post g C.counit_right), comp_id']
  mul_one := fun Z a => by
    obtain ⟨f, rfl⟩ := cls_surj a
    show pointedClass ((wedgeCod f (PointedMap.const X Z)).comp C.comul) = pointedClass f
    rw [cod_const_right]
    show pointedClass (f.comp ((wedgeProj₁ X X).comp C.comul)) = pointedClass f
    rw [cls_sound (ph_post f C.counit_left), comp_id']
  natural := fun {Z W} h a b => by
    obtain ⟨f, rfl⟩ := cls_surj a
    obtain ⟨g, rfl⟩ := cls_surj b
    show pointedClass (h.comp ((wedgeCod f g).comp C.comul)) =
      pointedClass ((wedgeCod (h.comp f) (h.comp g)).comp C.comul)
    rw [← comp_cod]
    rfl

def groupOfCoGroup {X : PointedSpace} (G : HomotopyCoGroup X) : NaturalGroupStructure X where
  toNaturalUnitalMagma := magmaOfCoH G.toCoHSpace
  mul_assoc := fun Z a b c => by
    obtain ⟨f, rfl⟩ := cls_surj a
    obtain ⟨g, rfl⟩ := cls_surj b
    obtain ⟨h, rfl⟩ := cls_surj c
    show pointedClass ((wedgeCod ((wedgeCod f g).comp G.comul) h).comp G.comul) =
      pointedClass ((wedgeCod f ((wedgeCod g h).comp G.comul)).comp G.comul)
    rw [cod_map_left, cod_map_right, cod_assoc]
    exact cls_sound (ph_post (wedgeCod f (wedgeCod g h)) G.coassoc)
  inv := fun Z => Quotient.lift (fun f => pointedClass (f.comp G.coinv))
    fun _ _ h => Quotient.sound (ph_pre G.coinv h)
  inv_mul_cancel := fun Z a => by
    obtain ⟨f, rfl⟩ := cls_surj a
    show pointedClass ((wedgeCod (f.comp G.coinv) f).comp G.comul) =
      pointedClass (PointedMap.const X Z)
    rw [cod_fold_left]
    show pointedClass (f.comp ((wedgeFold X).comp ((wedgeMap G.coinv (PointedMap.id X)).comp
      G.comul))) = _
    rw [cls_sound (ph_post f G.coinv_left), comp_const']
  mul_inv_cancel := fun Z a => by
    obtain ⟨f, rfl⟩ := cls_surj a
    show pointedClass ((wedgeCod f (f.comp G.coinv)).comp G.comul) =
      pointedClass (PointedMap.const X Z)
    rw [cod_fold_right]
    show pointedClass (f.comp ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) G.coinv).comp
      G.comul))) = _
    rw [cls_sound (ph_post f G.coinv_right), comp_const']

/-- Yoneda comultiplication -/
noncomputable def ycomul {X : PointedSpace} (N : NaturalUnitalMagma X) :
    PointedMap X (WedgeSum X X) :=
  Quotient.out (s := pointedHomotopicSetoid X (WedgeSum X X))
    (N.mul (WedgeSum X X) (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))

theorem ycomul_cls {X : PointedSpace} (N : NaturalUnitalMagma X) :
    pointedClass (ycomul N) =
      N.mul (WedgeSum X X) (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)) :=
  Quotient.out_eq _

theorem yoneda_mul {X : PointedSpace} (N : NaturalUnitalMagma X) (Z : PointedSpace)
    (f g : PointedMap X Z) :
    N.mul Z (pointedClass f) (pointedClass g) = pointedClass ((wedgeCod f g).comp (ycomul N)) := by
  have h1 : pointedClass ((wedgeCod f g).comp (ycomul N)) =
      postCompClass (wedgeCod f g) (pointedClass (ycomul N)) := rfl
  rw [h1, ycomul_cls, N.natural]
  show _ = N.mul Z (pointedClass ((wedgeCod f g).comp (wedgeInl X X)))
    (pointedClass ((wedgeCod f g).comp (wedgeInr X X)))
  rw [cod_inl, cod_inr]

noncomputable def coHOfMagma {X : PointedSpace} (N : NaturalUnitalMagma X) : CoHSpace X where
  comul := ycomul N
  counit_left := by
    apply cls_exact
    show pointedClass ((wedgeCod (PointedMap.id X) (PointedMap.const X X)).comp (ycomul N)) = _
    rw [← yoneda_mul]
    exact N.mul_one X _
  counit_right := by
    apply cls_exact
    show pointedClass ((wedgeCod (PointedMap.const X X) (PointedMap.id X)).comp (ycomul N)) = _
    rw [← yoneda_mul]
    exact N.one_mul X _

theorem assoc_lhs {X : PointedSpace} (c : PointedMap X (WedgeSum X X)) :
    (wedgeAssoc X X X).comp (wedgeMap c (PointedMap.id X)) =
      wedgeCod ((wedgeCod (wedgeInl X (WedgeSum X X))
        ((wedgeInr X (WedgeSum X X)).comp (wedgeInl X X))).comp c)
        ((wedgeInr X (WedgeSum X X)).comp (wedgeInr X X)) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem assoc_rhs {X : PointedSpace} (c : PointedMap X (WedgeSum X X)) :
    wedgeMap (PointedMap.id X) c =
      wedgeCod (wedgeInl X (WedgeSum X X)) ((wedgeInr X (WedgeSum X X)).comp c) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem fold_left {X : PointedSpace} (c : PointedMap X X) :
    (wedgeFold X).comp (wedgeMap c (PointedMap.id X)) = wedgeCod c (PointedMap.id X) :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

theorem fold_right {X : PointedSpace} (c : PointedMap X X) :
    (wedgeFold X).comp (wedgeMap (PointedMap.id X) c) = wedgeCod (PointedMap.id X) c :=
  wedge_ext (fun _ => rfl) (fun _ => rfl)

noncomputable def coGroupOfGroup {X : PointedSpace} (N : NaturalGroupStructure X) :
    HomotopyCoGroup X where
  toCoHSpace := coHOfMagma N.toNaturalUnitalMagma
  coassoc := by
    apply cls_exact
    let M := N.toNaturalUnitalMagma
    let c := ycomul M
    let i1 := wedgeInl X (WedgeSum X X)
    let i2 := (wedgeInr X (WedgeSum X X)).comp (wedgeInl X X)
    let i3 := (wedgeInr X (WedgeSum X X)).comp (wedgeInr X X)
    have hinr : pointedClass ((wedgeInr X (WedgeSum X X)).comp c) =
        M.mul _ (pointedClass i2) (pointedClass i3) := by
      show postCompClass (wedgeInr X (WedgeSum X X)) (pointedClass c) = _
      rw [ycomul_cls, M.natural]
      rfl
    calc pointedClass ((wedgeAssoc X X X).comp ((wedgeMap c (PointedMap.id X)).comp c))
        = pointedClass (((wedgeAssoc X X X).comp (wedgeMap c (PointedMap.id X))).comp c) := rfl
      _ = pointedClass ((wedgeCod ((wedgeCod i1 i2).comp c) i3).comp c) := by
          rw [assoc_lhs]
      _ = M.mul _ (M.mul _ (pointedClass i1) (pointedClass i2)) (pointedClass i3) := by
          rw [← yoneda_mul, ← yoneda_mul]
      _ = M.mul _ (pointedClass i1) (M.mul _ (pointedClass i2) (pointedClass i3)) :=
          N.mul_assoc _ _ _ _
      _ = M.mul _ (pointedClass i1) (pointedClass ((wedgeInr X (WedgeSum X X)).comp c)) := by
          rw [hinr]
      _ = pointedClass ((wedgeCod i1 ((wedgeInr X (WedgeSum X X)).comp c)).comp c) :=
          yoneda_mul M _ _ _
      _ = pointedClass ((wedgeMap (PointedMap.id X) c).comp c) := by
          rw [assoc_rhs]
  coinv := Quotient.out (s := pointedHomotopicSetoid X X)
    (N.inv X (pointedClass (PointedMap.id X)))
  coinv_left := by
    apply cls_exact
    show pointedClass (((wedgeFold X).comp (wedgeMap _ (PointedMap.id X))).comp
      (ycomul N.toNaturalUnitalMagma)) = _
    rw [fold_left, ← yoneda_mul, cls_out]
    exact N.inv_mul_cancel X _
  coinv_right := by
    apply cls_exact
    show pointedClass (((wedgeFold X).comp (wedgeMap (PointedMap.id X) _)).comp
      (ycomul N.toNaturalUnitalMagma)) = _
    rw [fold_right, ← yoneda_mul, cls_out]
    exact N.mul_inv_cancel X _

theorem part3a (X : PointedSpace) : Nonempty (CoHSpace X) ↔ Nonempty (NaturalUnitalMagma X) :=
  ⟨fun ⟨C⟩ => ⟨magmaOfCoH C⟩, fun ⟨N⟩ => ⟨coHOfMagma N⟩⟩

theorem part3b (X : PointedSpace) :
    Nonempty (HomotopyCoGroup X) ↔ Nonempty (NaturalGroupStructure X) :=
  ⟨fun ⟨G⟩ => ⟨groupOfCoGroup G⟩, fun ⟨N⟩ => ⟨coGroupOfGroup N⟩⟩

-- Loop multiplication

def lmul {Y Z : PointedSpace} (f g : PointedMap Y (LoopSpacePt Z)) :
    PointedMap Y (LoopSpacePt Z) where
  toFun := ⟨fun y => Path.trans (f.toFun y : Path Z.pt Z.pt) (g.toFun y),
    Continuous.path_trans f.toFun.continuous g.toFun.continuous⟩
  map_pt := by
    show Path.trans (f.toFun Y.pt : Path Z.pt Z.pt) (g.toFun Y.pt) = Path.refl Z.pt
    rw [f.map_pt, g.map_pt]
    exact Path.refl_trans_refl

def linv {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedMap Y (LoopSpacePt Z) where
  toFun := ⟨fun y => Path.symm (f.toFun y : Path Z.pt Z.pt),
    Path.continuous_symm.comp f.toFun.continuous⟩
  map_pt := by
    show Path.symm (f.toFun Y.pt : Path Z.pt Z.pt) = Path.refl Z.pt
    rw [f.map_pt]
    rfl

theorem loop_hom {Y Z : PointedSpace} (f g : PointedMap Y (LoopSpacePt Z))
    (F : I × Y.carrier → I → Z.carrier)
    (hc : Continuous fun q : (I × Y.carrier) × I => F q.1 q.2)
    (hs : ∀ q, F q 0 = Z.pt) (he : ∀ q, F q 1 = Z.pt)
    (h0 : ∀ y t, F (0, y) t = loopEval (f.toFun y) t)
    (h1 : ∀ y t, F (1, y) t = loopEval (g.toFun y) t)
    (hpt : ∀ s t, F (s, Y.pt) t = Z.pt) : PointedHomotopic f g := by
  let P : I × Y.carrier → Path Z.pt Z.pt := fun q =>
    { toFun := F q
      continuous_toFun := hc.comp (Continuous.prodMk (continuous_const : Continuous fun _ : I => q)
        continuous_id)
      source' := hs q
      target' := he q }
  exact ph_of f g P (path_cont P hc) (fun y => Path.ext (funext (h0 y)))
    (fun y => Path.ext (funext (h1 y))) (fun s => Path.ext (funext (hpt s)))

def rpAux (ρ : I → I) (q : I × I) : ℝ := (1 - (q.1 : ℝ)) * q.2 + q.1 * ρ q.2

theorem rpAux_mem (ρ : I → I) (q : I × I) : rpAux ρ q ∈ I := by
  have hs0 := unitInterval.nonneg q.1
  have hs1 := unitInterval.le_one q.1
  have ht0 := unitInterval.nonneg q.2
  have ht1 := unitInterval.le_one q.2
  have hr0 := unitInterval.nonneg (ρ q.2)
  have hr1 := unitInterval.le_one (ρ q.2)
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩ <;> unfold rpAux
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) ht0, mul_nonneg hs0 hr0]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1),
      mul_nonneg hs0 (sub_nonneg.2 hr1)]

theorem rp_cont {α : Type} [TopologicalSpace α] (ρ : I → I) (hρ : Continuous ρ) {u v : α → I}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => rpAux ρ (u a, v a) := by
  show Continuous fun a => (1 - (u a : ℝ)) * (v a : ℝ) + (u a : ℝ) * (ρ (v a) : ℝ)
  exact ((continuous_const.sub (continuous_subtype_val.comp hu)).mul
    (continuous_subtype_val.comp hv)).add
    ((continuous_subtype_val.comp hu).mul (continuous_subtype_val.comp (hρ.comp hv)))

theorem reparam_hom {Y Z : PointedSpace} (f g : PointedMap Y (LoopSpacePt Z)) (ρ : I → I)
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (h1 : ρ 1 = 1)
    (hg : ∀ y t, loopEval (g.toFun y) t = loopEval (f.toFun y) (ρ t)) :
    PointedHomotopic f g := by
  refine loop_hom f g
    (fun q t => loopEval (f.toFun q.2) ⟨rpAux ρ (q.1, t), rpAux_mem ρ (q.1, t)⟩)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact cont_loopEval (f.toFun.continuous.comp (continuous_snd.comp continuous_fst))
      ((rp_cont ρ hρ (continuous_fst.comp continuous_fst) continuous_snd).subtype_mk
        (fun a => rpAux_mem ρ _))
  · intro q
    have e : (⟨rpAux ρ (q.1, 0), rpAux_mem ρ (q.1, 0)⟩ : I) = 0 :=
      Subtype.ext (by simp [rpAux, h0])
    show loopEval (f.toFun q.2) ⟨rpAux ρ (q.1, 0), rpAux_mem ρ (q.1, 0)⟩ = Z.pt
    rw [e]
    exact loopEval_zero _
  · intro q
    have e : (⟨rpAux ρ (q.1, 1), rpAux_mem ρ (q.1, 1)⟩ : I) = 1 :=
      Subtype.ext (by simp [rpAux, h1])
    show loopEval (f.toFun q.2) ⟨rpAux ρ (q.1, 1), rpAux_mem ρ (q.1, 1)⟩ = Z.pt
    rw [e]
    exact loopEval_one _
  · intro y t
    have e : (⟨rpAux ρ (0, t), rpAux_mem ρ (0, t)⟩ : I) = t :=
      Subtype.ext (by simp [rpAux])
    show loopEval (f.toFun y) ⟨rpAux ρ (0, t), rpAux_mem ρ (0, t)⟩ = loopEval (f.toFun y) t
    rw [e]
  · intro y t
    have e : (⟨rpAux ρ (1, t), rpAux_mem ρ (1, t)⟩ : I) = ρ t :=
      Subtype.ext (by simp [rpAux])
    show loopEval (f.toFun y) ⟨rpAux ρ (1, t), rpAux_mem ρ (1, t)⟩ = loopEval (g.toFun y) t
    rw [e, hg]
  · intro s t
    show loopEval (f.toFun Y.pt) _ = Z.pt
    rw [f.map_pt]
    rfl

theorem lmul_resp {Y Z : PointedSpace} {f f' g g' : PointedMap Y (LoopSpacePt Z)}
    (hf : PointedHomotopic f f') (hg : PointedHomotopic g g') :
    PointedHomotopic (lmul f g) (lmul f' g') := by
  obtain ⟨H⟩ := hf
  obtain ⟨G⟩ := hg
  refine ph_of _ _ (fun p => Path.trans (H p : Path Z.pt Z.pt) (G p))
    (Continuous.path_trans H.continuous G.continuous) ?_ ?_ ?_
  · intro y
    show Path.trans (H (0, y) : Path Z.pt Z.pt) (G (0, y)) =
      Path.trans (f.toFun y : Path Z.pt Z.pt) (g.toFun y)
    rw [H.apply_zero, G.apply_zero]
  · intro y
    show Path.trans (H (1, y) : Path Z.pt Z.pt) (G (1, y)) =
      Path.trans (f'.toFun y : Path Z.pt Z.pt) (g'.toFun y)
    rw [H.apply_one, G.apply_one]
  · intro t
    show Path.trans (H (t, Y.pt) : Path Z.pt Z.pt) (G (t, Y.pt)) = Path.refl Z.pt
    rw [H.eq_fst t (Set.mem_singleton Y.pt), G.eq_fst t (Set.mem_singleton Y.pt), f.map_pt,
      g.map_pt]
    exact Path.refl_trans_refl

theorem linv_resp {Y Z : PointedSpace} {f g : PointedMap Y (LoopSpacePt Z)}
    (h : PointedHomotopic f g) : PointedHomotopic (linv f) (linv g) := by
  obtain ⟨H⟩ := h
  refine ph_of _ _ (fun p => Path.symm (H p : Path Z.pt Z.pt))
    (Path.continuous_symm.comp H.continuous) ?_ ?_ ?_
  · intro y
    show Path.symm (H (0, y) : Path Z.pt Z.pt) = Path.symm (f.toFun y : Path Z.pt Z.pt)
    rw [H.apply_zero]
  · intro y
    show Path.symm (H (1, y) : Path Z.pt Z.pt) = Path.symm (g.toFun y : Path Z.pt Z.pt)
    rw [H.apply_one]
  · intro t
    show Path.symm (H (t, Y.pt) : Path Z.pt Z.pt) = Path.refl Z.pt
    rw [H.eq_fst t (Set.mem_singleton Y.pt), f.map_pt]
    rfl

theorem linv_linv {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) : linv (linv f) = f :=
  pm_ext fun y => Path.symm_symm (f.toFun y : Path Z.pt Z.pt)

theorem refl_trans_eq {A : Type} [TopologicalSpace A] {a : A} (γ : Path a a) :
    (Path.refl a).trans γ = ((γ.symm).trans (Path.refl a)).symm := by
  rw [Path.trans_symm, Path.symm_symm]
  rfl

theorem lone_mul_eq {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    lmul (PointedMap.const Y (LoopSpacePt Z)) f =
      linv (lmul (linv f) (PointedMap.const Y (LoopSpacePt Z))) :=
  pm_ext fun y => refl_trans_eq (f.toFun y : Path Z.pt Z.pt)

theorem lmul_one {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (lmul f (PointedMap.const Y (LoopSpacePt Z))) f :=
  ph_symm (reparam_hom f _ (fun t => ⟨Path.Homotopy.transReflReparamAux t,
      Path.Homotopy.transReflReparamAux_mem_I t⟩)
    (Path.Homotopy.continuous_transReflReparamAux.subtype_mk
      (fun t => Path.Homotopy.transReflReparamAux_mem_I t))
    (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one)
    (fun y t => congrArg (fun γ : Path Z.pt Z.pt => γ t)
      (Path.Homotopy.trans_refl_reparam (f.toFun y : Path Z.pt Z.pt))))

theorem lmul_assoc' {Y Z : PointedSpace} (f g h : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (lmul (lmul f g) h) (lmul f (lmul g h)) :=
  ph_symm (reparam_hom (lmul f (lmul g h)) (lmul (lmul f g) h)
    (fun t => ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩)
    (Path.Homotopy.continuous_transAssocReparamAux.subtype_mk
      (fun t => Path.Homotopy.transAssocReparamAux_mem_I t))
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
    (fun y t => congrArg (fun γ : Path Z.pt Z.pt => γ t)
      (Path.Homotopy.trans_assoc_reparam (f.toFun y : Path Z.pt Z.pt) (g.toFun y) (h.toFun y))))

theorem lmul_inv {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (lmul f (linv f)) (PointedMap.const Y (LoopSpacePt Z)) := by
  refine ph_symm (loop_hom (PointedMap.const Y (LoopSpacePt Z)) (lmul f (linv f))
    (fun q t => loopEval (f.toFun q.2)
      ⟨Path.Homotopy.reflTransSymmAux (q.1, t), Path.Homotopy.reflTransSymmAux_mem_I (q.1, t)⟩)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · exact cont_loopEval (f.toFun.continuous.comp (continuous_snd.comp continuous_fst))
      ((Path.Homotopy.continuous_reflTransSymmAux.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).subtype_mk
        (fun a => Path.Homotopy.reflTransSymmAux_mem_I _))
  · intro q
    exact Path.Homotopy.source (Path.Homotopy.reflTransSymm (f.toFun q.2 : Path Z.pt Z.pt)) q.1
  · intro q
    exact Path.Homotopy.target (Path.Homotopy.reflTransSymm (f.toFun q.2 : Path Z.pt Z.pt)) q.1
  · intro y t
    exact (Path.Homotopy.reflTransSymm (f.toFun y : Path Z.pt Z.pt)).apply_zero t
  · intro y t
    exact (Path.Homotopy.reflTransSymm (f.toFun y : Path Z.pt Z.pt)).apply_one t
  · intro s t
    show loopEval (f.toFun Y.pt) _ = Z.pt
    rw [f.map_pt]
    rfl

theorem lone_mul {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (lmul (PointedMap.const Y (LoopSpacePt Z)) f) f := by
  rw [lone_mul_eq]
  have h := linv_resp (lmul_one (linv f))
  rw [linv_linv] at h
  exact h

theorem linv_mul {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (lmul (linv f) f) (PointedMap.const Y (LoopSpacePt Z)) := by
  have h := lmul_inv (linv f)
  rw [linv_linv] at h
  exact h

theorem map_trans_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A → B)
    {a : A} {b : B} (γ γ' : Path a a) (δ δ' : Path b b) (hδ : ∀ t, δ t = h (γ t))
    (hδ' : ∀ t, δ' t = h (γ' t)) (t : I) : h ((γ.trans γ') t) = (δ.trans δ') t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact (hδ _).symm
  · exact (hδ' _).symm

theorem lmul_nat {Y Z W : PointedSpace} (h : PointedMap Z W)
    (f g : PointedMap Y (LoopSpacePt Z)) :
    (loopMap h).comp (lmul f g) = lmul ((loopMap h).comp f) ((loopMap h).comp g) := by
  apply pm_ext
  intro y
  exact Path.ext (funext fun t => map_trans_apply h.toFun (f.toFun y) (g.toFun y)
    ((loopMap h).toFun (f.toFun y)) ((loopMap h).toFun (g.toFun y)) (fun _ => rfl)
    (fun _ => rfl) t)

/-- group structure on `[Y, Ω Z]` -/
def cmul {Y Z : PointedSpace} : PointedHomotopyClasses Y (LoopSpacePt Z) →
    PointedHomotopyClasses Y (LoopSpacePt Z) → PointedHomotopyClasses Y (LoopSpacePt Z) :=
  Quotient.lift₂ (fun f g => pointedClass (lmul f g))
    fun _ _ _ _ hf hg => Quotient.sound (lmul_resp hf hg)

def cinv {Y Z : PointedSpace} : PointedHomotopyClasses Y (LoopSpacePt Z) →
    PointedHomotopyClasses Y (LoopSpacePt Z) :=
  Quotient.lift (fun f => pointedClass (linv f)) fun _ _ h => Quotient.sound (linv_resp h)

theorem cmul_one {Y Z : PointedSpace} (a : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    cmul a (constClass Y (LoopSpacePt Z)) = a := by
  obtain ⟨f, rfl⟩ := cls_surj a
  exact cls_sound (lmul_one f)

theorem cone_mul {Y Z : PointedSpace} (a : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    cmul (constClass Y (LoopSpacePt Z)) a = a := by
  obtain ⟨f, rfl⟩ := cls_surj a
  exact cls_sound (lone_mul f)

theorem cmul_assoc {Y Z : PointedSpace} (a b c : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    cmul (cmul a b) c = cmul a (cmul b c) := by
  obtain ⟨f, rfl⟩ := cls_surj a
  obtain ⟨g, rfl⟩ := cls_surj b
  obtain ⟨h, rfl⟩ := cls_surj c
  exact cls_sound (lmul_assoc' f g h)

theorem cinv_mul {Y Z : PointedSpace} (a : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    cmul (cinv a) a = constClass Y (LoopSpacePt Z) := by
  obtain ⟨f, rfl⟩ := cls_surj a
  exact cls_sound (linv_mul f)

theorem cmul_inv {Y Z : PointedSpace} (a : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    cmul a (cinv a) = constClass Y (LoopSpacePt Z) := by
  obtain ⟨f, rfl⟩ := cls_surj a
  exact cls_sound (lmul_inv f)

theorem cmul_nat {Y Z W : PointedSpace} (h : PointedMap Z W)
    (a b : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    postCompClass (loopMap h) (cmul a b) =
      cmul (postCompClass (loopMap h) a) (postCompClass (loopMap h) b) := by
  obtain ⟨f, rfl⟩ := cls_surj a
  obtain ⟨g, rfl⟩ := cls_surj b
  exact congrArg pointedClass (lmul_nat h f g)

-- Naturality of the adjunction bijection

theorem adjTo_post {Y Z W : PointedSpace} (h : PointedMap Z W)
    (f : PointedMap (ReducedSusp Y) Z) :
    suspAdjTo (h.comp f) = (loopMap h).comp (suspAdjTo f) :=
  pm_ext fun _ => Path.ext rfl

theorem adjTo_const {Y Z : PointedSpace} :
    suspAdjTo (PointedMap.const (ReducedSusp Y) Z) = PointedMap.const Y (LoopSpacePt Z) :=
  pm_ext fun _ => Path.ext rfl

theorem adjCls_post {Y Z W : PointedSpace} (h : PointedMap Z W)
    (a : PointedHomotopyClasses (ReducedSusp Y) Z) :
    adjCls (postCompClass h a) = postCompClass (loopMap h) (adjCls a) := by
  obtain ⟨f, rfl⟩ := cls_surj a
  show pointedClass (suspAdjTo (h.comp f)) = pointedClass ((loopMap h).comp (suspAdjTo f))
  rw [adjTo_post]

theorem adjCls_symm_post {Y Z W : PointedSpace} (h : PointedMap Z W)
    (b : PointedHomotopyClasses Y (LoopSpacePt Z)) :
    adjCls.symm (postCompClass (loopMap h) b) = postCompClass h (adjCls.symm b) := by
  apply adjCls.injective
  rw [Equiv.apply_symm_apply, adjCls_post, Equiv.apply_symm_apply]

theorem adjCls_const {Y Z : PointedSpace} :
    adjCls (constClass (ReducedSusp Y) Z) = constClass Y (LoopSpacePt Z) := by
  show pointedClass (suspAdjTo (PointedMap.const (ReducedSusp Y) Z)) =
    pointedClass (PointedMap.const Y (LoopSpacePt Z))
  rw [adjTo_const]

theorem adjCls_symm_const {Y Z : PointedSpace} :
    adjCls.symm (constClass Y (LoopSpacePt Z)) = constClass (ReducedSusp Y) Z := by
  rw [Equiv.symm_apply_eq, adjCls_const]

-- Transport along a homotopy section

def tT {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X) (Z : PointedSpace)
    (a : PointedHomotopyClasses X Z) : PointedHomotopyClasses W (LoopSpacePt Z) :=
  adjCls (preCls ψ a)

def tS {X W : PointedSpace} (φ : PointedMap X (ReducedSusp W)) (Z : PointedSpace)
    (b : PointedHomotopyClasses W (LoopSpacePt Z)) : PointedHomotopyClasses X Z :=
  preCls φ (adjCls.symm b)

theorem tT_const {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X) (Z : PointedSpace) :
    tT ψ Z (constClass X Z) = constClass W (LoopSpacePt Z) := by
  unfold tT
  rw [preCls_const, adjCls_const]

theorem tS_const {X W : PointedSpace} (φ : PointedMap X (ReducedSusp W)) (Z : PointedSpace) :
    tS φ Z (constClass W (LoopSpacePt Z)) = constClass X Z := by
  unfold tS
  rw [adjCls_symm_const, preCls_const]

theorem tS_tT {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X)
    (φ : PointedMap X (ReducedSusp W)) (hψφ : PointedHomotopic (ψ.comp φ) (PointedMap.id X))
    (Z : PointedSpace) (a : PointedHomotopyClasses X Z) : tS φ Z (tT ψ Z a) = a := by
  unfold tS tT
  rw [Equiv.symm_apply_apply, preCls_comp, preCls_of_hom hψφ]

theorem tT_tS {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X)
    (φ : PointedMap X (ReducedSusp W))
    (hφψ : PointedHomotopic (φ.comp ψ) (PointedMap.id (ReducedSusp W)))
    (Z : PointedSpace) (b : PointedHomotopyClasses W (LoopSpacePt Z)) : tT ψ Z (tS φ Z b) = b := by
  unfold tS tT
  rw [preCls_comp, preCls_of_hom hφψ, Equiv.apply_symm_apply]

theorem tT_post {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X) {Z Z' : PointedSpace}
    (h : PointedMap Z Z') (a : PointedHomotopyClasses X Z) :
    tT ψ Z' (postCompClass h a) = postCompClass (loopMap h) (tT ψ Z a) := by
  unfold tT
  rw [preCls_post, adjCls_post]

theorem tS_post {X W : PointedSpace} (φ : PointedMap X (ReducedSusp W)) {Z Z' : PointedSpace}
    (h : PointedMap Z Z') (b : PointedHomotopyClasses W (LoopSpacePt Z)) :
    tS φ Z' (postCompClass (loopMap h) b) = postCompClass h (tS φ Z b) := by
  unfold tS
  rw [adjCls_symm_post, preCls_post]

def tMagma {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X)
    (φ : PointedMap X (ReducedSusp W)) (hψφ : PointedHomotopic (ψ.comp φ) (PointedMap.id X)) :
    NaturalUnitalMagma X where
  mul := fun Z a b => tS φ Z (cmul (tT ψ Z a) (tT ψ Z b))
  one_mul := fun Z a => by
    show tS φ Z (cmul (tT ψ Z (constClass X Z)) (tT ψ Z a)) = a
    rw [tT_const, cone_mul, tS_tT ψ φ hψφ]
  mul_one := fun Z a => by
    show tS φ Z (cmul (tT ψ Z a) (tT ψ Z (constClass X Z))) = a
    rw [tT_const, cmul_one, tS_tT ψ φ hψφ]
  natural := fun {Z Z'} h a b => by
    show postCompClass h (tS φ Z (cmul (tT ψ Z a) (tT ψ Z b))) =
      tS φ Z' (cmul (tT ψ Z' (postCompClass h a)) (tT ψ Z' (postCompClass h b)))
    rw [tT_post, tT_post, ← cmul_nat, tS_post]

def tGroup {X W : PointedSpace} (ψ : PointedMap (ReducedSusp W) X)
    (φ : PointedMap X (ReducedSusp W)) (hψφ : PointedHomotopic (ψ.comp φ) (PointedMap.id X))
    (hφψ : PointedHomotopic (φ.comp ψ) (PointedMap.id (ReducedSusp W))) :
    NaturalGroupStructure X where
  toNaturalUnitalMagma := tMagma ψ φ hψφ
  mul_assoc := fun Z a b c => by
    show tS φ Z (cmul (tT ψ Z (tS φ Z (cmul (tT ψ Z a) (tT ψ Z b)))) (tT ψ Z c)) =
      tS φ Z (cmul (tT ψ Z a) (tT ψ Z (tS φ Z (cmul (tT ψ Z b) (tT ψ Z c)))))
    rw [tT_tS ψ φ hφψ, tT_tS ψ φ hφψ, cmul_assoc]
  inv := fun Z a => tS φ Z (cinv (tT ψ Z a))
  inv_mul_cancel := fun Z a => by
    show tS φ Z (cmul (tT ψ Z (tS φ Z (cinv (tT ψ Z a)))) (tT ψ Z a)) = constClass X Z
    rw [tT_tS ψ φ hφψ, cinv_mul, tS_const]
  mul_inv_cancel := fun Z a => by
    show tS φ Z (cmul (tT ψ Z a) (tT ψ Z (tS φ Z (cinv (tT ψ Z a))))) = constClass X Z
    rw [tT_tS ψ φ hφψ, cmul_inv, tS_const]

theorem part2 (X Y : PointedSpace) (h : Nonempty (PointedHomotopyEquiv X (ReducedSusp Y))) :
    Nonempty (HomotopyCoGroup X) := by
  obtain ⟨e⟩ := h
  exact (part3b X).mpr ⟨tGroup e.invFun e.toFun e.left_inv e.right_inv⟩

theorem part5b (X : PointedSpace)
    (h : ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
      PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X)) :
    Nonempty (CoHSpace X) := by
  obtain ⟨s, hs⟩ := h
  exact (part3a X).mpr ⟨tMagma (suspCounit X) s hs⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_229004.main :=
  ⟨fun _ _ => ⟨Sol.adj_from_to, Sol.adj_to_from, ⟨Sol.adjCls, fun _ => rfl⟩⟩, Sol.part1d,
    Sol.part1e, Sol.part2, fun X => ⟨Sol.part3a X, Sol.part3b X⟩,
    fun _ C => ⟨Sol.part4a C, fun R a b => Sol.part4b C R a b⟩, Sol.part5a, Sol.part5b⟩
