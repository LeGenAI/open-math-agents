import OMAStatements.S_mo_41508

namespace Sol

open OMA.S_mo_41508

-- Generic helpers

theorem cont_ext {X Y : TopSp} (f g : ContMap X Y) (h : f.fn = g.fn) : f = g := by
  cases f with
  | mk f1 c1 =>
    cases g with
    | mk g1 c2 =>
      obtain rfl : f1 = g1 := h
      rfl

theorem prod_eq {α β : Type} (p q : α × β) (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain rfl : a = c := h1
  obtain rfl : b = d := h2
  rfl

theorem sub_eq {α : Type} {P : α → Prop} (p q : { x : α // P x }) (h : p.1 = q.1) : p = q := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  obtain rfl : a = b := h
  rfl

theorem isOpen_congr {T : TopSp} {P Q : T.Carrier → Prop} (h : ∀ t, P t ↔ Q t)
    (hQ : T.IsOpen Q) : T.IsOpen P := by
  have e : P = Q := funext (fun t => propext (h t))
  subst e
  exact hQ

theorem isOpen_empty (T : TopSp) : T.IsOpen (fun _ => False) :=
  isOpen_congr (Q := fun x => ∃ U : T.Carrier → Prop, (fun _ => False) U ∧ U x)
    (fun _ => ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => False.elim h⟩)
    (T.isOpen_sUnion (fun _ => False) (fun _ h => False.elim h))

abbrev boxFam {T W Z : TopSp} (f : ContMap T W) (g : ContMap T Z)
    (V : W.Carrier × Z.Carrier → Prop) (O : T.Carrier → Prop) : Prop :=
  ∃ U U', W.IsOpen U ∧ Z.IsOpen U' ∧ (∀ q : W.Carrier × Z.Carrier, U q.1 → U' q.2 → V q) ∧
    O = (fun s => U (f.fn s) ∧ U' (g.fn s))

theorem pair_isOpen {T W Z : TopSp} (f : ContMap T W) (g : ContMap T Z)
    (V : W.Carrier × Z.Carrier → Prop) (hV : (prodTop W Z).IsOpen V) :
    T.IsOpen (fun t => V (f.fn t, g.fn t)) := by
  refine isOpen_congr (Q := fun t => ∃ O, boxFam f g V O ∧ O t) ?_
    (T.isOpen_sUnion (boxFam f g V) ?_)
  · intro t
    constructor
    · intro ht
      obtain ⟨U, U', hU, hU', h1, h2, hsub⟩ := hV (f.fn t, g.fn t) ht
      exact ⟨fun s => U (f.fn s) ∧ U' (g.fn s), ⟨U, U', hU, hU', hsub, rfl⟩, h1, h2⟩
    · rintro ⟨O, ⟨U, U', _, _, hsub, rfl⟩, h1, h2⟩
      exact hsub (f.fn t, g.fn t) h1 h2
  · rintro O ⟨U, U', hU, hU', _, rfl⟩
    exact T.isOpen_inter _ _ (f.continuous U hU) (g.continuous U' hU')

def pairCont {T W Z : TopSp} (f : ContMap T W) (g : ContMap T Z) : ContMap T (prodTop W Z) where
  fn := fun t => (f.fn t, g.fn t)
  continuous := fun V hV => pair_isOpen f g V hV

def diagCont (S : TopSp) : ContMap S (prodTop S S) := pairCont (idCont S) (idCont S)

def ptCont (S : TopSp) : ContMap S ptTop where
  fn := fun _ => PUnit.unit
  continuous := fun U _ => by
    rcases Classical.em (U PUnit.unit) with hu | hu
    · exact isOpen_congr (Q := fun _ => True) (fun _ => iff_true_intro hu) S.isOpen_univ
    · exact isOpen_congr (Q := fun _ => False) (fun _ => iff_false_intro hu) (isOpen_empty S)

theorem pt_cont_eq {S : TopSp} (f g : ContMap S ptTop) : f = g :=
  cont_ext f g (funext (fun _ => rfl))

-- Pillar 1a, 1b

theorem pillar1a (B : CartCat) (X : B.Obj) (C : CartComonoid B X) :
    C.comul = B.diag X ∧ C.counit = B.termMap X :=
  ⟨B.pair_uniq _ _ _ C.right_counit C.left_counit, B.term_uniq _⟩

theorem pair_comp (B : CartCat) {W Z X Y : B.Obj} (f : B.Hom Z X) (g : B.Hom Z Y)
    (h : B.Hom W Z) : B.comp (B.pair f g) h = B.pair (B.comp f h) (B.comp g h) := by
  apply B.pair_uniq
  · rw [B.comp_assoc, B.fst_pair]
  · rw [B.comp_assoc, B.snd_pair]

def comodOfHom (B : CartCat) (X Y : B.Obj) (a : B.Hom Y X) : CartLeftComod B X Y where
  coact := B.pair a (B.id Y)
  counit_act := B.snd_pair _ _
  coassoc_act := by
    simp only [CartCat.diag, pair_comp, ← B.comp_assoc, B.fst_pair, B.snd_pair, B.id_comp,
      B.comp_id]

theorem comod_ext {B : CartCat} {X Y : B.Obj} (M N : CartLeftComod B X Y)
    (h : M.coact = N.coact) : M = N := by
  cases M with
  | mk c1 a1 b1 =>
    cases N with
    | mk c2 a2 b2 =>
      obtain rfl : c1 = c2 := h
      rfl

theorem pillar1b (B : CartCat) (X Y : B.Obj) :
    ∃ (toBase : CartLeftComod B X Y → B.Hom Y X) (fromBase : B.Hom Y X → CartLeftComod B X Y),
      (∀ M, fromBase (toBase M) = M) ∧ (∀ a, toBase (fromBase a) = a) := by
  refine ⟨fun M => B.comp (B.fst X Y) M.coact, comodOfHom B X Y, ?_, fun a => B.fst_pair _ _⟩
  intro M
  apply comod_ext
  exact (B.pair_uniq _ _ M.coact rfl M.counit_act).symm

-- Pillar 1c

theorem comul_fst (T : TotMonoid) (x : T.space.Carrier) : (T.comul.fn x).1 = x :=
  congrFun (congrArg ContMap.fn T.right_counit) x

theorem comul_snd (T : TotMonoid) (x : T.space.Carrier) : (T.comul.fn x).2 = x :=
  congrFun (congrArg ContMap.fn T.left_counit) x

def tr {ι : Type} (F : ι → AbGrp) {x y : ι} (h : x = y) (a : (F x).Carrier) : (F y).Carrier :=
  h ▸ a

theorem tr_add {ι : Type} (F : ι → AbGrp) {x y : ι} (h : x = y) (a b : (F x).Carrier) :
    tr F h ((F x).add a b) = (F y).add (tr F h a) (tr F h b) := by
  subst h
  rfl

def ringOfTot (T : TotMonoid) (x : T.space.Carrier) : AssocRing where
  toAbGrp := T.fiber x
  one := T.one x
  mul := fun a b =>
    T.mul x (tr T.fiber (comul_fst T x).symm a) (tr T.fiber (comul_snd T x).symm b)
  mul_assoc := fun a b c => T.mul_assoc x a b c (comul_fst T x).symm (comul_snd T x).symm
  one_mul := fun a => T.one_mul x a (comul_fst T x).symm (comul_snd T x).symm
  mul_one := fun a => T.mul_one x a (comul_fst T x).symm (comul_snd T x).symm
  mul_add := fun a b c =>
    (congrArg (T.mul x (tr T.fiber (comul_fst T x).symm a))
      (tr_add T.fiber (comul_snd T x).symm b c)).trans (T.mul_add x _ _ _)
  add_mul := fun a b c =>
    (congrArg (fun z => T.mul x z (tr T.fiber (comul_snd T x).symm c))
      (tr_add T.fiber (comul_fst T x).symm a b)).trans (T.add_mul x _ _ _)

def toRinged (T : TotMonoid) : RingedTopSp := ⟨T.space, ringOfTot T⟩

def totOfRinged (R : RingedTopSp) : TotMonoid where
  space := R.space
  fiber := fun x => (R.ring x).toAbGrp
  comul := diagCont R.space
  counit := ptCont R.space
  left_counit := rfl
  right_counit := rfl
  mul := fun x a b => (R.ring x).mul a b
  one := fun x => (R.ring x).one
  mul_assoc := fun x a b c _ _ => (R.ring x).mul_assoc a b c
  one_mul := fun x a _ _ => (R.ring x).one_mul a
  mul_one := fun x a _ _ => (R.ring x).mul_one a
  mul_add := fun x a b c => (R.ring x).mul_add a b c
  add_mul := fun x a b c => (R.ring x).add_mul a b c

theorem ringed_round (R : RingedTopSp) : toRinged (totOfRinged R) = R := by
  cases R
  rfl

theorem comul_eq_diag {S : TopSp} (c : ContMap S (prodTop S S))
    (h1 : compCont (sndTop S S) c = idCont S) (h2 : compCont (fstTop S S) c = idCont S) :
    c = diagCont S :=
  cont_ext _ _ (funext (fun x => prod_eq _ _ (congrFun (congrArg ContMap.fn h2) x)
    (congrFun (congrArg ContMap.fn h1) x)))

theorem tot_round (T : TotMonoid) : totOfRinged (toRinged T) = T := by
  obtain ⟨space, fiber, comul, counit, lc, rc, mul, one, h1, h2, h3, h4, h5⟩ := T
  obtain rfl := comul_eq_diag comul lc rc
  obtain rfl := pt_cont_eq counit (ptCont space)
  rfl

-- Pillar 1d

theorem coact_snd {R : RingedTopSp} (T : TotLeftMod R) (y : T.space.Carrier) :
    (T.coact.fn y).2 = y :=
  congrFun (congrArg ContMap.fn T.counit_act) y

def modOfTot {R : RingedTopSp} (T : TotLeftMod R) (y : T.space.Carrier) :
    LeftMod (R.ring ((compCont (fstTop R.space T.space) T.coact).fn y)) where
  toAbGrp := T.fiber y
  smul := fun r m => T.act y r (tr T.fiber (coact_snd T y).symm m)
  one_smul := fun m => T.one_act y m (coact_snd T y).symm
  mul_smul := fun r s m => T.mul_act y r s m (coact_snd T y).symm
  smul_add := fun r m n =>
    (congrArg (T.act y r) (tr_add T.fiber (coact_snd T y).symm m n)).trans (T.act_add y r _ _)
  add_smul := fun r s m => T.add_act y r s _

def toVar {R : RingedTopSp} (T : TotLeftMod R) : VarMod R :=
  ⟨T.space, compCont (fstTop R.space T.space) T.coact, modOfTot T⟩

def totOfVar {R : RingedTopSp} (M : VarMod R) : TotLeftMod R where
  space := M.space
  fiber := fun y => (M.mod y).toAbGrp
  coact := pairCont M.baseMap (idCont M.space)
  counit_act := rfl
  act := fun y r m => (M.mod y).smul r m
  one_act := fun y m _ => (M.mod y).one_smul m
  mul_act := fun y r s m _ => (M.mod y).mul_smul r s m
  act_add := fun y r m n => (M.mod y).smul_add r m n
  add_act := fun y r s m => (M.mod y).add_smul r s m

theorem var_round {R : RingedTopSp} (M : VarMod R) : toVar (totOfVar M) = M := by
  cases M
  rfl

theorem coact_eq {R : RingedTopSp} {S : TopSp} (c : ContMap S (prodTop R.space S))
    (h : compCont (sndTop R.space S) c = idCont S) :
    c = pairCont (compCont (fstTop R.space S) c) (idCont S) :=
  cont_ext _ _ (funext (fun y => prod_eq _ _ rfl (congrFun (congrArg ContMap.fn h) y)))

theorem tlm_round {R : RingedTopSp} (T : TotLeftMod R) : totOfVar (toVar T) = T := by
  obtain ⟨space, fiber, coact, hc, act, h1, h2, h3, h4⟩ := T
  have hex : ∃ b : ContMap space R.space, coact = pairCont b (idCont space) :=
    ⟨_, coact_eq coact hc⟩
  obtain ⟨b, rfl⟩ := hex
  rfl

-- Module helpers

theorem g_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a :=
  (G.add_comm a G.zero).trans (G.zero_add a)

theorem g_neg_add (G : AbGrp) (a : G.Carrier) : G.add (G.neg a) a = G.zero :=
  (G.add_comm (G.neg a) a).trans (G.add_neg a)

theorem g_cancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c :=
  calc b = G.add (G.add (G.neg a) a) b := by rw [g_neg_add, G.zero_add]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (G.add_assoc _ _ _).symm
    _ = c := by rw [g_neg_add, G.zero_add]

theorem g_eq_zero_of_add_self (G : AbGrp) {x : G.Carrier} (h : G.add x x = x) : x = G.zero :=
  g_cancel G (h.trans (g_add_zero G x).symm)

theorem g_neg_eq (G : AbGrp) {a b : G.Carrier} (h : G.add a b = G.zero) : G.neg a = b :=
  g_cancel G ((G.add_neg a).trans h.symm)

theorem g_neg_add_distrib (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply g_neg_eq
  rw [G.add_assoc a b, G.add_comm (G.neg a) (G.neg b), ← G.add_assoc b (G.neg b) (G.neg a),
    G.add_neg b, G.zero_add, G.add_neg a]

theorem g_add4 (G : AbGrp) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc a b, G.add_assoc a c, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d]

theorem m_smul_zero {R : AssocRing} (M : LeftMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero :=
  g_eq_zero_of_add_self M.toAbGrp ((M.smul_add r M.zero M.zero).symm.trans
    (congrArg (M.smul r) (M.zero_add M.zero)))

theorem m_smul_neg {R : AssocRing} (M : LeftMod R) (r : R.Carrier) (m : M.Carrier) :
    M.smul r (M.neg m) = M.neg (M.smul r m) :=
  (g_neg_eq M.toAbGrp ((M.smul_add r m (M.neg m)).symm.trans
    ((congrArg (M.smul r) (M.add_neg m)).trans (m_smul_zero M r)))).symm

theorem h_map_zero {R : AssocRing} {M N : LeftMod R} (f : LeftModHom M N) :
    f.fn M.zero = N.zero :=
  g_eq_zero_of_add_self N.toAbGrp ((f.map_add M.zero M.zero).symm.trans
    (congrArg f.fn (M.zero_add M.zero)))

theorem lm_ext {R : AssocRing} {M N : LeftMod R} (f g : LeftModHom M N) (h : f.fn = g.fn) :
    f = g := by
  cases f with
  | mk f1 a1 b1 =>
    cases g with
    | mk g1 a2 b2 =>
      obtain rfl : f1 = g1 := h
      rfl

def lmId {R : AssocRing} (M : LeftMod R) : LeftModHom M M where
  fn := fun m => m
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def lmComp {R : AssocRing} {M N P : LeftMod R} (g : LeftModHom N P) (f : LeftModHom M N) :
    LeftModHom M P where
  fn := fun m => g.fn (f.fn m)
  map_add := fun a b => (congrArg g.fn (f.map_add a b)).trans (g.map_add _ _)
  map_smul := fun r m => (congrArg g.fn (f.map_smul r m)).trans (g.map_smul _ _)

def lmZero {R : AssocRing} (M N : LeftMod R) : LeftModHom M N where
  fn := fun _ => N.zero
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun r _ => (m_smul_zero N r).symm

def lmAdd {R : AssocRing} {M N : LeftMod R} (f g : LeftModHom M N) : LeftModHom M N where
  fn := fun m => N.add (f.fn m) (g.fn m)
  map_add := fun a b => by
    show N.add (f.fn (M.add a b)) (g.fn (M.add a b)) =
      N.add (N.add (f.fn a) (g.fn a)) (N.add (f.fn b) (g.fn b))
    rw [f.map_add, g.map_add]
    exact g_add4 N.toAbGrp _ _ _ _
  map_smul := fun r m => by
    show N.add (f.fn (M.smul r m)) (g.fn (M.smul r m)) = N.smul r (N.add (f.fn m) (g.fn m))
    rw [f.map_smul, g.map_smul, N.smul_add]

def lmNeg {R : AssocRing} {M N : LeftMod R} (f : LeftModHom M N) : LeftModHom M N where
  fn := fun m => N.neg (f.fn m)
  map_add := fun a b => by
    show N.neg (f.fn (M.add a b)) = N.add (N.neg (f.fn a)) (N.neg (f.fn b))
    rw [f.map_add]
    exact g_neg_add_distrib N.toAbGrp _ _
  map_smul := fun r m => by
    show N.neg (f.fn (M.smul r m)) = N.smul r (N.neg (f.fn m))
    rw [f.map_smul, m_smul_neg]

def zeroMod (R : AssocRing) : LeftMod R where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  smul := fun _ _ => ()
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

-- Pillar 2

theorem pillar2a (R : RingedTopSp) (C : CatOn (VarMod R) VarModHom) (M N : VarMod R)
    (h : ¬ ∃ f : ContMap M.space N.space, compCont N.baseMap f = M.baseMap) :
    (VarModHom M N → False) ∧ (PreadditiveCat C → False) :=
  ⟨fun f => h ⟨f.map, f.overBase⟩, fun P => h ⟨(P.zero M N).map, (P.zero M N).overBase⟩⟩

def ptId (M : VarMod ptIntRingedSp) : VarModHom M M where
  map := idCont M.space
  overBase := rfl
  fiberHom := fun y => lmId (M.mod y)

def ptComp {M N P : VarMod ptIntRingedSp} (g : VarModHom N P) (f : VarModHom M N) :
    VarModHom M P where
  map := compCont g.map f.map
  overBase := pt_cont_eq _ _
  fiberHom := fun y => lmComp (g.fiberHom (f.map.fn y)) (f.fiberHom y)

def ptCat : CatOn (VarMod ptIntRingedSp) VarModHom where
  id := ptId
  comp := ptComp
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def emptySp : TopSp where
  Carrier := Empty
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

def ptObj : VarMod ptIntRingedSp := ⟨ptTop, ptCont ptTop, fun _ => zeroMod _⟩

def emptyObj : VarMod ptIntRingedSp := ⟨emptySp, ptCont emptySp, fun _ => zeroMod _⟩

theorem no_hom_pt_empty : VarModHom ptObj emptyObj → False :=
  fun f => Empty.elim (f.map.fn PUnit.unit)

theorem pillar2b : ∃ (C : CatOn (VarMod ptIntRingedSp) VarModHom),
    (∃ M N : VarMod ptIntRingedSp, (VarModHom M N → False)) ∧
    (PreadditiveCat C → False) ∧
    (¬ ∃ Z : VarMod ptIntRingedSp, IsZeroObj C Z) := by
  refine ⟨ptCat, ⟨ptObj, emptyObj, no_hom_pt_empty⟩, fun P => no_hom_pt_empty (P.zero _ _), ?_⟩
  rintro ⟨Z, hinit, hterm⟩
  obtain ⟨f, _⟩ := hterm ptObj
  obtain ⟨g, _⟩ := hinit emptyObj
  exact Empty.elim (g.map.fn (f.map.fn PUnit.unit))

-- Pillar 3

def fiberCat (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    CatOn (FiberModObj R a) FiberModHom where
  id := fun M => ⟨fun y => lmId (M.mod y)⟩
  comp := fun g f => ⟨fun y => lmComp (g.fiberHom y) (f.fiberHom y)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

theorem fm_ext {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space} {M N : FiberModObj R a}
    (f g : FiberModHom M N) (h : ∀ y m, (f.fiberHom y).fn m = (g.fiberHom y).fn m) :
    f = g := by
  cases f with
  | mk f1 =>
    cases g with
    | mk g1 =>
      have e : f1 = g1 := funext (fun y => lm_ext _ _ (funext (h y)))
      subst e
      rfl

def fiberPre (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    PreadditiveCat (fiberCat R a) where
  zero := fun X Z => ⟨fun y => lmZero (X.mod y) (Z.mod y)⟩
  add := fun f g => ⟨fun y => lmAdd (f.fiberHom y) (g.fiberHom y)⟩
  neg := fun f => ⟨fun y => lmNeg (f.fiberHom y)⟩
  add_assoc := by
    intro X Z f g h
    apply fm_ext
    intro y m
    exact (Z.mod y).add_assoc _ _ _
  add_comm := by
    intro X Z f g
    apply fm_ext
    intro y m
    exact (Z.mod y).add_comm _ _
  zero_add := by
    intro X Z f
    apply fm_ext
    intro y m
    exact (Z.mod y).zero_add _
  add_neg := by
    intro X Z f
    apply fm_ext
    intro y m
    exact (Z.mod y).add_neg _
  comp_zero := by
    intro X Z W g
    apply fm_ext
    intro y m
    exact h_map_zero (g.fiberHom y)
  zero_comp := by
    intro X Z W f
    apply fm_ext
    intro y m
    rfl
  comp_add := by
    intro X Z W g f1 f2
    apply fm_ext
    intro y m
    exact (g.fiberHom y).map_add _ _
  add_comp := by
    intro X Z W g1 g2 f
    apply fm_ext
    intro y m
    rfl

def zeroObj (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) : FiberModObj R a :=
  ⟨fun y => zeroMod (R.ring (a.fn y))⟩

theorem pillar3 (R : RingedTopSp) (Y : TopSp) (a : ContMap Y R.space) :
    ∃ (C : CatOn (FiberModObj R a) FiberModHom),
      Nonempty (PreadditiveCat C) ∧ ∃ Z : FiberModObj R a, IsZeroObj C Z := by
  refine ⟨fiberCat R a, ⟨fiberPre R a⟩, zeroObj R a, And.intro ?_ ?_⟩
  · intro X
    refine ⟨⟨fun y => lmZero _ _⟩, fun g => ?_⟩
    apply fm_ext
    intro y m
    exact h_map_zero (g.fiberHom y)
  · intro X
    refine ⟨⟨fun y => lmZero _ _⟩, fun g => ?_⟩
    apply fm_ext
    intro y m
    rfl

-- Pillar 4

def ptElem (S : TopSp) (h : S = ptTop) : S.Carrier := by
  subst h
  exact PUnit.unit

def toRingPt (R : { R : RingedTopSp // R.space = ptTop }) : AssocRing :=
  R.1.ring (ptElem R.1.space R.2)

def fromRingPt (A : AssocRing) : { R : RingedTopSp // R.space = ptTop } :=
  ⟨⟨ptTop, fun _ => A⟩, rfl⟩

theorem pillar4a : ∃ (toRing : { R : RingedTopSp // R.space = ptTop } → AssocRing)
    (fromRing : AssocRing → { R : RingedTopSp // R.space = ptTop }),
    (∀ R, fromRing (toRing R) = R) ∧ (∀ A, toRing (fromRing A) = A) := by
  refine ⟨toRingPt, fromRingPt, ?_, fun _ => rfl⟩
  rintro ⟨⟨space, ring⟩, h⟩
  obtain rfl : space = ptTop := h
  rfl

theorem pillar4b (A B : AssocRing) :
    ∃ (toBimod : { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop } →
        ClassicalBimodule A B)
      (fromBimod : ClassicalBimodule A B →
        { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop }),
      (∀ M, fromBimod (toBimod M) = M) ∧ (∀ N, toBimod (fromBimod N) = N) := by
  refine ⟨fun M => M.1.bimod (ptElem M.1.space M.2),
    fun N => ⟨⟨ptTop, idCont ptTop, idCont ptTop, fun _ => N⟩, rfl⟩, ?_, fun _ => rfl⟩
  rintro ⟨⟨space, tL, tR, bm⟩, h⟩
  obtain rfl : space = ptTop := h
  obtain rfl : tL = idCont ptTop := pt_cont_eq _ _
  obtain rfl : tR = idCont ptTop := pt_cont_eq _ _
  rfl

def fpLift {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X) (g1 : ContMap T W)
    (g2 : ContMap T Z) (h : compCont a g1 = compCont pX g2) :
    ContMap T (fiberProdTop a pX) where
  fn := fun t => Subtype.mk (g1.fn t, g2.fn t) (congrFun (congrArg ContMap.fn h) t)
  continuous := fun U hU => by
    obtain ⟨V, hV, hUV⟩ := hU
    exact isOpen_congr (Q := fun t => V (g1.fn t, g2.fn t)) (fun t => hUV _)
      (pair_isOpen g1 g2 V hV)

theorem pillar4c {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X)
    (g1 : ContMap T W) (g2 : ContMap T Z) (hc : compCont a g1 = compCont pX g2) :
    ∃ h : ContMap T (fiberProdTop a pX),
      compCont (fiberProdFst a pX) h = g1 ∧
      compCont (fiberProdSnd a pX) h = g2 ∧
      ∀ h' : ContMap T (fiberProdTop a pX),
        compCont (fiberProdFst a pX) h' = g1 →
        compCont (fiberProdSnd a pX) h' = g2 → h' = h := by
  refine ⟨fpLift a pX g1 g2 hc, rfl, rfl, ?_⟩
  intro h' e1 e2
  apply cont_ext
  funext t
  apply sub_eq
  exact prod_eq _ _ (congrFun (congrArg ContMap.fn e1) t) (congrFun (congrArg ContMap.fn e2) t)

def fromPtCont : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop)) where
  fn := fun _ => Subtype.mk (PUnit.unit, PUnit.unit) rfl
  continuous := fun _ _ => trivial

theorem pillar4d : ∃ (toPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop)
    (fromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop))),
    compCont fromPt toPt = idCont (fiberProdTop (idCont ptTop) (idCont ptTop)) ∧
    compCont toPt fromPt = idCont ptTop :=
  ⟨ptCont _, fromPtCont, cont_ext _ _ (funext (fun _ => sub_eq _ _ rfl)), pt_cont_eq _ _⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_41508.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun B X C => Sol.pillar1a B X C
  · exact fun B X Y => Sol.pillar1b B X Y
  · exact ⟨Sol.toRinged, Sol.totOfRinged, Sol.tot_round, Sol.ringed_round⟩
  · exact fun R => ⟨Sol.toVar, Sol.totOfVar, Sol.tlm_round, Sol.var_round⟩
  · exact fun R C M N h => Sol.pillar2a R C M N h
  · exact Sol.pillar2b
  · exact fun R Y a => Sol.pillar3 R Y a
  · exact Sol.pillar4a
  · exact fun A B => Sol.pillar4b A B
  · exact fun a pX g1 g2 hc => Sol.pillar4c a pX g1 g2 hc
  · exact Sol.pillar4d
