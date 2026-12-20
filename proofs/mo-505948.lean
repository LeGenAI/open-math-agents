import OMAStatements.S_mo_505948

open OMA.S_mo_505948

namespace Sol

theorem ag_add_zero (G : AbGroup) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm]
  exact G.zero_add a

theorem ag_add_neg (G : AbGroup) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]
  exact G.add_left_neg a

theorem ag_add_left_comm (G : AbGroup) (a b c : G.carrier) :
    G.add a (G.add b c) = G.add b (G.add a c) := by
  rw [← G.add_assoc, G.add_comm a b, G.add_assoc]

theorem ag_hom_zero (G H : AbGroup) (g : AbHom G H) : g.toFun G.zero = H.zero := by
  have h1 : H.add (H.neg (g.toFun G.zero)) (g.toFun G.zero) =
      H.add (H.neg (g.toFun G.zero)) (H.add (g.toFun G.zero) (g.toFun G.zero)) := by
    have h2 : g.toFun G.zero = H.add (g.toFun G.zero) (g.toFun G.zero) := by
      rw [← g.map_add, G.zero_add]
    exact congrArg (H.add (H.neg (g.toFun G.zero))) h2
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
  exact h1.symm

theorem ag_hom_neg (G H : AbGroup) (g : AbHom G H) (a : G.carrier) :
    g.toFun (G.neg a) = H.neg (g.toFun a) := by
  have hsum : H.add (g.toFun (G.neg a)) (g.toFun a) = H.zero := by
    rw [← g.map_add, G.add_left_neg, ag_hom_zero G H g]
  have h1 := congrArg (fun z => H.add z (H.neg (g.toFun a))) hsum
  rw [H.add_assoc, H.add_comm (g.toFun a), H.add_left_neg,
      H.add_comm _ H.zero, H.zero_add, H.zero_add] at h1
  exact h1

theorem ag_neg_add (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
        G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_comm a G.zero,
        G.zero_add, G.add_left_neg]
  have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
  rw [G.add_assoc, G.add_comm (G.add a b), G.add_left_neg,
      G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
  exact h2.symm

theorem ag_sub_add_cancel (G : AbGroup) (a b : G.carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.add_left_neg, ag_add_zero]

theorem ag_add_sub_cancel (G : AbGroup) (a b : G.carrier) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, ag_add_neg, ag_add_zero]

theorem ag_hom_self_sub (G H : AbGroup) (g : AbHom G H) (a : G.carrier) :
    g.toFun (G.add a (G.neg a)) = H.zero := by
  rw [ag_add_neg, ag_hom_zero]

theorem ag_eq_of_sub (G : AbGroup) (a b : G.carrier) (h : G.add a (G.neg b) = G.zero) :
    a = b := by
  rw [← ag_sub_add_cancel G a b, h, G.zero_add]

theorem key2 (G H : AbGroup) (g : AbHom G H) (x m : G.carrier) (w e : H.carrier) :
    H.add (H.add (g.toFun x) w) (H.neg e) =
      H.add (g.toFun (G.add x (G.neg m))) (H.add (H.add (g.toFun m) w) (H.neg e)) := by
  rw [g.map_add, ag_hom_neg G H g m, H.add_assoc (g.toFun x) (H.neg (g.toFun m)),
    ← H.add_assoc (H.neg (g.toFun m)) (H.add (g.toFun m) w) (H.neg e),
    ← H.add_assoc (H.neg (g.toFun m)) (g.toFun m) w, H.add_left_neg, H.zero_add,
    H.add_assoc (g.toFun x) w (H.neg e)]

theorem key3 (G H : AbGroup) (g : AbHom G H) (x m : G.carrier) (w : H.carrier) :
    H.add (H.add (g.toFun x) w) (H.neg (H.add (g.toFun m) w)) =
      g.toFun (G.add x (G.neg m)) := by
  rw [g.map_add, ag_hom_neg G H g m, ag_neg_add H (g.toFun m) w,
    H.add_assoc (g.toFun x) w, ag_add_left_comm H w (H.neg (g.toFun m)) (H.neg w),
    ag_add_neg H w, ag_add_zero H]

theorem liftExt {A B : Chain2} {j : ChainMap2 A B} {ν : B.deg0.carrier}
    (x y : LiftCocycle j ν) : x.xi = y.xi → x.h = y.h → x = y := by
  cases x with
  | mk xi1 hh1 c1 =>
    cases y with
    | mk xi2 hh2 c2 =>
      intro h1 h2
      change xi1 = xi2 at h1
      change hh1 = hh2 at h2
      subst h1
      subst h2
      rfl

theorem fibExt {A B : Chain2} {j : ChainMap2 A B}
    (x y : FibCocycle j) : x.alpha = y.alpha → x.h = y.h → x = y := by
  cases x with
  | mk a1 hh1 c1 =>
    cases y with
    | mk a2 hh2 c2 =>
      intro h1 h2
      change a1 = a2 at h1
      change hh1 = hh2 at h2
      subst h1
      subst h2
      rfl

theorem psi_phi {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier)
    (β : LiftCocycle j ν) (η : HoLift j ν) : normalPsi j ν β (normalPhi j ν β η) = η := by
  induction η using Quot.ind with
  | _ x =>
    show Quot.mk (LiftRel j ν) (shiftCocycle β (diffCocycle β x)) = Quot.mk (LiftRel j ν) x
    apply congrArg (Quot.mk (LiftRel j ν))
    apply liftExt
    · exact ag_sub_add_cancel A.deg0 x.xi β.xi
    · exact ag_sub_add_cancel B.deg1 x.h β.h

theorem phi_psi {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier)
    (β : LiftCocycle j ν) (y : HoFib j) : normalPhi j ν β (normalPsi j ν β y) = y := by
  induction y using Quot.ind with
  | _ c =>
    show Quot.mk (FibRel j) (diffCocycle β (shiftCocycle β c)) = Quot.mk (FibRel j) c
    apply congrArg (Quot.mk (FibRel j))
    apply fibExt
    · exact ag_add_sub_cancel A.deg0 c.alpha β.xi
    · exact ag_add_sub_cancel B.deg1 c.h β.h

theorem fibAdd_zero {A B : Chain2} (j : ChainMap2 A B) (y : HoFib j) :
    fibAdd j y (fibZero j) = y := by
  induction y using Quot.ind with
  | _ c =>
    show Quot.mk (FibRel j) (fibAddCocycle c (fibZeroCocycle j)) = Quot.mk (FibRel j) c
    apply congrArg (Quot.mk (FibRel j))
    apply fibExt
    · exact ag_add_zero A.deg0 c.alpha
    · exact ag_add_zero B.deg1 c.h

theorem law {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
    (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
    (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
    (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE) (η : HoLift jM νM) :
    normalPhi jE νE βE (pullbackLift f νM νE v η) =
      fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE) := by
  induction η using Quot.ind with
  | _ x =>
    show Quot.mk (FibRel jE) (diffCocycle βE (pullbackLiftCocycle f νM νE v x)) =
      Quot.mk (FibRel jE) (fibAddCocycle (pullbackFibCocycle f (diffCocycle βM x))
        (diffCocycle βE (pullbackLiftCocycle f νM νE v βM)))
    apply congrArg (Quot.mk (FibRel jE))
    apply fibExt
    · exact key2 AM.deg0 AE.deg0 f.fA.f0 x.xi βM.xi v.xi βE.xi
    · exact key2 BM.deg1 BE.deg1 f.fB.f1 x.h βM.h v.h βE.h

theorem crit {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
    (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
    (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
    (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE) :
    (∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          pullbackFib f (normalPhi jM νM βM η)) ↔
      defect f νM νE v βM βE = fibZero jE := by
  constructor
  · intro hall
    have h1 := hall (Quot.mk (LiftRel jM νM) βM)
    show normalPhi jE νE βE (pullbackLift f νM νE v (Quot.mk (LiftRel jM νM) βM)) = fibZero jE
    rw [h1]
    show Quot.mk (FibRel jE) (pullbackFibCocycle f (diffCocycle βM βM)) =
      Quot.mk (FibRel jE) (fibZeroCocycle jE)
    apply congrArg (Quot.mk (FibRel jE))
    apply fibExt
    · exact ag_hom_self_sub AM.deg0 AE.deg0 f.fA.f0 βM.xi
    · exact ag_hom_self_sub BM.deg1 BE.deg1 f.fB.f1 βM.h
  · intro hD η
    rw [law jM jE f νM νE v βM βE η, hD]
    exact fibAdd_zero jE _

theorem sphere {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
    (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
    (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
    (βM : LiftCocycle jM νM) (η : HoLift jM νM) :
    normalPhi jE νE (pullbackLiftCocycle f νM νE v βM) (pullbackLift f νM νE v η) =
      pullbackFib f (normalPhi jM νM βM η) := by
  induction η using Quot.ind with
  | _ x =>
    show Quot.mk (FibRel jE) (diffCocycle (pullbackLiftCocycle f νM νE v βM)
        (pullbackLiftCocycle f νM νE v x)) =
      Quot.mk (FibRel jE) (pullbackFibCocycle f (diffCocycle βM x))
    apply congrArg (Quot.mk (FibRel jE))
    apply fibExt
    · exact key3 AM.deg0 AE.deg0 f.fA.f0 x.xi βM.xi v.xi
    · exact key3 BM.deg1 BE.deg1 f.fB.f1 x.h βM.h v.h

def intG : AbGroup where
  carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => by
    show a + b + c = a + (b + c)
    omega
  zero_add := fun a => by
    show 0 + a = a
    omega
  add_comm := fun a b => by
    show a + b = b + a
    omega
  add_left_neg := fun a => by
    show -a + a = 0
    omega

def unitG : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun a => by
    cases a
    rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl

def zeroHom (G H : AbGroup) : AbHom G H where
  toFun := fun _ => H.zero
  map_add := fun _ _ => (H.zero_add H.zero).symm

def idHom (G : AbGroup) : AbHom G G where
  toFun := fun a => a
  map_add := fun _ _ => rfl

def CZ : Chain2 where
  deg0 := intG
  deg1 := unitG
  d := zeroHom unitG intG

def CT : Chain2 where
  deg0 := unitG
  deg1 := unitG
  d := zeroHom unitG unitG

def jCT : ChainMap2 CZ CT where
  f0 := zeroHom intG unitG
  f1 := idHom unitG
  comm := fun _ => rfl

def jZ : ChainMap2 CZ CZ where
  f0 := zeroHom intG intG
  f1 := idHom unitG
  comm := fun _ => rfl

def idChain (X : Chain2) : ChainMap2 X X where
  f0 := idHom X.deg0
  f1 := idHom X.deg1
  comm := fun _ => rfl

def fId : PullbackMap jCT jCT where
  fA := idChain CZ
  fB := idChain CT
  comm0 := fun _ => rfl
  comm1 := fun _ => rfl

def lc (ν : CT.deg0.carrier) (n : Int) : LiftCocycle jCT ν where
  xi := n
  h := ()
  cond := rfl

def fc (n : Int) : FibCocycle jZ where
  alpha := n
  h := ()
  cond := rfl

def liftInv {B : Chain2} (j : ChainMap2 CZ B) (ν : B.deg0.carrier) : HoLift j ν → Int :=
  Quot.lift (fun x => x.xi) (fun x1 x2 h => by
    obtain ⟨u, hu, -⟩ := h
    exact ag_eq_of_sub CZ.deg0 x1.xi x2.xi hu.symm)

def fibInv {B : Chain2} (j : ChainMap2 CZ B) : HoFib j → Int :=
  Quot.lift (fun c => c.alpha) (fun c1 c2 h => by
    obtain ⟨u, hu, -⟩ := h
    exact ag_eq_of_sub CZ.deg0 c1.alpha c2.alpha hu.symm)

end Sol

open Sol

theorem OMA.solution : type_of% @OMA.S_mo_505948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B j ν β
    exact ⟨psi_phi j ν β, phi_psi j ν β⟩
  · intro AM BM AE BE jM jE f νM νE v βM βE
    exact ⟨law jM jE f νM νE v βM βE, crit jM jE f νM νE v βM βE⟩
  · intro AM BM AE BE jM jE f νM νE v βM η
    exact sphere jM jE f νM νE v βM η
  · refine ⟨CZ, CT, CZ, CT, jCT, jCT, fId, (), (), lc _ 0, lc () 0,
      pullbackLiftCocycle fId () () (lc _ 0) (lc () 0),
      Quot.mk _ (lc () 0), Quot.mk _ (lc () 1), ?_, ?_, ?_⟩
    · intro h
      have h2 := congrArg (liftInv jCT ()) h
      have h3 : (0 : Int) = 1 := h2
      omega
    · intro h
      have h2 := congrArg (liftInv jCT ()) h
      have h3 : (0 : Int) + 0 = 1 + 0 := h2
      omega
    · exact fun η => sphere jCT jCT fId () () (lc _ 0) (lc () 0) η
  · refine ⟨CZ, CT, CZ, CT, jCT, jCT, fId, (), (), lc _ 1, lc () 0, lc () 0, ?_, ?_⟩
    · intro h
      have h2 := congrArg (fibInv jCT) h
      have h3 : (0 : Int) + 1 + -0 = 0 := h2
      omega
    · intro η
      induction η using Quot.ind with
      | _ x =>
        intro h
        have h2 := congrArg (fibInv jCT) h
        have key : ∀ n : Int, n + 1 + -0 = n + -0 → False := by
          intro n hn
          omega
        exact key x.xi h2
  · refine ⟨CZ, CZ, jZ, (1 : Int), Quot.mk _ (fc 0), Quot.mk _ (fc 1), ?_, ?_⟩
    · intro h
      have h2 := congrArg (fibInv jZ) h
      have h3 : (0 : Int) = 1 := h2
      omega
    · intro η
      induction η using Quot.ind with
      | _ x =>
        have key : (0 : Int) = 0 + -1 → False := by
          intro hn
          omega
        exact key x.cond
