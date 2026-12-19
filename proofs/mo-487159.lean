import OMAStatements.S_mo_487159
import Mathlib


noncomputable section

namespace Sol

open OMA.S_mo_487159

section Gen

variable {k : Type} [Field k]

/-! Algebra inside a `VecSpace` -/

theorem vs_idem (V : VecSpace k) (a : V.carrier) (h : V.add a a = a) : a = V.zero :=
  calc a = V.add V.zero a := (V.zero_add a).symm
    _ = V.add (V.add (V.neg a) a) a := by rw [V.neg_add_cancel]
    _ = V.add (V.neg a) (V.add a a) := V.add_assoc _ _ _
    _ = V.add (V.neg a) a := by rw [h]
    _ = V.zero := V.neg_add_cancel a

theorem vs_add_neg (V : VecSpace k) (a : V.carrier) : V.add a (V.neg a) = V.zero := by
  rw [V.add_comm]; exact V.neg_add_cancel a

theorem vs_neg_unique (V : VecSpace k) (a b : V.carrier) (h : V.add b a = V.zero) :
    V.neg a = b :=
  calc V.neg a = V.add V.zero (V.neg a) := (V.zero_add _).symm
    _ = V.add (V.add b a) (V.neg a) := by rw [h]
    _ = V.add b (V.add a (V.neg a)) := V.add_assoc _ _ _
    _ = V.add b V.zero := by rw [vs_add_neg]
    _ = b := V.add_zero b

theorem vs_neg_zero (V : VecSpace k) : V.neg V.zero = V.zero :=
  vs_neg_unique V V.zero V.zero (V.add_zero _)

theorem vs_smul_zero (V : VecSpace k) (c : k) : V.smul c V.zero = V.zero :=
  vs_idem V _ (by rw [← V.smul_add, V.add_zero])

theorem vs_zero_smul (V : VecSpace k) (a : V.carrier) : V.smul 0 a = V.zero :=
  vs_idem V _ (by rw [← V.add_smul, add_zero])

theorem vs_neg_smul (V : VecSpace k) (c : k) (a : V.carrier) :
    V.neg (V.smul c a) = V.smul (-c) a :=
  vs_neg_unique V _ _ (by rw [← V.add_smul, neg_add_cancel, vs_zero_smul])

theorem vs_sub_add (V : VecSpace k) (a b : V.carrier) : V.add (V.add a (V.neg b)) b = a := by
  rw [V.add_assoc, V.neg_add_cancel, V.add_zero]

theorem vs_add_sub (V : VecSpace k) (a x : V.carrier) : V.add a (V.add x (V.neg a)) = x := by
  rw [V.add_comm x, ← V.add_assoc, vs_add_neg, V.zero_add]

theorem lm_zero {V W : VecSpace k} (f : LinMap V W) : f.fn V.zero = W.zero :=
  vs_idem W _ (by rw [← f.map_add, V.add_zero])

theorem lm_neg {V W : VecSpace k} (f : LinMap V W) (a : V.carrier) :
    f.fn (V.neg a) = W.neg (f.fn a) :=
  (vs_neg_unique W (f.fn a) (f.fn (V.neg a))
    (by rw [← f.map_add, V.neg_add_cancel, lm_zero])).symm

theorem lm_sub {V W : VecSpace k} (f : LinMap V W) (a b : V.carrier) :
    f.fn (V.add a (V.neg b)) = W.add (f.fn a) (W.neg (f.fn b)) := by
  rw [f.map_add, lm_neg]

/-! Intertwining with polynomial operators -/

theorem intw_poly {V W : VecSpace k} (T : LinMap V W) (zV : LinMap V V) (zW : LinMap W W)
    (h : ∀ x, T.fn (zV.fn x) = zW.fn (T.fn x)) :
    ∀ (p : List k) (x : V.carrier),
      T.fn ((linEvalPoly zV p).fn x) = (linEvalPoly zW p).fn (T.fn x)
  | [], _ => lm_zero T
  | c :: cs, x => by
      show T.fn (V.add (V.smul c x) (zV.fn ((linEvalPoly zV cs).fn x))) =
        W.add (W.smul c (T.fn x)) (zW.fn ((linEvalPoly zW cs).fn (T.fn x)))
      rw [T.map_add, T.map_smul, h, intw_poly T zV zW h cs x]

theorem intw_sub {V W : VecSpace k} (T : LinMap V W) (zV : LinMap V V) (zW : LinMap W W)
    (c : k) (h : ∀ x, T.fn (zV.fn x) = zW.fn (T.fn x)) (x : V.carrier) :
    T.fn ((linSub zV (linSmul c (linId V))).fn x) =
      (linSub zW (linSmul c (linId W))).fn (T.fn x) := by
  show T.fn (V.add (zV.fn x) (V.neg (V.smul c x))) =
    W.add (zW.fn (T.fn x)) (W.neg (W.smul c (T.fn x)))
  rw [lm_sub, h, T.map_smul]

theorem intw_pow {V W : VecSpace k} (T : LinMap V W) (f : LinMap V V) (g : LinMap W W)
    (h : ∀ x, T.fn (f.fn x) = g.fn (T.fn x)) :
    ∀ (m : ℕ) (x : V.carrier), T.fn ((linPow f m).fn x) = (linPow g m).fn (T.fn x)
  | 0, _ => rfl
  | m + 1, x => by
      show T.fn (f.fn ((linPow f m).fn x)) = g.fn ((linPow g m).fn (T.fn x))
      rw [h, intw_pow T f g h m x]

theorem intw_comp {V W : VecSpace k} (T : LinMap V W) (f1 f2 : LinMap V V) (g1 g2 : LinMap W W)
    (h1 : ∀ x, T.fn (f1.fn x) = g1.fn (T.fn x)) (h2 : ∀ x, T.fn (f2.fn x) = g2.fn (T.fn x))
    (x : V.carrier) : T.fn ((linComp f1 f2).fn x) = (linComp g1 g2).fn (T.fn x) := by
  show T.fn (f1.fn (f2.fn x)) = g1.fn (g2.fn (T.fn x))
  rw [h1, h2]

theorem poly_comm_z {V : VecSpace k} (z : LinMap V V) :
    ∀ (p : List k) (x : V.carrier), (linEvalPoly z p).fn (z.fn x) = z.fn ((linEvalPoly z p).fn x)
  | [], _ => (lm_zero z).symm
  | c :: cs, x => by
      show V.add (V.smul c (z.fn x)) (z.fn ((linEvalPoly z cs).fn (z.fn x))) =
        z.fn (V.add (V.smul c x) (z.fn ((linEvalPoly z cs).fn x)))
      rw [z.map_add, z.map_smul, poly_comm_z z cs x]

/-! Abstract Bezout algebra -/

theorem op_e_pi {V : VecSpace k} (E Q B : LinMap V V) (hann : ∀ x, E.fn (Q.fn x) = V.zero)
    (cBE : ∀ x, B.fn (E.fn x) = E.fn (B.fn x)) (x : V.carrier) :
    E.fn (B.fn (Q.fn x)) = V.zero := by
  rw [← cBE, hann, lm_zero]

theorem op_idem {V : VecSpace k} (E Q A B : LinMap V V) (hann : ∀ x, E.fn (Q.fn x) = V.zero)
    (hbez : ∀ x, V.add (A.fn (E.fn x)) (B.fn (Q.fn x)) = x)
    (cBE : ∀ x, B.fn (E.fn x) = E.fn (B.fn x)) (x : V.carrier) :
    B.fn (Q.fn (B.fn (Q.fn x))) = B.fn (Q.fn x) := by
  have h := hbez (B.fn (Q.fn x))
  rw [op_e_pi E Q B hann cBE x, lm_zero, V.zero_add] at h
  exact h

theorem op_qker {V : VecSpace k} (E Q A B : LinMap V V) (hann : ∀ x, E.fn (Q.fn x) = V.zero)
    (hbez : ∀ x, V.add (A.fn (E.fn x)) (B.fn (Q.fn x)) = x)
    (cQB : ∀ x, Q.fn (B.fn x) = B.fn (Q.fn x)) (x : V.carrier)
    (hx : B.fn (Q.fn x) = V.zero) : Q.fn x = V.zero := by
  have h := hbez (Q.fn x)
  rw [hann, lm_zero, V.zero_add, ← cQB, hx, lm_zero] at h
  exact h.symm

theorem op_aug {V W : VecSpace k} (E Q A B : LinMap V V) (T : LinMap V W)
    (hbez : ∀ x, V.add (A.fn (E.fn x)) (B.fn (Q.fn x)) = x)
    (hT : ∀ y, T.fn (A.fn (E.fn y)) = W.zero) (x : V.carrier) :
    T.fn (B.fn (Q.fn x)) = T.fn x := by
  have h := congrArg T.fn (hbez x)
  rw [T.map_add, hT, W.zero_add] at h
  exact h

/-! Part 1: the central character splitting -/

def eOp (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ) :
    LinMap (C.C n) (C.C n) :=
  linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m

def pOp (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ) (p : List k) :
    LinMap (C.C n) (C.C n) :=
  linEvalPoly (S.z n) p

def piM (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ) : LinMap (C.C n) (C.C n) :=
  linComp (pOp C S n S.b) (pOp C S n S.q)

theorem cBE (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ) (x : (C.C n).carrier) :
    (pOp C S n S.b).fn ((eOp C S n).fn x) = (eOp C S n).fn ((pOp C S n S.b).fn x) :=
  intw_pow (linEvalPoly (S.z n) S.b) _ _
    (intw_sub (linEvalPoly (S.z n) S.b) (S.z n) (S.z n) S.chi (poly_comm_z (S.z n) S.b)) S.m x

theorem cQB (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ) (x : (C.C n).carrier) :
    (pOp C S n S.q).fn ((pOp C S n S.b).fn x) = (pOp C S n S.b).fn ((pOp C S n S.q).fn x) :=
  intw_poly (linEvalPoly (S.z n) S.q) (S.z n) (S.z n) (poly_comm_z (S.z n) S.q) S.b x

theorem pi_idem (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ)
    (x : (C.C n).carrier) : (piM C S n).fn ((piM C S n).fn x) = (piM C S n).fn x :=
  op_idem (eOp C S n) (pOp C S n S.q) (pOp C S n S.a) (pOp C S n S.b) (S.annihil n)
    (S.bezout n) (cBE C S n) x

theorem pi_d (C : AugChainComplex k) (S : CentralSplittingData C) (n : ℕ)
    (x : (C.C (n + 1)).carrier) :
    (C.d n).fn ((piM C S (n + 1)).fn x) = (piM C S n).fn ((C.d n).fn x) :=
  intw_comp (C.d n) _ _ _ _
    (intw_poly (C.d n) (S.z (n + 1)) (S.z n) (fun y => (S.comm_d n y).symm) S.b)
    (intw_poly (C.d n) (S.z (n + 1)) (S.z n) (fun y => (S.comm_d n y).symm) S.q) x

theorem aug_sub1 (C : AugChainComplex k) (S : CentralSplittingData C) (u : (C.C 0).carrier) :
    C.aug.fn ((linSub (S.z 0) (linSmul S.chi (linId (C.C 0)))).fn u) = C.V.zero := by
  show C.aug.fn ((C.C 0).add ((S.z 0).fn u) ((C.C 0).neg ((C.C 0).smul S.chi u))) = C.V.zero
  rw [lm_sub, S.comm_aug, C.aug.map_smul, vs_add_neg]

theorem aug_E (C : AugChainComplex k) (S : CentralSplittingData C) (y : (C.C 0).carrier) :
    C.aug.fn ((eOp C S 0).fn y) = C.V.zero := by
  obtain ⟨m', hm'⟩ : ∃ m', S.m = m' + 1 := ⟨S.m - 1, by have := S.hm; omega⟩
  show C.aug.fn ((linPow (linSub (S.z 0) (linSmul S.chi (linId (C.C 0)))) S.m).fn y) = C.V.zero
  rw [hm']
  exact aug_sub1 C S ((linPow (linSub (S.z 0) (linSmul S.chi (linId (C.C 0)))) m').fn y)

theorem aug_AE (C : AugChainComplex k) (S : CentralSplittingData C) (y : (C.C 0).carrier) :
    C.aug.fn ((pOp C S 0 S.a).fn ((eOp C S 0).fn y)) = C.V.zero := by
  have h1 := intw_poly C.aug (S.z 0) (linSmul S.chi (linId C.V)) (fun x => S.comm_aug x) S.a
    ((eOp C S 0).fn y)
  rw [aug_E C S y, lm_zero] at h1
  exact h1

theorem aug_pi (C : AugChainComplex k) (S : CentralSplittingData C) (x : (C.C 0).carrier) :
    C.aug.fn ((piM C S 0).fn x) = C.aug.fn x :=
  op_aug (eOp C S 0) (pOp C S 0 S.q) (pOp C S 0 S.a) (pOp C S 0 S.b) C.aug (S.bezout 0)
    (aug_AE C S) x

theorem aug_ker (C : AugChainComplex k) (S : CentralSplittingData C) (x : (C.C 0).carrier)
    (hx : (piM C S 0).fn x = (C.C 0).zero) : C.aug.fn x = C.V.zero := by
  rw [← aug_pi C S x, hx, lm_zero]

/-! Fixed and kernel subspaces -/

def fixSp (V : VecSpace k) (f : LinMap V V) : VecSpace k where
  carrier := {x : V.carrier // f.fn x = x}
  zero := ⟨V.zero, lm_zero f⟩
  add := fun a b => ⟨V.add a.1 b.1, by rw [f.map_add, a.2, b.2]⟩
  neg := fun a => ⟨V.neg a.1, by rw [lm_neg, a.2]⟩
  smul := fun c a => ⟨V.smul c a.1, by rw [f.map_smul, a.2]⟩
  add_assoc := fun a b c => Subtype.ext (V.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (V.zero_add a.1)
  add_zero := fun a => Subtype.ext (V.add_zero a.1)
  neg_add_cancel := fun a => Subtype.ext (V.neg_add_cancel a.1)
  add_comm := fun a b => Subtype.ext (V.add_comm a.1 b.1)
  smul_add := fun c a b => Subtype.ext (V.smul_add c a.1 b.1)
  add_smul := fun c d a => Subtype.ext (V.add_smul c d a.1)
  mul_smul := fun c d a => Subtype.ext (V.mul_smul c d a.1)
  one_smul := fun a => Subtype.ext (V.one_smul a.1)

def kerSp (V : VecSpace k) (f : LinMap V V) : VecSpace k where
  carrier := {x : V.carrier // f.fn x = V.zero}
  zero := ⟨V.zero, lm_zero f⟩
  add := fun a b => ⟨V.add a.1 b.1, by rw [f.map_add, a.2, b.2, V.add_zero]⟩
  neg := fun a => ⟨V.neg a.1, by rw [lm_neg, a.2, vs_neg_zero]⟩
  smul := fun c a => ⟨V.smul c a.1, by rw [f.map_smul, a.2, vs_smul_zero]⟩
  add_assoc := fun a b c => Subtype.ext (V.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (V.zero_add a.1)
  add_zero := fun a => Subtype.ext (V.add_zero a.1)
  neg_add_cancel := fun a => Subtype.ext (V.neg_add_cancel a.1)
  add_comm := fun a b => Subtype.ext (V.add_comm a.1 b.1)
  smul_add := fun c a b => Subtype.ext (V.smul_add c a.1 b.1)
  add_smul := fun c d a => Subtype.ext (V.add_smul c d a.1)
  mul_smul := fun c d a => Subtype.ext (V.mul_smul c d a.1)
  one_smul := fun a => Subtype.ext (V.one_smul a.1)

def fixRes {V W : VecSpace k} (pV : LinMap V V) (pW : LinMap W W) (T : LinMap V W)
    (h : ∀ x, T.fn (pV.fn x) = pW.fn (T.fn x)) : LinMap (fixSp V pV) (fixSp W pW) where
  fn := fun x => ⟨T.fn x.1, by rw [← h, x.2]⟩
  map_add := fun a b => Subtype.ext (T.map_add a.1 b.1)
  map_smul := fun c a => Subtype.ext (T.map_smul c a.1)

def kerRes {V W : VecSpace k} (pV : LinMap V V) (pW : LinMap W W) (T : LinMap V W)
    (h : ∀ x, T.fn (pV.fn x) = pW.fn (T.fn x)) : LinMap (kerSp V pV) (kerSp W pW) where
  fn := fun x => ⟨T.fn x.1, by rw [← h, x.2, lm_zero]⟩
  map_add := fun a b => Subtype.ext (T.map_add a.1 b.1)
  map_smul := fun c a => Subtype.ext (T.map_smul c a.1)

def fixIncl (V : VecSpace k) (p : LinMap V V) : LinMap (fixSp V p) V where
  fn := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def kerIncl (V : VecSpace k) (p : LinMap V V) : LinMap (kerSp V p) V where
  fn := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def fixProj (V : VecSpace k) (p : LinMap V V) (hp : ∀ x, p.fn (p.fn x) = p.fn x) :
    LinMap V (fixSp V p) where
  fn := fun x => ⟨p.fn x, hp x⟩
  map_add := fun a b => Subtype.ext (p.map_add a b)
  map_smul := fun c a => Subtype.ext (p.map_smul c a)

def kerProj (V : VecSpace k) (p : LinMap V V) (hp : ∀ x, p.fn (p.fn x) = p.fn x) :
    LinMap V (kerSp V p) where
  fn := fun x => ⟨(linSub (linId V) p).fn x, by
    show p.fn (V.add x (V.neg (p.fn x))) = V.zero
    rw [lm_sub, hp, vs_add_neg]⟩
  map_add := fun a b => Subtype.ext ((linSub (linId V) p).map_add a b)
  map_smul := fun c a => Subtype.ext ((linSub (linId V) p).map_smul c a)

def bC (C : AugChainComplex k) (S : CentralSplittingData C) : AugChainComplex k where
  C := fun n => fixSp (C.C n) (piM C S n)
  d := fun n => fixRes (piM C S (n + 1)) (piM C S n) (C.d n) (pi_d C S n)
  d_sq := fun n x => Subtype.ext (C.d_sq n x.1)
  V := C.V
  aug := linComp C.aug (fixIncl (C.C 0) (piM C S 0))
  aug_d := fun x => C.aug_d x.1

def aC (C : AugChainComplex k) (S : CentralSplittingData C) : AugChainComplex k where
  C := fun n => kerSp (C.C n) (piM C S n)
  d := fun n => kerRes (piM C S (n + 1)) (piM C S n) (C.d n) (pi_d C S n)
  d_sq := fun n x => Subtype.ext (C.d_sq n x.1)
  V := C.V
  aug := linZero (kerSp (C.C 0) (piM C S 0)) C.V
  aug_d := fun _ => rfl

def inclB (C : AugChainComplex k) (S : CentralSplittingData C) : ChainMap (bC C S) C where
  f := fun n => fixIncl (C.C n) (piM C S n)
  comm_d := fun _ _ => rfl
  fV := linId C.V
  comm_aug := fun _ => rfl

def projB (C : AugChainComplex k) (S : CentralSplittingData C) : ChainMap C (bC C S) where
  f := fun n => fixProj (C.C n) (piM C S n) (pi_idem C S n)
  comm_d := fun n x => Subtype.ext (pi_d C S n x).symm
  fV := linId C.V
  comm_aug := fun x => (aug_pi C S x).symm

def inclA (C : AugChainComplex k) (S : CentralSplittingData C) : ChainMap (aC C S) C where
  f := fun n => kerIncl (C.C n) (piM C S n)
  comm_d := fun _ _ => rfl
  fV := linZero C.V C.V
  comm_aug := fun x => (aug_ker C S x.1 x.2).symm

def projA (C : AugChainComplex k) (S : CentralSplittingData C) : ChainMap C (aC C S) where
  f := fun n => kerProj (C.C n) (piM C S n) (pi_idem C S n)
  comm_d := fun n x => Subtype.ext (by
    show (C.C n).add ((C.d n).fn x) ((C.C n).neg ((piM C S n).fn ((C.d n).fn x))) =
      (C.d n).fn ((C.C (n + 1)).add x ((C.C (n + 1)).neg ((piM C S (n + 1)).fn x)))
    rw [lm_sub, pi_d])
  fV := linZero C.V C.V
  comm_aug := fun _ => rfl

/-! Part 3: lifting along resolutions -/

abbrev LiftSt (P Q : AugChainComplex k) (n : ℕ) : Type :=
  Σ' (a : LinMap (P.C n) (Q.C n)) (b : LinMap (P.C (n + 1)) (Q.C (n + 1))),
    ∀ x, a.fn ((P.d n).fn x) = (Q.d n).fn (b.fn x)

theorem liftStep_hyp (P Q : AugChainComplex k) (n : ℕ) (st : LiftSt P Q n)
    (x : (P.C (n + 2)).carrier) :
    (Q.d n).fn ((linComp st.2.1 (P.d (n + 1))).fn x) = (Q.C n).zero := by
  show (Q.d n).fn (st.2.1.fn ((P.d (n + 1)).fn x)) = (Q.C n).zero
  rw [← st.2.2, P.d_sq, lm_zero]

def liftStep (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (n : ℕ)
    (st : LiftSt P Q n) : LiftSt P Q (n + 1) :=
  ⟨st.2.1, (L.lift_d_succ (n + 2) n (linComp st.2.1 (P.d (n + 1))) (liftStep_hyp P Q n st)).1,
    fun x => ((L.lift_d_succ (n + 2) n (linComp st.2.1 (P.d (n + 1)))
      (liftStep_hyp P Q n st)).2 x).symm⟩

def lift0 (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) :
    Σ' f0 : LinMap (P.C 0) (Q.C 0), ∀ x, Q.aug.fn (f0.fn x) = (linComp φ P.aug).fn x :=
  L.lift_aug (linComp φ P.aug)

theorem lift0_hyp (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V)
    (x : (P.C 1).carrier) :
    Q.aug.fn ((linComp (lift0 P Q L φ).1 (P.d 0)).fn x) = Q.V.zero := by
  have h1 := (lift0 P Q L φ).2 ((P.d 0).fn x)
  have h2 : (linComp φ P.aug).fn ((P.d 0).fn x) = Q.V.zero := by
    show φ.fn (P.aug.fn ((P.d 0).fn x)) = Q.V.zero
    rw [P.aug_d, lm_zero]
  exact h1.trans h2

def liftSeq (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) :
    (n : ℕ) → LiftSt P Q n
  | 0 => ⟨(lift0 P Q L φ).1,
      (L.lift_d0 1 (linComp (lift0 P Q L φ).1 (P.d 0)) (lift0_hyp P Q L φ)).1,
      fun x => ((L.lift_d0 1 (linComp (lift0 P Q L φ).1 (P.d 0)) (lift0_hyp P Q L φ)).2 x).symm⟩
  | n + 1 => liftStep P Q L n (liftSeq P Q L φ n)

def liftCM (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) :
    ChainMap P Q where
  f := fun n => (liftSeq P Q L φ n).1
  comm_d := fun n x => (liftSeq P Q L φ n).2.2 x
  fV := φ
  comm_aug := fun x => ((lift0 P Q L φ).2 x).symm

def dlt (P Q : AugChainComplex k) (f g : ChainMap P Q) (n : ℕ) : LinMap (P.C n) (Q.C n) :=
  linSub (f.f n) (g.f n)

theorem dlt_d (P Q : AugChainComplex k) (f g : ChainMap P Q) (n : ℕ) (x : (P.C (n + 1)).carrier) :
    (Q.d n).fn ((dlt P Q f g (n + 1)).fn x) = (dlt P Q f g n).fn ((P.d n).fn x) := by
  show (Q.d n).fn ((Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x))) =
    (Q.C n).add ((f.f n).fn ((P.d n).fn x)) ((Q.C n).neg ((g.f n).fn ((P.d n).fn x)))
  rw [lm_sub, ← f.comm_d, ← g.comm_d]

abbrev HomSt (P Q : AugChainComplex k) (f g : ChainMap P Q) (n : ℕ) : Type :=
  Σ' (s : LinMap (P.C n) (Q.C (n + 1))) (s' : LinMap (P.C (n + 1)) (Q.C (n + 2))),
    ∀ x, (Q.d (n + 1)).fn (s'.fn x) = (linSub (dlt P Q f g (n + 1)) (linComp s (P.d n))).fn x

theorem hom0_hyp (P Q : AugChainComplex k) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) (x : (P.C 0).carrier) :
    Q.aug.fn ((dlt P Q f g 0).fn x) = Q.V.zero := by
  show Q.aug.fn ((Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x))) = Q.V.zero
  rw [lm_sub, ← f.comm_aug, ← g.comm_aug, hfg, vs_add_neg]

def hom0 (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) :
    Σ' h : LinMap (P.C 0) (Q.C 1), ∀ x, (Q.d 0).fn (h.fn x) = (dlt P Q f g 0).fn x :=
  L.lift_d0 0 (dlt P Q f g 0) (hom0_hyp P Q f g hfg)

theorem hom1_hyp (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) (x : (P.C 1).carrier) :
    (Q.d 0).fn ((linSub (dlt P Q f g 1) (linComp (hom0 P Q L f g hfg).1 (P.d 0))).fn x) =
      (Q.C 0).zero := by
  show (Q.d 0).fn ((Q.C (0 + 1)).add ((dlt P Q f g (0 + 1)).fn x)
    ((Q.C (0 + 1)).neg ((hom0 P Q L f g hfg).1.fn ((P.d 0).fn x)))) = (Q.C 0).zero
  rw [lm_sub, dlt_d, (hom0 P Q L f g hfg).2, vs_add_neg]

def hom1 (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) :
    Σ' h : LinMap (P.C 1) (Q.C (0 + 2)), ∀ x, (Q.d (0 + 1)).fn (h.fn x) =
      (linSub (dlt P Q f g 1) (linComp (hom0 P Q L f g hfg).1 (P.d 0))).fn x :=
  L.lift_d_succ 1 0 (linSub (dlt P Q f g 1) (linComp (hom0 P Q L f g hfg).1 (P.d 0)))
    (hom1_hyp P Q L f g hfg)

theorem homStep_hyp (P Q : AugChainComplex k) (f g : ChainMap P Q) (n : ℕ)
    (st : HomSt P Q f g n) (x : (P.C (n + 2)).carrier) :
    (Q.d (n + 1)).fn ((linSub (dlt P Q f g (n + 2)) (linComp st.2.1 (P.d (n + 1)))).fn x) =
      (Q.C (n + 1)).zero := by
  show (Q.d (n + 1)).fn ((Q.C (n + 1 + 1)).add ((dlt P Q f g (n + 1 + 1)).fn x)
    ((Q.C (n + 1 + 1)).neg (st.2.1.fn ((P.d (n + 1)).fn x)))) = (Q.C (n + 1)).zero
  rw [lm_sub, dlt_d, st.2.2]
  show (Q.C (n + 1)).add ((dlt P Q f g (n + 1)).fn ((P.d (n + 1)).fn x))
    ((Q.C (n + 1)).neg ((Q.C (n + 1)).add ((dlt P Q f g (n + 1)).fn ((P.d (n + 1)).fn x))
      ((Q.C (n + 1)).neg (st.1.fn ((P.d n).fn ((P.d (n + 1)).fn x)))))) = (Q.C (n + 1)).zero
  rw [P.d_sq, lm_zero, vs_neg_zero, (Q.C (n + 1)).add_zero, vs_add_neg]

def homStep (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (f g : ChainMap P Q) (n : ℕ)
    (st : HomSt P Q f g n) : HomSt P Q f g (n + 1) :=
  ⟨st.2.1, (L.lift_d_succ (n + 2) (n + 1)
      (linSub (dlt P Q f g (n + 2)) (linComp st.2.1 (P.d (n + 1)))) (homStep_hyp P Q f g n st)).1,
    (L.lift_d_succ (n + 2) (n + 1)
      (linSub (dlt P Q f g (n + 2)) (linComp st.2.1 (P.d (n + 1)))) (homStep_hyp P Q f g n st)).2⟩

def homSeq (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) : (n : ℕ) → HomSt P Q f g n
  | 0 => ⟨(hom0 P Q L f g hfg).1, (hom1 P Q L f g hfg).1, (hom1 P Q L f g hfg).2⟩
  | n + 1 => homStep P Q L f g n (homSeq P Q L f g hfg n)

theorem homSucc (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) (n : ℕ) (x : (P.C (n + 1)).carrier) :
    (Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x)) =
      (Q.C (n + 1)).add ((Q.d (n + 1)).fn ((homSeq P Q L f g hfg (n + 1)).1.fn x))
        ((homSeq P Q L f g hfg n).1.fn ((P.d n).fn x)) := by
  have h := (homSeq P Q L f g hfg n).2.2 x
  show (dlt P Q f g (n + 1)).fn x = (Q.C (n + 1)).add
    ((Q.d (n + 1)).fn ((homSeq P Q L f g hfg n).2.1.fn x))
    ((homSeq P Q L f g hfg n).1.fn ((P.d n).fn x))
  rw [h]
  exact (vs_sub_add (Q.C (n + 1)) ((dlt P Q f g (n + 1)).fn x)
    ((homSeq P Q L f g hfg n).1.fn ((P.d n).fn x))).symm

/-! Direct sums -/

abbrev prodSp (V W : VecSpace k) : VecSpace k where
  carrier := V.carrier × W.carrier
  zero := (V.zero, W.zero)
  add := fun x y => (V.add x.1 y.1, W.add x.2 y.2)
  neg := fun x => (V.neg x.1, W.neg x.2)
  smul := fun c x => (V.smul c x.1, W.smul c x.2)
  add_assoc := fun a b c => Prod.ext (V.add_assoc a.1 b.1 c.1) (W.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (V.zero_add a.1) (W.zero_add a.2)
  add_zero := fun a => Prod.ext (V.add_zero a.1) (W.add_zero a.2)
  neg_add_cancel := fun a => Prod.ext (V.neg_add_cancel a.1) (W.neg_add_cancel a.2)
  add_comm := fun a b => Prod.ext (V.add_comm a.1 b.1) (W.add_comm a.2 b.2)
  smul_add := fun c a b => Prod.ext (V.smul_add c a.1 b.1) (W.smul_add c a.2 b.2)
  add_smul := fun c d a => Prod.ext (V.add_smul c d a.1) (W.add_smul c d a.2)
  mul_smul := fun c d a => Prod.ext (V.mul_smul c d a.1) (W.mul_smul c d a.2)
  one_smul := fun a => Prod.ext (V.one_smul a.1) (W.one_smul a.2)

def prodMap {V1 W1 V2 W2 : VecSpace k} (f : LinMap V1 W1) (g : LinMap V2 W2) :
    LinMap (prodSp V1 V2) (prodSp W1 W2) where
  fn := fun x => (f.fn x.1, g.fn x.2)
  map_add := fun a b => Prod.ext (f.map_add a.1 b.1) (g.map_add a.2 b.2)
  map_smul := fun c a => Prod.ext (f.map_smul c a.1) (g.map_smul c a.2)

def fstMap (V W : VecSpace k) : LinMap (prodSp V W) V where
  fn := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def inlMap (V W : VecSpace k) : LinMap V (prodSp V W) where
  fn := fun x => (x, W.zero)
  map_add := fun _ _ => Prod.ext rfl (W.add_zero W.zero).symm
  map_smul := fun c _ => Prod.ext rfl (vs_smul_zero W c).symm

def sumC (B A : AugChainComplex k) : AugChainComplex k where
  C := fun n => prodSp (B.C n) (A.C n)
  d := fun n => prodMap (B.d n) (A.d n)
  d_sq := fun n x => Prod.ext (B.d_sq n x.1) (A.d_sq n x.2)
  V := B.V
  aug := linComp B.aug (fstMap (B.C 0) (A.C 0))
  aug_d := fun x => B.aug_d x.1

theorem sum_exact (B A : AugChainComplex k) (hB : IsExactAug B) (hA : IsAcyclic A) :
    IsExactAug (sumC B A) := by
  obtain ⟨b1, b2, b3⟩ := hB
  obtain ⟨a1, a3⟩ := hA
  refine ⟨fun v => ?_, fun x hx => ?_, fun n x hx => ?_⟩
  · obtain ⟨x, hx⟩ := b1 v
    exact ⟨(x, (A.C 0).zero), hx⟩
  · obtain ⟨y, hy⟩ := b2 x.1 hx
    obtain ⟨z, hz⟩ := a1 x.2
    exact ⟨(y, z), Prod.ext hy hz⟩
  · obtain ⟨y, hy⟩ := b3 n x.1 (congrArg Prod.fst hx)
    obtain ⟨z, hz⟩ := a3 n x.2 (congrArg Prod.snd hx)
    exact ⟨(y, z), Prod.ext hy hz⟩

def sumSDR (B A : AugChainComplex k) (hA : ∀ n, LinMap (A.C n) (A.C (n + 1)))
    (h0 : ∀ x, (A.d 0).fn ((hA 0).fn x) = x)
    (hS : ∀ n x, (A.C (n + 1)).add ((A.d (n + 1)).fn ((hA (n + 1)).fn x))
      ((hA n).fn ((A.d n).fn x)) = x) :
    ChainSDR (sumC B A) B where
  incl :=
    { f := fun n => inlMap (B.C n) (A.C n)
      comm_d := fun n _ => Prod.ext rfl (lm_zero (A.d n)).symm
      fV := linId B.V
      comm_aug := fun _ => rfl }
  proj :=
    { f := fun n => fstMap (B.C n) (A.C n)
      comm_d := fun _ _ => rfl
      fV := linId B.V
      comm_aug := fun _ => rfl }
  h := fun n => prodMap (linZero (B.C n) (B.C (n + 1))) (hA n)
  proj_incl := fun _ _ => rfl
  homotopy_zero := fun x => Prod.ext
    (by
      show (B.C 0).add x.1 ((B.C 0).neg x.1) = (B.d 0).fn (B.C (0 + 1)).zero
      rw [vs_add_neg, lm_zero])
    (by
      show (A.C 0).add x.2 ((A.C 0).neg (A.C 0).zero) = (A.d 0).fn ((hA 0).fn x.2)
      rw [vs_neg_zero, (A.C 0).add_zero, h0])
  homotopy_succ := fun n x => Prod.ext
    (by
      show (B.C (n + 1)).add x.1 ((B.C (n + 1)).neg x.1) =
        (B.C (n + 1)).add ((B.d (n + 1)).fn (B.C (n + 1 + 1)).zero) (B.C (n + 1)).zero
      rw [vs_add_neg, lm_zero, (B.C (n + 1)).add_zero])
    (by
      show (A.C (n + 1)).add x.2 ((A.C (n + 1)).neg (A.C (n + 1)).zero) =
        (A.C (n + 1)).add ((A.d (n + 1)).fn ((hA (n + 1)).fn x.2)) ((hA n).fn ((A.d n).fn x.2))
      rw [vs_neg_zero, (A.C (n + 1)).add_zero, hS])
  h_incl := fun n _ => Prod.ext rfl (lm_zero (hA n))
  proj_h := fun _ _ => rfl

/-! Diagonal central operators on a direct sum -/

def evL (c : k) : List k → k
  | [] => 0
  | a :: as => a + c * evL c as

theorem eval_scal (V : VecSpace k) (c : k) :
    ∀ (p : List k) (v : V.carrier),
      (linEvalPoly (linSmul c (linId V)) p).fn v = V.smul (evL c p) v
  | [], v => (vs_zero_smul V v).symm
  | a :: as, v => by
      show V.add (V.smul a v) (V.smul c ((linEvalPoly (linSmul c (linId V)) as).fn v)) =
        V.smul (a + c * evL c as) v
      rw [eval_scal V c as v, V.add_smul, V.mul_smul]

theorem eval_prod {V W : VecSpace k} (f : LinMap V V) (g : LinMap W W) :
    ∀ (p : List k) (x : (prodSp V W).carrier),
      (linEvalPoly (prodMap f g) p).fn x = ((linEvalPoly f p).fn x.1, (linEvalPoly g p).fn x.2)
  | [], _ => rfl
  | a :: as, x => by
      show (prodSp V W).add ((prodSp V W).smul a x)
        ((prodMap f g).fn ((linEvalPoly (prodMap f g) as).fn x)) = _
      rewrite [eval_prod f g as x]
      rfl

theorem eval_diag (V W : VecSpace k) (c1 c2 : k) (p : List k) (x : (prodSp V W).carrier) :
    (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) p).fn x =
      (V.smul (evL c1 p) x.1, W.smul (evL c2 p) x.2) := by
  rw [eval_prod, eval_scal, eval_scal]

theorem sc_one (c1 c2 : k) (hc : c1 - c2 ≠ 0) :
    evL c1 [(c1 - c2)⁻¹] * evL c1 [-c2, 1] = 1 := by
  show ((c1 - c2)⁻¹ + c1 * 0) * (-c2 + c1 * (1 + c1 * 0)) = 1
  have h := inv_mul_cancel₀ hc
  linear_combination h

theorem sc_two (c1 c2 : k) (hc : c1 - c2 ≠ 0) :
    evL c2 [-(c1 - c2)⁻¹] * (c2 + -c1) + evL c2 [(c1 - c2)⁻¹] * evL c2 [-c2, 1] = 1 := by
  show (-(c1 - c2)⁻¹ + c2 * 0) * (c2 + -c1) +
    ((c1 - c2)⁻¹ + c2 * 0) * (-c2 + c2 * (1 + c2 * 0)) = 1
  have h := inv_mul_cancel₀ hc
  linear_combination h

theorem sc_zero (c2 : k) : evL c2 [-c2, 1] = 0 := by
  show -c2 + c2 * (1 + c2 * 0) = 0
  ring

theorem diag_ann (V W : VecSpace k) (c1 c2 : k) (x : (prodSp V W).carrier) :
    (linComp (linPow (linSub (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W)))
      (linSmul c1 (linId (prodSp V W)))) 1)
      (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-c2, 1])).fn x =
      (prodSp V W).zero := by
  show (linSub (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W)))
      (linSmul c1 (linId (prodSp V W)))).fn
      ((linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-c2, 1]).fn x) =
    (prodSp V W).zero
  rw [eval_diag, sc_zero]
  apply Prod.ext
  · show V.add (V.smul c1 (V.smul (evL c1 [-c2, 1]) x.1))
      (V.neg (V.smul c1 (V.smul (evL c1 [-c2, 1]) x.1))) = V.zero
    exact vs_add_neg V _
  · show W.add (W.smul c2 (W.smul 0 x.2)) (W.neg (W.smul c1 (W.smul 0 x.2))) = W.zero
    rw [vs_zero_smul, vs_smul_zero, vs_smul_zero, vs_add_neg]

theorem diag_bez (V W : VecSpace k) (c1 c2 : k) (hc : c1 - c2 ≠ 0) (x : (prodSp V W).carrier) :
    (linAdd (linComp (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W)))
        [-(c1 - c2)⁻¹])
      (linPow (linSub (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W)))
        (linSmul c1 (linId (prodSp V W)))) 1))
      (linComp (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W)))
        [(c1 - c2)⁻¹])
        (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-c2, 1]))).fn x =
      x := by
  show (prodSp V W).add
      ((linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-(c1 - c2)⁻¹]).fn
        ((linSub (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W)))
          (linSmul c1 (linId (prodSp V W)))).fn x))
      ((linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [(c1 - c2)⁻¹]).fn
        ((linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-c2, 1]).fn x)) = x
  rw [eval_diag V W c1 c2 [-c2, 1] x, eval_diag, eval_diag]
  apply Prod.ext
  · show V.add (V.smul (evL c1 [-(c1 - c2)⁻¹]) (V.add (V.smul c1 x.1) (V.neg (V.smul c1 x.1))))
      (V.smul (evL c1 [(c1 - c2)⁻¹]) (V.smul (evL c1 [-c2, 1]) x.1)) = x.1
    rw [vs_add_neg, vs_smul_zero, V.zero_add, ← V.mul_smul, sc_one c1 c2 hc, V.one_smul]
  · show W.add (W.smul (evL c2 [-(c1 - c2)⁻¹]) (W.add (W.smul c2 x.2) (W.neg (W.smul c1 x.2))))
      (W.smul (evL c2 [(c1 - c2)⁻¹]) (W.smul (evL c2 [-c2, 1]) x.2)) = x.2
    rw [vs_neg_smul, ← W.add_smul, ← W.mul_smul, ← W.mul_smul, ← W.add_smul, sc_two c1 c2 hc,
      W.one_smul]

theorem diag_pi (V W : VecSpace k) (c1 c2 : k) (hc : c1 - c2 ≠ 0) (x : (prodSp V W).carrier) :
    (linComp (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [(c1 - c2)⁻¹])
      (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-c2, 1])).fn x =
      (x.1, W.zero) := by
  show (linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [(c1 - c2)⁻¹]).fn
      ((linEvalPoly (prodMap (linSmul c1 (linId V)) (linSmul c2 (linId W))) [-c2, 1]).fn x) =
    (x.1, W.zero)
  rw [eval_diag V W c1 c2 [-c2, 1] x, eval_diag]
  apply Prod.ext
  · show V.smul (evL c1 [(c1 - c2)⁻¹]) (V.smul (evL c1 [-c2, 1]) x.1) = x.1
    rw [← V.mul_smul, sc_one c1 c2 hc, V.one_smul]
  · show W.smul (evL c2 [(c1 - c2)⁻¹]) (W.smul (evL c2 [-c2, 1]) x.2) = W.zero
    rw [sc_zero, vs_zero_smul, vs_smul_zero]

def diagS (B A : AugChainComplex k) (c1 c2 : k) (hc : c1 - c2 ≠ 0) :
    CentralSplittingData (sumC B A) where
  z := fun n => prodMap (linSmul c1 (linId (B.C n))) (linSmul c2 (linId (A.C n)))
  comm_d := fun n x => Prod.ext ((B.d n).map_smul c1 x.1).symm ((A.d n).map_smul c2 x.2).symm
  chi := c1
  comm_aug := fun x => B.aug.map_smul c1 x.1
  m := 1
  hm := le_refl 1
  q := [-c2, 1]
  a := [-(c1 - c2)⁻¹]
  b := [(c1 - c2)⁻¹]
  annihil := fun n x => diag_ann (B.C n) (A.C n) c1 c2 x
  bezout := fun n x => diag_bez (B.C n) (A.C n) c1 c2 hc x

end Gen

/-! Part 4: concrete objects over `k` -/

section Part4

variable (k : Type) [Field k]

def ofModule (E : Type) [AddCommGroup E] [Module k E] : VecSpace k where
  carrier := E
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun c a => c • a
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_zero := fun a => add_zero a
  neg_add_cancel := fun a => neg_add_cancel a
  add_comm := fun a b => add_comm a b
  smul_add := fun c a b => smul_add c a b
  add_smul := fun c d a => add_smul c d a
  mul_smul := fun c d a => mul_smul c d a
  one_smul := fun a => one_smul k a

def zSp : VecSpace k where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

def twoC (X1 X0 : VecSpace k) : ℕ → VecSpace k
  | 0 => X0
  | 1 => X1
  | _ + 2 => zSp k

def twoD (X1 X0 : VecSpace k) (d1 : LinMap X1 X0) :
    ∀ n, LinMap (twoC k X1 X0 (n + 1)) (twoC k X1 X0 n)
  | 0 => d1
  | _ + 1 => linZero _ _

def twoTerm (X1 X0 V : VecSpace k) (d1 : LinMap X1 X0) (aug : LinMap X0 V)
    (h : ∀ x, aug.fn (d1.fn x) = V.zero) : AugChainComplex k where
  C := twoC k X1 X0
  d := twoD k X1 X0 d1
  d_sq := fun n _ => lm_zero (twoD k X1 X0 d1 n)
  V := V
  aug := aug
  aug_d := h

theorem tt_third (X1 X0 V : VecSpace k) (d1 : LinMap X1 X0) (aug : LinMap X0 V)
    (h : ∀ x, aug.fn (d1.fn x) = V.zero) (hi : ∀ y, d1.fn y = X0.zero → y = X1.zero) :
    ∀ n (x : ((twoTerm k X1 X0 V d1 aug h).C (n + 1)).carrier),
      ((twoTerm k X1 X0 V d1 aug h).d n).fn x = ((twoTerm k X1 X0 V d1 aug h).C n).zero →
      ∃ y, ((twoTerm k X1 X0 V d1 aug h).d (n + 1)).fn y = x := by
  intro n x hx
  cases n with
  | zero => exact ⟨(), (hi x hx).symm⟩
  | succ m => exact ⟨(), rfl⟩

theorem tt_exact (X1 X0 V : VecSpace k) (d1 : LinMap X1 X0) (aug : LinMap X0 V)
    (h : ∀ x, aug.fn (d1.fn x) = V.zero) (hs : ∀ v, ∃ x, aug.fn x = v)
    (hk : ∀ x, aug.fn x = V.zero → ∃ y, d1.fn y = x)
    (hi : ∀ y, d1.fn y = X0.zero → y = X1.zero) :
    IsExactAug (twoTerm k X1 X0 V d1 aug h) :=
  ⟨hs, hk, tt_third k X1 X0 V d1 aug h hi⟩

theorem tt_acyc (X1 X0 V : VecSpace k) (d1 : LinMap X1 X0) (aug : LinMap X0 V)
    (h : ∀ x, aug.fn (d1.fn x) = V.zero) (hs : ∀ x, ∃ y, d1.fn y = x)
    (hi : ∀ y, d1.fn y = X0.zero → y = X1.zero) :
    IsAcyclic (twoTerm k X1 X0 V d1 aug h) :=
  ⟨hs, tt_third k X1 X0 V d1 aug h hi⟩

def polySp : VecSpace k := ofModule k (Polynomial k)

def V2 : VecSpace k := ofModule k (k × k)

def mulX2 : LinMap (polySp k) (polySp k) where
  fn := fun (p : Polynomial k) => Polynomial.X ^ 2 * p
  map_add := fun a b => mul_add (Polynomial.X ^ 2 : Polynomial k) a b
  map_smul := fun c a => mul_smul_comm c (Polynomial.X ^ 2 : Polynomial k) a

def coeff01 : LinMap (polySp k) (V2 k) where
  fn := fun (p : Polynomial k) => (p.coeff 0, p.coeff 1)
  map_add := fun (a b : Polynomial k) => by
    show ((a + b).coeff 0, (a + b).coeff 1) = (a.coeff 0, a.coeff 1) + (b.coeff 0, b.coeff 1)
    simp only [Polynomial.coeff_add, Prod.mk_add_mk]
  map_smul := fun c (a : Polynomial k) => by
    show ((c • a).coeff 0, (c • a).coeff 1) = c • (a.coeff 0, a.coeff 1)
    simp only [Polynomial.coeff_smul, Prod.smul_mk]

theorem coeff01_mulX2 (p : Polynomial k) :
    ((Polynomial.X ^ 2 * p).coeff 0, (Polynomial.X ^ 2 * p).coeff 1) = (0 : k × k) := by
  ext <;> simp [Polynomial.coeff_X_pow_mul']

def bB : AugChainComplex k :=
  twoTerm k (polySp k) (polySp k) (V2 k) (mulX2 k) (coeff01 k) (coeff01_mulX2 k)

theorem coeff01_surj (v : k × k) : ∃ p : Polynomial k, (p.coeff 0, p.coeff 1) = v := by
  refine ⟨Polynomial.C v.1 + Polynomial.C v.2 * Polynomial.X, ?_⟩
  ext <;> simp [Polynomial.coeff_C, Polynomial.coeff_C_mul_X]

theorem coeff01_ker (p : Polynomial k) (h : (p.coeff 0, p.coeff 1) = (0 : k × k)) :
    ∃ q : Polynomial k, Polynomial.X ^ 2 * q = p := by
  have h0 : p.coeff 0 = 0 := congrArg Prod.fst h
  have h1 : p.coeff 1 = 0 := congrArg Prod.snd h
  obtain ⟨q, hq⟩ : Polynomial.X ^ 2 ∣ p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · exact h0
    · exact h1
  exact ⟨q, hq.symm⟩

theorem mulX2_inj (p : Polynomial k) (h : Polynomial.X ^ 2 * p = 0) : p = 0 :=
  (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero)

theorem bB_exact : IsExactAug (bB k) :=
  tt_exact k (polySp k) (polySp k) (V2 k) (mulX2 k) (coeff01 k) (coeff01_mulX2 k)
    (coeff01_surj k) (coeff01_ker k) (mulX2_inj k)

def aA : AugChainComplex k :=
  twoTerm k (polySp k) (polySp k) (zSp k) (linId (polySp k)) (linZero (polySp k) (zSp k))
    (fun _ => rfl)

theorem aA_acyc : IsAcyclic (aA k) :=
  tt_acyc k (polySp k) (polySp k) (zSp k) (linId (polySp k)) (linZero (polySp k) (zSp k))
    (fun _ => rfl) (fun x => ⟨x, rfl⟩) (fun _ hy => hy)

def aH : ∀ n, LinMap ((aA k).C n) ((aA k).C (n + 1))
  | 0 => linId (polySp k)
  | _ + 1 => linZero _ _

theorem aH0 : ∀ x, ((aA k).d 0).fn ((aH k 0).fn x) = x := fun _ => rfl

theorem aHS : ∀ n x, ((aA k).C (n + 1)).add (((aA k).d (n + 1)).fn ((aH k (n + 1)).fn x))
    ((aH k n).fn (((aA k).d n).fn x)) = x := by
  intro n x
  cases n with
  | zero => exact (polySp k).zero_add x
  | succ m => rfl

theorem aA_nz : ∃ a0 : ((aA k).C 0).carrier, a0 ≠ ((aA k).C 0).zero :=
  ⟨(1 : Polynomial k), (one_ne_zero : (1 : Polynomial k) ≠ 0)⟩

theorem bB_aug_nz : ∃ b0 : ((bB k).C 0).carrier, (bB k).aug.fn b0 ≠ (bB k).V.zero := by
  refine ⟨(1 : Polynomial k), fun h => ?_⟩
  have h1 : (1 : Polynomial k).coeff 0 = 0 := congrArg Prod.fst h
  rw [Polynomial.coeff_one_zero] at h1
  exact one_ne_zero h1

theorem bB_d_nz : ∃ b1 : ((bB k).C 1).carrier, ((bB k).d 0).fn b1 ≠ ((bB k).C 0).zero := by
  refine ⟨(1 : Polynomial k), fun h => ?_⟩
  have h1 : (Polynomial.X ^ 2 * 1 : Polynomial k) = 0 := h
  rw [mul_one] at h1
  exact pow_ne_zero 2 Polynomial.X_ne_zero h1

theorem hc3 (h2 : (1 + 1 : k) ≠ 0) : (1 + 1 + 1 : k) - -1 ≠ 0 := by
  have e : (1 + 1 + 1 : k) - -1 = (1 + 1) * (1 + 1) := by ring
  rw [e]
  exact mul_ne_zero h2 h2

/-! `sl_2(k)` and its modules -/

def bF (x y : k × k × k) : k × k × k :=
  ((1 + 1) * (x.2.1 * y.1 - x.1 * y.2.1), x.1 * y.2.2 - x.2.2 * y.1,
    (1 + 1) * (x.2.2 * y.2.1 - x.2.1 * y.2.2))

def sl2 : LieAlg k where
  space := ofModule k (k × k × k)
  bracket := bF k
  bracket_add_left := fun (a b c : k × k × k) => by
    show bF k (a + b) c = bF k a c + bF k b c
    ext <;> simp only [bF, Prod.fst_add, Prod.snd_add] <;> ring
  bracket_add_right := fun (a b c : k × k × k) => by
    show bF k a (b + c) = bF k a b + bF k a c
    ext <;> simp only [bF, Prod.fst_add, Prod.snd_add] <;> ring
  bracket_smul_left := fun c (a b : k × k × k) => by
    show bF k (c • a) b = c • bF k a b
    ext <;> simp only [bF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  bracket_smul_right := fun c (a b : k × k × k) => by
    show bF k a (c • b) = c • bF k a b
    ext <;> simp only [bF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  bracket_self := fun (a : k × k × k) => by
    show bF k a a = 0
    ext <;> simp only [bF, Prod.fst_zero, Prod.snd_zero] <;> ring
  jacobi := fun (a b c : k × k × k) => by
    show bF k a (bF k b c) + bF k b (bF k c a) + bF k c (bF k a b) = 0
    ext <;> simp only [bF, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring

def v1Act (x : k × k × k) (v : k × k) : k × k :=
  (x.1 * v.2 + x.2.1 * v.1, x.2.2 * v.1 - x.2.1 * v.2)

def v1Mod : LieMod (sl2 k) where
  space := V2 k
  act := v1Act k
  act_add_left := fun (x y : k × k × k) (v : k × k) => by
    show v1Act k (x + y) v = v1Act k x v + v1Act k y v
    ext <;> simp only [v1Act, Prod.fst_add, Prod.snd_add] <;> ring
  act_add_right := fun (x : k × k × k) (u v : k × k) => by
    show v1Act k x (u + v) = v1Act k x u + v1Act k x v
    ext <;> simp only [v1Act, Prod.fst_add, Prod.snd_add] <;> ring
  act_smul_left := fun c (x : k × k × k) (v : k × k) => by
    show v1Act k (c • x) v = c • v1Act k x v
    ext <;> simp only [v1Act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  act_smul_right := fun c (x : k × k × k) (v : k × k) => by
    show v1Act k x (c • v) = c • v1Act k x v
    ext <;> simp only [v1Act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  act_bracket := fun (x y : k × k × k) (v : k × k) => by
    show v1Act k (bF k x y) v = v1Act k x (v1Act k y v) + -(v1Act k y (v1Act k x v))
    ext <;> simp only [v1Act, bF, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
      ring

def vA (l : k) (x : k × k × k) (p : Polynomial k) : Polynomial k :=
  Polynomial.C x.1 * Polynomial.derivative p +
    Polynomial.C x.2.1 * (Polynomial.C l * p - Polynomial.X * Polynomial.derivative p -
      Polynomial.X * Polynomial.derivative p) +
    Polynomial.C x.2.2 * (Polynomial.C l * Polynomial.X * p -
      Polynomial.X * Polynomial.X * Polynomial.derivative p)

set_option maxHeartbeats 800000 in
def vM (l : k) : LieMod (sl2 k) where
  space := polySp k
  act := vA k l
  act_add_left := fun (x y : k × k × k) (p : Polynomial k) => by
    show vA k l (x + y) p = vA k l x p + vA k l y p
    simp only [vA, Prod.fst_add, Prod.snd_add, map_add]
    ring
  act_add_right := fun (x : k × k × k) (p q : Polynomial k) => by
    show vA k l x (p + q) = vA k l x p + vA k l x q
    simp only [vA, map_add]
    ring
  act_smul_left := fun c (x : k × k × k) (p : Polynomial k) => by
    show vA k l (c • x) p = c • vA k l x p
    simp only [vA, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]
    ring
  act_smul_right := fun c (x : k × k × k) (p : Polynomial k) => by
    show vA k l x (c • p) = c • vA k l x p
    simp only [vA, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C]
    ring
  act_bracket := fun (x y : k × k × k) (p : Polynomial k) => by
    show vA k l (bF k x y) p = vA k l x (vA k l y p) + -(vA k l y (vA k l x p))
    simp only [vA, bF, map_add, map_sub, map_mul, map_one, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X]
    ring

def eE : k × k × k := (1, 0, 0)
def hE : k × k × k := (0, 1, 0)
def fE : k × k × k := (0, 0, 1)

set_option maxHeartbeats 800000 in
theorem vM_cas (l c : k) (hc : l * l + (1 + 1) * l = c) (p : Polynomial k) :
    vA k l (hE k) (vA k l (hE k) p) + (1 + 1 : k) • vA k l (hE k) p +
      ((1 + 1) * (1 + 1) : k) • vA k l (fE k) (vA k l (eE k) p) = c • p := by
  subst hc
  simp only [vA, hE, eE, fE, Polynomial.smul_eq_C_mul, map_add, map_sub, map_mul, map_one,
    map_zero, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_one]
  ring

theorem vM_cas_m1 (p : Polynomial k) :
    vA k (-1) (hE k) (vA k (-1) (hE k) p) + (1 + 1 : k) • vA k (-1) (hE k) p +
      ((1 + 1) * (1 + 1) : k) • vA k (-1) (fE k) (vA k (-1) (eE k) p) = -p := by
  rw [vM_cas k (-1) (-1) (by ring) p, neg_one_smul]

theorem br_he : bF k (hE k) (eE k) = (1 + 1 : k) • eE k := by
  ext <;> simp only [bF, hE, eE, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem br_hf : bF k (hE k) (fE k) = -((1 + 1 : k) • fE k) := by
  ext <;> simp only [bF, hE, fE, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

theorem br_ef : bF k (eE k) (fE k) = hE k := by
  ext <;> simp only [bF, eE, fE, hE] <;> ring

end Part4

end Sol

open Sol OMA.S_mo_487159 in
theorem OMA.solution : type_of% @OMA.S_mo_487159.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ C S
    refine ⟨bC C S, aC C S, inclB C S, projB C S, inclA C S, projA C S, rfl,
      fun n x => Subtype.ext x.2, fun n x => ?_, fun n x => ?_, fun n x => Subtype.ext x.2,
      fun n x => vs_add_sub (C.C n) ((piM C S n).fn x) x, fun n x => rfl, fun n x => ?_,
      fun n x => op_qker (eOp C S n) (pOp C S n S.q) (pOp C S n S.a) (pOp C S n S.b)
        (S.annihil n) (S.bezout n) (cQB C S n) x.1 x.2,
      fun x => aug_pi C S x, fun x => aug_ker C S x.1 x.2, ?_, ?_⟩
    · exact Subtype.ext (by
        show (C.C n).add x.1 ((C.C n).neg ((piM C S n).fn x.1)) = x.1
        rw [x.2, vs_neg_zero, (C.C n).add_zero])
    · exact Subtype.ext (by
        show (C.C n).add x.1 ((C.C n).neg ((piM C S n).fn x.1)) = (C.C n).zero
        rw [x.2, vs_add_neg])
    · have h := op_e_pi (eOp C S n) (pOp C S n S.q) (pOp C S n S.b) (S.annihil n) (cBE C S n) x.1
      have hx : (pOp C S n S.b).fn ((pOp C S n S.q).fn x.1) = x.1 := x.2
      rw [hx] at h
      exact h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun v => ?_, fun x hx => ?_, fun n x hx => ?_⟩, fun x => ?_, fun n x hx => ?_⟩
      · obtain ⟨x, hx⟩ := h1 v
        exact ⟨(fixProj (C.C 0) (piM C S 0) (pi_idem C S 0)).fn x, (aug_pi C S x).trans hx⟩
      · obtain ⟨y, hy⟩ := h2 x.1 hx
        refine ⟨(fixProj (C.C (0 + 1)) (piM C S (0 + 1)) (pi_idem C S (0 + 1))).fn y,
          Subtype.ext ?_⟩
        show (C.d 0).fn ((piM C S (0 + 1)).fn y) = x.1
        rw [pi_d, hy, x.2]
      · obtain ⟨y, hy⟩ := h3 n x.1 (congrArg Subtype.val hx)
        refine ⟨(fixProj (C.C (n + 1 + 1)) (piM C S (n + 1 + 1)) (pi_idem C S (n + 1 + 1))).fn y,
          Subtype.ext ?_⟩
        show (C.d (n + 1)).fn ((piM C S (n + 1 + 1)).fn y) = x.1
        rw [pi_d, hy, x.2]
      · obtain ⟨y, hy⟩ := h2 x.1 (aug_ker C S x.1 x.2)
        refine ⟨(kerProj (C.C (0 + 1)) (piM C S (0 + 1)) (pi_idem C S (0 + 1))).fn y,
          Subtype.ext ?_⟩
        show (C.d 0).fn ((C.C (0 + 1)).add y ((C.C (0 + 1)).neg ((piM C S (0 + 1)).fn y))) = x.1
        rw [lm_sub, pi_d, hy, x.2, vs_neg_zero, (C.C 0).add_zero]
      · obtain ⟨y, hy⟩ := h3 n x.1 (congrArg Subtype.val hx)
        refine ⟨(kerProj (C.C (n + 1 + 1)) (piM C S (n + 1 + 1)) (pi_idem C S (n + 1 + 1))).fn y,
          Subtype.ext ?_⟩
        show (C.d (n + 1)).fn ((C.C (n + 1 + 1)).add y
          ((C.C (n + 1 + 1)).neg ((piM C S (n + 1 + 1)).fn y))) = x.1
        rw [lm_sub, pi_d, hy, x.2, vs_neg_zero, (C.C (n + 1)).add_zero]
    · intro hA h0 hS
      refine ⟨{ incl := inclB C S, proj := projB C S,
                h := fun n => linComp (kerIncl (C.C (n + 1)) (piM C S (n + 1)))
                  (linComp (hA n) (kerProj (C.C n) (piM C S n) (pi_idem C S n))),
                proj_incl := fun n x => Subtype.ext x.2,
                homotopy_zero := fun x => (congrArg Subtype.val
                  (h0 ((kerProj (C.C 0) (piM C S 0) (pi_idem C S 0)).fn x))).symm,
                homotopy_succ := fun n x => ?_,
                h_incl := fun n x => ?_,
                proj_h := fun n x => Subtype.ext
                  ((hA n).fn ((kerProj (C.C n) (piM C S n) (pi_idem C S n)).fn x)).2 },
              fun n x => rfl, fun n x => rfl⟩
      · have e1 : (kerProj (C.C n) (piM C S n) (pi_idem C S n)).fn ((C.d n).fn x) =
            ((aC C S).d n).fn ((kerProj (C.C (n + 1)) (piM C S (n + 1))
              (pi_idem C S (n + 1))).fn x) := (projA C S).comm_d n x
        have e2 := congrArg Subtype.val
          (hS n ((kerProj (C.C (n + 1)) (piM C S (n + 1)) (pi_idem C S (n + 1))).fn x))
        rw [← e1] at e2
        exact e2.symm
      · have e : (kerProj (C.C n) (piM C S n) (pi_idem C S n)).fn x.1 = ((aC C S).C n).zero :=
          Subtype.ext (by
            show (C.C n).add x.1 ((C.C n).neg ((piM C S n).fn x.1)) = (C.C n).zero
            rw [x.2, vs_add_neg])
        show ((hA n).fn ((kerProj (C.C n) (piM C S n) (pi_idem C S n)).fn x.1)).1 =
          (C.C (n + 1)).zero
        rw [e]
        exact congrArg Subtype.val (lm_zero (hA n))
  · intro k _ g M x y m
    rw [M.act_bracket]
    exact vs_add_neg M.space _
  · intro k _ P Q L
    exact ⟨fun φ => ⟨liftCM P Q L φ, fun v => rfl⟩, fun f g hfg =>
      ⟨fun n => (homSeq P Q L f g hfg n).1, fun x => ((hom0 P Q L f g hfg).2 x).symm,
        fun n x => homSucc P Q L f g hfg n x⟩⟩
  · intro k _ h2
    exact ⟨sl2 k, v1Mod k, vM k 1, vM k (-1), vM k (-(1 + 1 + 1)), sumC (bB k) (aA k), bB k,
      aA k, diagS (bB k) (aA k) (1 + 1 + 1) (-1) (hc3 k h2),
      sumSDR (bB k) (aA k) (aH k) (aH0 k) (aHS k),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, sum_exact _ _ (bB_exact k) (aA_acyc k), bB_exact k,
      aA_acyc k, aA_nz k, bB_aug_nz k, bB_d_nz k,
      fun n x => (diag_pi ((bB k).C n) ((aA k).C n) (1 + 1 + 1) (-1) (hc3 k h2) x).symm,
      eE k, hE k, fE k, br_he k, br_hf k, br_ef k,
      fun v => vM_cas k 1 (1 + 1 + 1) (by ring) v,
      fun v => vM_cas_m1 k v,
      fun v => vM_cas k (-(1 + 1 + 1)) (1 + 1 + 1) (by ring) v⟩
