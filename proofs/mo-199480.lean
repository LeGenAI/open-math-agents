import OMAStatements.S_mo_199480
import Mathlib

namespace Sol

open OMA.S_mo_199480

-- Reduction modulo 8 on the local ring.

theorem sq_odd (d : ℕ) (hd : d % 2 = 1) : (d : ZMod 8) * (d : ZMod 8) = 1 := by
  have h : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
  rw [← ZMod.natCast_mod d 8]
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem cmap_wd (x y : RawZ2Loc) (h : RawZ2Loc.eqv x y) :
    (x.num : ZMod 8) * (x.den : ZMod 8) = (y.num : ZMod 8) * (y.den : ZMod 8) := by
  unfold RawZ2Loc.eqv at h
  have h' := congrArg (fun z : ℤ => (z : ZMod 8)) h
  push_cast at h'
  have hx := sq_odd x.den x.den_odd
  have hy := sq_odd y.den y.den_odd
  linear_combination ((x.den : ZMod 8) * (y.den : ZMod 8)) * h'
    - ((x.num : ZMod 8) * (x.den : ZMod 8)) * hy + ((y.num : ZMod 8) * (y.den : ZMod 8)) * hx

def cmap8 : ringZ2Loc.Carrier → ZMod 8 :=
  Quot.lift (fun x : RawZ2Loc => (x.num : ZMod 8) * (x.den : ZMod 8)) cmap_wd

theorem cmap8_add' (a b : Z2Loc) : cmap8 (ringZ2Loc.add a b) = cmap8 a + cmap8 b := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      show ((RawZ2Loc.add x y).num : ZMod 8) * ((RawZ2Loc.add x y).den : ZMod 8) =
        (x.num : ZMod 8) * (x.den : ZMod 8) + (y.num : ZMod 8) * (y.den : ZMod 8)
      simp only [RawZ2Loc.add]
      push_cast
      have hx := sq_odd x.den x.den_odd
      have hy := sq_odd y.den y.den_odd
      linear_combination ((x.num : ZMod 8) * (x.den : ZMod 8)) * hy
        + ((y.num : ZMod 8) * (y.den : ZMod 8)) * hx

theorem cmap8_add (a b : ringZ2Loc.Carrier) :
    cmap8 (ringZ2Loc.add a b) = cmap8 a + cmap8 b :=
  cmap8_add' a b

theorem cmap8_mul' (a b : Z2Loc) : cmap8 (ringZ2Loc.mul a b) = cmap8 a * cmap8 b := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      show ((RawZ2Loc.mul x y).num : ZMod 8) * ((RawZ2Loc.mul x y).den : ZMod 8) =
        (x.num : ZMod 8) * (x.den : ZMod 8) * ((y.num : ZMod 8) * (y.den : ZMod 8))
      simp only [RawZ2Loc.mul]
      push_cast
      ring

theorem cmap8_mul (a b : ringZ2Loc.Carrier) :
    cmap8 (ringZ2Loc.mul a b) = cmap8 a * cmap8 b :=
  cmap8_mul' a b

theorem cmap8_one : cmap8 ringZ2Loc.one = 1 := by
  change ((1 : ℤ) : ZMod 8) * ((1 : ℕ) : ZMod 8) = 1
  simp

theorem unit_cases : ∀ x y : ZMod 8, x * y = 1 → x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by
  decide

theorem unit_odd (u : RingUnit ringZ2Loc) :
    cmap8 u.val = 1 ∨ cmap8 u.val = 3 ∨ cmap8 u.val = 5 ∨ cmap8 u.val = 7 := by
  apply unit_cases _ (cmap8 u.inv)
  rw [← cmap8_mul, u.mul_inv, cmap8_one]

theorem odd_sum_ne : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) →
    (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7) → x + y ≠ 1 := by
  decide

theorem part1 (u v : RingUnit ringZ2Loc) : ringZ2Loc.add u.val v.val ≠ ringZ2Loc.one := by
  intro h
  have h2 := congrArg cmap8 h
  rw [cmap8_add, cmap8_one] at h2
  exact odd_sum_ne _ _ (unit_odd u) (unit_odd v) h2

-- Two characters of the units modulo 8 and the local pairing.

def charA (x : ZMod 8) : ZMod 2 := if x = 3 ∨ x = 5 then 1 else 0

def charB (x : ZMod 8) : ZMod 2 := if x = 3 ∨ x = 7 then 1 else 0

theorem charA_mul : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) →
    (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7) → charA (x * y) = charA x + charA y := by
  decide

theorem charB_mul : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) →
    (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7) → charB (x * y) = charB x + charB y := by
  decide

def phiExpr : K2Expr ringZ2Loc → ZMod 2
  | K2Expr.zero => 0
  | K2Expr.sym u v => charA (cmap8 u.val) * charB (cmap8 v.val)
  | K2Expr.add a b => phiExpr a + phiExpr b
  | K2Expr.neg a => -phiExpr a

theorem cmap8_umul (u u' : RingUnit ringZ2Loc) :
    cmap8 (RingUnit.mul u u').val = cmap8 u.val * cmap8 u'.val :=
  cmap8_mul u.val u'.val

theorem phi_rel {a b : K2Expr ringZ2Loc} (h : K2Rel ringZ2Loc a b) :
    phiExpr a = phiExpr b := by
  induction h with
  | add_assoc a b c =>
      show phiExpr a + phiExpr b + phiExpr c = phiExpr a + (phiExpr b + phiExpr c)
      ring
  | add_comm a b =>
      show phiExpr a + phiExpr b = phiExpr b + phiExpr a
      ring
  | zero_add a =>
      show 0 + phiExpr a = phiExpr a
      ring
  | add_left_neg a =>
      show -phiExpr a + phiExpr a = 0
      ring
  | add_congr_left b _ ih =>
      show _ + phiExpr b = _ + phiExpr b
      rw [ih]
  | add_congr_right a _ ih =>
      show phiExpr a + _ = phiExpr a + _
      rw [ih]
  | neg_congr _ ih =>
      show -_ = -_
      rw [ih]
  | bil_left u u' v =>
      show charA (cmap8 (RingUnit.mul u u').val) * charB (cmap8 v.val) =
        charA (cmap8 u.val) * charB (cmap8 v.val) + charA (cmap8 u'.val) * charB (cmap8 v.val)
      rw [cmap8_umul, charA_mul _ _ (unit_odd u) (unit_odd u')]
      ring
  | bil_right u v v' =>
      show charA (cmap8 u.val) * charB (cmap8 (RingUnit.mul v v').val) =
        charA (cmap8 u.val) * charB (cmap8 v.val) + charA (cmap8 u.val) * charB (cmap8 v'.val)
      rw [cmap8_umul, charB_mul _ _ (unit_odd v) (unit_odd v')]
      ring
  | steinberg u v hst => exact absurd hst (part1 u v)

def phiK : MilnorK2 ringZ2Loc → ZMod 2 := Quot.lift phiExpr (fun _ _ h => phi_rel h)

theorem cmap8_five : cmap8 z2Five.val = 5 := by
  change ((5 : ℤ) : ZMod 8) * ((1 : ℕ) : ZMod 8) = 5
  decide

theorem cmap8_mfive : cmap8 (RingUnit.neg z2Five).val = 3 := by
  change ((-5 : ℤ) : ZMod 8) * ((1 : ℕ) : ZMod 8) = 3
  decide

theorem part2 : k2Sym z2Five (RingUnit.neg z2Five) ≠ k2Zero := by
  intro h
  have h2 := congrArg phiK h
  have e1 : phiK (k2Sym z2Five (RingUnit.neg z2Five)) = 1 := by
    show charA (cmap8 z2Five.val) * charB (cmap8 (RingUnit.neg z2Five).val) = 1
    rw [cmap8_five, cmap8_mfive]
    decide
  have e2 : phiK (k2Zero : MilnorK2 ringZ2Loc) = 0 := rfl
  rw [e1, e2] at h2
  exact absurd h2 (by decide)

-- Group laws in the presented group.

def k2Neg {R : CommRing1} : MilnorK2 R → MilnorK2 R :=
  Quot.lift (fun e => Quot.mk (K2Rel R) (K2Expr.neg e))
    (fun _ _ h => Quot.sound (K2Rel.neg_congr h))

theorem k2_add_assoc' {R : CommRing1} (x y z : Quot (K2Rel R)) :
    k2Add (k2Add x y) z = k2Add x (k2Add y z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c => exact Quot.sound (K2Rel.add_assoc a b c)

theorem k2_add_assoc {R : CommRing1} (x y z : MilnorK2 R) :
    k2Add (k2Add x y) z = k2Add x (k2Add y z) :=
  k2_add_assoc' x y z

theorem k2_add_comm' {R : CommRing1} (x y : Quot (K2Rel R)) : k2Add x y = k2Add y x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact Quot.sound (K2Rel.add_comm a b)

theorem k2_add_comm {R : CommRing1} (x y : MilnorK2 R) : k2Add x y = k2Add y x :=
  k2_add_comm' x y

theorem k2_zero_add' {R : CommRing1} (x : Quot (K2Rel R)) : k2Add k2Zero x = x := by
  induction x using Quot.ind with
  | _ a => exact Quot.sound (K2Rel.zero_add a)

theorem k2_zero_add {R : CommRing1} (x : MilnorK2 R) : k2Add k2Zero x = x :=
  k2_zero_add' x

theorem k2_add_left_neg' {R : CommRing1} (x : Quot (K2Rel R)) :
    k2Add (k2Neg x) x = k2Zero := by
  induction x using Quot.ind with
  | _ a => exact Quot.sound (K2Rel.add_left_neg a)

theorem k2_add_left_neg {R : CommRing1} (x : MilnorK2 R) : k2Add (k2Neg x) x = k2Zero :=
  k2_add_left_neg' x

theorem k2_add_zero {R : CommRing1} (x : MilnorK2 R) : k2Add x k2Zero = x := by
  rw [k2_add_comm, k2_zero_add]

theorem k2_eq_zero_of_add_self {R : CommRing1} {x : MilnorK2 R} (h : k2Add x x = x) :
    x = k2Zero := by
  calc x = k2Add k2Zero x := (k2_zero_add x).symm
    _ = k2Add (k2Add (k2Neg x) x) x := by rw [k2_add_left_neg]
    _ = k2Add (k2Neg x) (k2Add x x) := k2_add_assoc _ _ _
    _ = k2Add (k2Neg x) x := by rw [h]
    _ = k2Zero := k2_add_left_neg x

theorem sym_mul_left {R : CommRing1} (u u' v : RingUnit R) :
    k2Sym (RingUnit.mul u u') v = k2Add (k2Sym u v) (k2Sym u' v) :=
  Quot.sound (K2Rel.bil_left u u' v)

theorem sym_mul_right {R : CommRing1} (u v v' : RingUnit R) :
    k2Sym u (RingUnit.mul v v') = k2Add (k2Sym u v) (k2Sym u v') :=
  Quot.sound (K2Rel.bil_right u v v')

theorem sym_st {R : CommRing1} (u v : RingUnit R) (h : R.add u.val v.val = R.one) :
    k2Sym u v = k2Zero :=
  Quot.sound (K2Rel.steinberg u v h)

-- Units of the rational field used in the global computation.

theorem ratq_eq {x y : RawRat} (h : x.num * (y.den : Int) = y.num * (x.den : Int)) :
    (Quot.mk RawRat.eqv x : RatQ) = Quot.mk RawRat.eqv y :=
  Quot.sound h

theorem unit_ext {R : CommRing1} (u v : RingUnit R) (h1 : u.val = v.val)
    (h2 : u.inv = v.inv) : u = v := by
  cases u with
  | mk a b p =>
    cases v with
    | mk a' b' p' =>
      change a = a' at h1
      change b = b' at h2
      subst h1
      subst h2
      rfl

def qU1 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨1, 1, by decide⟩, Quot.mk RawRat.eqv ⟨1, 1, by decide⟩,
    ratq_eq (by decide)⟩

def qU5 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨5, 1, by decide⟩, Quot.mk RawRat.eqv ⟨1, 5, by decide⟩,
    ratq_eq (by decide)⟩

def qUm5 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨-5, 1, by decide⟩, Quot.mk RawRat.eqv ⟨-1, 5, by decide⟩,
    ratq_eq (by decide)⟩

def qUm4 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨-4, 1, by decide⟩, Quot.mk RawRat.eqv ⟨-1, 4, by decide⟩,
    ratq_eq (by decide)⟩

def qU54 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨5, 4, by decide⟩, Quot.mk RawRat.eqv ⟨4, 5, by decide⟩,
    ratq_eq (by decide)⟩

def qU15 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨1, 5, by decide⟩, Quot.mk RawRat.eqv ⟨5, 1, by decide⟩,
    ratq_eq (by decide)⟩

def qU45 : RingUnit ringRatQ :=
  ⟨Quot.mk RawRat.eqv ⟨4, 5, by decide⟩, Quot.mk RawRat.eqv ⟨5, 4, by decide⟩,
    ratq_eq (by decide)⟩

theorem ue11 : RingUnit.mul qU1 qU1 = qU1 :=
  unit_ext _ _ (ratq_eq (by decide)) (ratq_eq (by decide))

theorem ue1 : RingUnit.mul qU5 qU15 = qU1 :=
  unit_ext _ _ (ratq_eq (by decide)) (ratq_eq (by decide))

theorem ue2 : RingUnit.mul qU54 qU45 = qU1 :=
  unit_ext _ _ (ratq_eq (by decide)) (ratq_eq (by decide))

theorem ue3 : RingUnit.mul qUm4 qU54 = qUm5 :=
  unit_ext _ _ (ratq_eq (by decide)) (ratq_eq (by decide))

theorem st1 : ringRatQ.add qU5.val qUm4.val = ringRatQ.one := ratq_eq (by decide)

theorem st2 : ringRatQ.add qU15.val qU45.val = ringRatQ.one := ratq_eq (by decide)

theorem symQ_one_left (x : RingUnit ringRatQ) : k2Sym qU1 x = k2Zero := by
  apply k2_eq_zero_of_add_self
  rw [← sym_mul_left, ue11]

theorem symQ_one_right (x : RingUnit ringRatQ) : k2Sym x qU1 = k2Zero := by
  apply k2_eq_zero_of_add_self
  rw [← sym_mul_right, ue11]

theorem key_rat : k2Sym qU5 qUm5 = k2Zero := by
  have hA : k2Sym qU5 qUm4 = k2Zero := sym_st _ _ st1
  have hB : k2Sym qU15 qU45 = k2Zero := sym_st _ _ st2
  have h1 : k2Sym qU5 qU45 = k2Zero := by
    have h := sym_mul_left qU5 qU15 qU45
    rw [ue1, symQ_one_left, hB, k2_add_zero] at h
    exact h.symm
  have h2 : k2Sym qU5 qU54 = k2Zero := by
    have h := sym_mul_right qU5 qU54 qU45
    rw [ue2, symQ_one_right, h1, k2_add_zero] at h
    exact h.symm
  have h := sym_mul_right qU5 qUm4 qU54
  rw [ue3, hA, h2, k2_add_zero] at h
  exact h

theorem part3 : k2Map z2LocToRat (k2Sym z2Five (RingUnit.neg z2Five)) = k2Zero := by
  have e : k2Map z2LocToRat (k2Sym z2Five (RingUnit.neg z2Five)) = k2Sym qU5 qUm5 := rfl
  rw [e]
  exact key_rat

theorem part4 :
    ¬ (∀ x y : MilnorK2 ringZ2Loc, k2Map z2LocToRat x = k2Map z2LocToRat y → x = y) :=
  fun hinj => part2 (hinj (k2Sym z2Five (RingUnit.neg z2Five)) k2Zero (part3.trans rfl))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_199480.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
