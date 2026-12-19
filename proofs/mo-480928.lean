import OMAStatements.S_mo_480928
import Mathlib.Data.Int.Init

namespace Sol

open OMA.S_mo_480928

/-! Extensionality for ideals and primes. -/

theorem ideal_ext {K : TTCat} {I J : ThickTensorIdeal K}
    (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  cases I with
  | mk m1 z1 s1 u1 c1 l1 r1 b1 t1 =>
    cases J with
    | mk m2 z2 s2 u2 c2 l2 r2 b2 t2 =>
      have e : m1 = m2 := funext fun a => propext (h a)
      subst e
      rfl

theorem prime_ext {K : TTCat} {P Q : PrimeIdeal K}
    (h : ∀ a, P.ideal.mem a ↔ Q.ideal.mem a) : P = Q := by
  cases P with
  | mk I1 p1 q1 =>
    cases Q with
    | mk I2 p2 q2 =>
      have e : I1 = I2 := ideal_ext h
      subst e
      rfl

theorem mem_shift_iff {K : TTCat} (I : ThickTensorIdeal K) (a : K.Obj) :
    I.mem (K.shift a) ↔ I.mem a := by
  constructor
  · intro h
    have h2 := I.mem_unshift _ h
    rw [K.unshift_shift] at h2
    exact h2
  · exact I.mem_shift a

theorem mem_tensor_iff {K : TTCat} (P : PrimeIdeal K) (a b : K.Obj) :
    P.ideal.mem (K.tensor a b) ↔ P.ideal.mem a ∨ P.ideal.mem b := by
  constructor
  · exact P.prime a b
  · rintro (h | h)
    · exact P.ideal.mem_tensor a b h
    · rw [K.tensor_comm]
      exact P.ideal.mem_tensor b a h

/-! Part 1: the canonical support datum and the universal map. -/

def canonical (K : TTCat) : SupportData K (PrimeIdeal K) where
  vanish a P := P.ideal.mem a
  vanish_zero P := P.ideal.mem_zero
  vanish_one P := P.proper
  vanish_shift a P := mem_shift_iff P.ideal a
  vanish_biproduct a b P :=
    ⟨fun h => ⟨P.ideal.mem_summand_left a b h, P.ideal.mem_summand_right a b h⟩,
      fun h => P.ideal.mem_biproduct a b h.1 h.2⟩
  vanish_tensor a b P := mem_tensor_iff P a b
  vanish_cone a b c P hc ha hb := P.ideal.mem_cone a b c hc ha hb

def pointOf (K : TTCat) {X : Type} (σ : SupportData K X) (x : X) : PrimeIdeal K where
  ideal :=
    { mem := fun a => σ.vanish a x
      mem_zero := σ.vanish_zero x
      mem_shift := fun a h => (σ.vanish_shift a x).2 h
      mem_unshift := fun a h => by
        have h2 : σ.vanish (K.shift (K.unshift a)) x := by
          rw [K.shift_unshift]
          exact h
        exact (σ.vanish_shift (K.unshift a) x).1 h2
      mem_cone := fun a b c hc ha hb => σ.vanish_cone a b c x hc ha hb
      mem_summand_left := fun a b h => ((σ.vanish_biproduct a b x).1 h).1
      mem_summand_right := fun a b h => ((σ.vanish_biproduct a b x).1 h).2
      mem_biproduct := fun a b ha hb => (σ.vanish_biproduct a b x).2 ⟨ha, hb⟩
      mem_tensor := fun a b ha => (σ.vanish_tensor a b x).2 (Or.inl ha) }
  proper := σ.vanish_one x
  prime := fun a b h => (σ.vanish_tensor a b x).1 h

/-! Part 2: the induced map on spectra. -/

def spcMap {K₁ K₂ : TTCat} (F : TTFunctor K₁ K₂) (Q : PrimeIdeal K₂) : PrimeIdeal K₁ where
  ideal :=
    { mem := fun a => Q.ideal.mem (F.map a)
      mem_zero := by
        show Q.ideal.mem (F.map K₁.zero)
        rw [F.map_zero]
        exact Q.ideal.mem_zero
      mem_shift := fun a h => by
        show Q.ideal.mem (F.map (K₁.shift a))
        rw [F.map_shift]
        exact Q.ideal.mem_shift _ h
      mem_unshift := fun a h => by
        show Q.ideal.mem (F.map (K₁.unshift a))
        rw [F.map_unshift]
        exact Q.ideal.mem_unshift _ h
      mem_cone := fun a b c hc ha hb => Q.ideal.mem_cone _ _ _ (F.map_cone a b c hc) ha hb
      mem_summand_left := fun a b h => by
        have h2 : Q.ideal.mem (F.map (K₁.biproduct a b)) := h
        rw [F.map_biproduct] at h2
        exact Q.ideal.mem_summand_left _ _ h2
      mem_summand_right := fun a b h => by
        have h2 : Q.ideal.mem (F.map (K₁.biproduct a b)) := h
        rw [F.map_biproduct] at h2
        exact Q.ideal.mem_summand_right _ _ h2
      mem_biproduct := fun a b ha hb => by
        show Q.ideal.mem (F.map (K₁.biproduct a b))
        rw [F.map_biproduct]
        exact Q.ideal.mem_biproduct _ _ ha hb
      mem_tensor := fun a b ha => by
        show Q.ideal.mem (F.map (K₁.tensor a b))
        rw [F.map_tensor]
        exact Q.ideal.mem_tensor _ _ ha }
  proper := by
    show ¬ Q.ideal.mem (F.map K₁.one)
    rw [F.map_one]
    exact Q.proper
  prime := fun a b h => by
    have h2 : Q.ideal.mem (F.map (K₁.tensor a b)) := h
    rw [F.map_tensor] at h2
    exact Q.prime _ _ h2

/-! Part 3: integer suspensions and the Picard group. -/

theorem shiftInt_zero (K : TTCat) (x : K.Obj) : shiftInt K 0 x = x := rfl

theorem shiftInt_succ (K : TTCat) (n : Int) (x : K.Obj) :
    shiftInt K (n + 1) x = K.shift (shiftInt K n x) := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      have e : Int.negSucc 0 + 1 = 0 := by decide
      show shiftInt K (Int.negSucc 0 + 1) x = K.shift (shiftInt K (Int.negSucc 0) x)
      rw [e]
      show x = K.shift (K.unshift x)
      rw [K.shift_unshift]
    | succ j =>
      have e : Int.negSucc (j + 1) + 1 = Int.negSucc j := by
        rw [Int.negSucc_eq, Int.negSucc_eq]
        omega
      show shiftInt K (Int.negSucc (j + 1) + 1) x = K.shift (shiftInt K (Int.negSucc (j + 1)) x)
      rw [e]
      show unshiftNat K (j + 1) x = K.shift (K.unshift (unshiftNat K (j + 1) x))
      rw [K.shift_unshift]

theorem shiftInt_pred (K : TTCat) (n : Int) (x : K.Obj) :
    shiftInt K (n - 1) x = K.unshift (shiftInt K n x) := by
  have h := shiftInt_succ K (n - 1) x
  rw [Int.sub_add_cancel] at h
  rw [h, K.unshift_shift]

theorem tensor_unshift_left (K : TTCat) (a b : K.Obj) :
    K.tensor (K.unshift a) b = K.unshift (K.tensor a b) := by
  have h := K.tensor_shift_left (K.unshift a) b
  rw [K.shift_unshift] at h
  rw [h, K.unshift_shift]

theorem tensor_shiftInt (K : TTCat) (n : Int) (x b : K.Obj) :
    K.tensor (shiftInt K n x) b = shiftInt K n (K.tensor x b) := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [shiftInt_succ, shiftInt_succ, K.tensor_shift_left, ih]
  | pred i ih => rw [shiftInt_pred, shiftInt_pred, tensor_unshift_left, ih]

theorem shiftInt_add (K : TTCat) (m n : Int) (x : K.Obj) :
    shiftInt K m (shiftInt K n x) = shiftInt K (m + n) x := by
  induction m using Int.induction_on with
  | zero => rw [Int.zero_add, shiftInt_zero]
  | succ i ih =>
    have e : (i : Int) + 1 + n = ((i : Int) + n) + 1 := by omega
    rw [shiftInt_succ, ih, e, shiftInt_succ]
  | pred i ih =>
    have e : -(i : Int) - 1 + n = (-(i : Int) + n) - 1 := by omega
    rw [shiftInt_pred, ih, e, shiftInt_pred]

def picPow (K : TTCat) (n : Int) : PicardElem K where
  obj := shiftInt K n K.one
  inv := shiftInt K (-n) K.one
  mul_inv := by
    rw [tensor_shiftInt, K.tensor_one_left, shiftInt_add, Int.add_right_neg, shiftInt_zero]

theorem picPow_add (K : TTCat) (m n : Int) :
    (picPow K (m + n)).obj = (picMul K (picPow K m) (picPow K n)).obj := by
  show shiftInt K (m + n) K.one = K.tensor (shiftInt K m K.one) (shiftInt K n K.one)
  rw [tensor_shiftInt, K.tensor_one_left, shiftInt_add]

theorem pic_full (K : TTCat) (u : PicardElem K) (P : PrimeIdeal K) :
    balmerSupp K u.obj P := by
  intro h
  apply P.proper
  rw [← u.mul_inv]
  exact P.ideal.mem_tensor _ _ h

theorem pic_supp (K : TTCat) (u : PicardElem K) (a : K.Obj) (P : PrimeIdeal K) :
    balmerSupp K (K.tensor u.obj a) P ↔ balmerSupp K a P := by
  have hu := pic_full K u P
  constructor
  · intro h ha
    exact h ((mem_tensor_iff P u.obj a).2 (Or.inr ha))
  · intro h hua
    rcases (mem_tensor_iff P u.obj a).1 hua with h1 | h1
    · exact hu h1
    · exact h h1

/-! Part 4: a toy model with two primes and Picard group Z x Z. -/

abbrev Ob : Type := Int × Int × Bool × Bool

def pt (n m : Int) (b c : Bool) : Ob := (n, m, b, c)

def obZero : Ob := (0, 0, false, false)
def obOne : Ob := (0, 0, true, true)
def obShift (a : Ob) : Ob := (a.1 + 1, a.2.1, a.2.2.1, a.2.2.2)
def obUnshift (a : Ob) : Ob := (a.1 - 1, a.2.1, a.2.2.1, a.2.2.2)
def obBip (a b : Ob) : Ob := (0, 0, a.2.2.1 || b.2.2.1, a.2.2.2 || b.2.2.2)
def obTensor (a b : Ob) : Ob :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2 && b.2.2.2)

theorem obShift_unshift (a : Ob) : obShift (obUnshift a) = a := by
  obtain ⟨n, m, b, c⟩ := a
  show (n - 1 + 1, m, b, c) = (n, m, b, c)
  have e : n - 1 + 1 = n := by omega
  rw [e]

theorem obUnshift_shift (a : Ob) : obUnshift (obShift a) = a := by
  obtain ⟨n, m, b, c⟩ := a
  show (n + 1 - 1, m, b, c) = (n, m, b, c)
  have e : n + 1 - 1 = n := by omega
  rw [e]

theorem obTensor_assoc (a b c : Ob) :
    obTensor (obTensor a b) c = obTensor a (obTensor b c) := by
  obtain ⟨n1, m1, b1, c1⟩ := a
  obtain ⟨n2, m2, b2, c2⟩ := b
  obtain ⟨n3, m3, b3, c3⟩ := c
  show (n1 + n2 + n3, m1 + m2 + m3, b1 && b2 && b3, c1 && c2 && c3)
    = (n1 + (n2 + n3), m1 + (m2 + m3), b1 && (b2 && b3), c1 && (c2 && c3))
  rw [Int.add_assoc, Int.add_assoc, Bool.and_assoc, Bool.and_assoc]

theorem obTensor_comm (a b : Ob) : obTensor a b = obTensor b a := by
  obtain ⟨n1, m1, b1, c1⟩ := a
  obtain ⟨n2, m2, b2, c2⟩ := b
  show (n1 + n2, m1 + m2, b1 && b2, c1 && c2) = (n2 + n1, m2 + m1, b2 && b1, c2 && c1)
  rw [Int.add_comm n1, Int.add_comm m1, Bool.and_comm b1, Bool.and_comm c1]

theorem obTensor_one_left (a : Ob) : obTensor obOne a = a := by
  obtain ⟨n, m, b, c⟩ := a
  show ((0 : Int) + n, (0 : Int) + m, true && b, true && c) = (n, m, b, c)
  rw [Int.zero_add, Int.zero_add, Bool.true_and, Bool.true_and]

theorem obTensor_shift_left (a b : Ob) :
    obTensor (obShift a) b = obShift (obTensor a b) := by
  obtain ⟨n1, m1, b1, c1⟩ := a
  obtain ⟨n2, m2, b2, c2⟩ := b
  show (n1 + 1 + n2, m1 + m2, b1 && b2, c1 && c2) = (n1 + n2 + 1, m1 + m2, b1 && b2, c1 && c2)
  have e : n1 + 1 + n2 = n1 + n2 + 1 := by omega
  rw [e]

def toyCat : TTCat where
  Obj := Ob
  zero := obZero
  one := obOne
  shift := obShift
  unshift := obUnshift
  shift_unshift := obShift_unshift
  unshift_shift := obUnshift_shift
  biproduct := obBip
  tensor := obTensor
  tensor_assoc := obTensor_assoc
  tensor_comm := obTensor_comm
  tensor_one_left := obTensor_one_left
  tensor_shift_left := obTensor_shift_left
  cone := fun _ _ _ => False

theorem bool_or_left : ∀ x y : Bool, (x || y) = false → x = false := by
  intro x y
  cases x <;> cases y <;> decide

theorem bool_or_right : ∀ x y : Bool, (x || y) = false → y = false := by
  intro x y
  cases x <;> cases y <;> decide

theorem bool_or_intro : ∀ x y : Bool, x = false → y = false → (x || y) = false := by
  intro x y
  cases x <;> cases y <;> decide

theorem bool_and_left : ∀ x y : Bool, x = false → (x && y) = false := by
  intro x y
  cases x <;> cases y <;> decide

theorem bool_and_prime : ∀ x y : Bool, (x && y) = false → x = false ∨ y = false := by
  intro x y
  cases x <;> cases y <;> decide

theorem bool_and_true_left : ∀ x y : Bool, (x && y) = true → x = true := by
  intro x y
  cases x <;> cases y <;> decide

def coordPrime (f : Ob → Bool) (hzero : f obZero = false) (hone : f obOne = true)
    (hshift : ∀ a, f (obShift a) = f a) (hunshift : ∀ a, f (obUnshift a) = f a)
    (hbip : ∀ a b, f (obBip a b) = (f a || f b))
    (hten : ∀ a b, f (obTensor a b) = (f a && f b)) : PrimeIdeal toyCat where
  ideal :=
    { mem := fun a => f a = false
      mem_zero := hzero
      mem_shift := fun a h => (hshift a).trans h
      mem_unshift := fun a h => (hunshift a).trans h
      mem_cone := fun _ _ _ hc _ _ => False.elim hc
      mem_summand_left := fun a b h => bool_or_left (f a) (f b) ((hbip a b).symm.trans h)
      mem_summand_right := fun a b h => bool_or_right (f a) (f b) ((hbip a b).symm.trans h)
      mem_biproduct := fun a b ha hb => (hbip a b).trans (bool_or_intro (f a) (f b) ha hb)
      mem_tensor := fun a b ha => (hten a b).trans (bool_and_left (f a) (f b) ha) }
  proper := fun h => absurd (hone.symm.trans h) (by decide)
  prime := fun a b h => bool_and_prime (f a) (f b) ((hten a b).symm.trans h)

def sndB (a : Ob) : Bool := a.2.2.2
def fstB (a : Ob) : Bool := a.2.2.1

def P0 : PrimeIdeal toyCat :=
  coordPrime sndB rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def P1 : PrimeIdeal toyCat :=
  coordPrime fstB rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem toy_transl (I : ThickTensorIdeal toyCat) (n m : Int) (b c : Bool) :
    I.mem (pt n m b c) ↔ I.mem (pt 0 0 b c) := by
  constructor
  · intro h
    have h2 := I.mem_tensor (pt n m b c) (pt (-n) (-m) true true) h
    have e : toyCat.tensor (pt n m b c) (pt (-n) (-m) true true) = pt 0 0 b c := by
      show (n + -n, m + -m, b && true, c && true) = ((0 : Int), (0 : Int), b, c)
      rw [Int.add_right_neg, Int.add_right_neg, Bool.and_true, Bool.and_true]
    rw [e] at h2
    exact h2
  · intro h
    have h2 := I.mem_tensor (pt 0 0 b c) (pt n m true true) h
    have e : toyCat.tensor (pt 0 0 b c) (pt n m true true) = pt n m b c := by
      show ((0 : Int) + n, (0 : Int) + m, b && true, c && true) = (n, m, b, c)
      rw [Int.zero_add, Int.zero_add, Bool.and_true, Bool.and_true]
    rw [e] at h2
    exact h2

theorem toy_FF (P : PrimeIdeal toyCat) : P.ideal.mem (pt 0 0 false false) :=
  P.ideal.mem_zero

theorem toy_TT (P : PrimeIdeal toyCat) : ¬ P.ideal.mem (pt 0 0 true true) :=
  P.proper

theorem toy_FT_iff (P : PrimeIdeal toyCat) :
    P.ideal.mem (pt 0 0 false true) ↔ ¬ P.ideal.mem (pt 0 0 true false) := by
  constructor
  · intro h1 h2
    have h3 : P.ideal.mem (toyCat.biproduct (pt 0 0 true false) (pt 0 0 false true)) :=
      P.ideal.mem_biproduct (pt 0 0 true false) (pt 0 0 false true) h2 h1
    exact P.proper h3
  · intro h
    have h0 : P.ideal.mem (toyCat.tensor (pt 0 0 true false) (pt 0 0 false true)) :=
      P.ideal.mem_zero
    rcases P.prime (pt 0 0 true false) (pt 0 0 false true) h0 with h1 | h1
    · exact absurd h1 h
    · exact h1

theorem toy_prime_eq (P R : PrimeIdeal toyCat)
    (h : P.ideal.mem (pt 0 0 true false) ↔ R.ideal.mem (pt 0 0 true false)) : P = R := by
  have hbase : ∀ b c : Bool, P.ideal.mem (pt 0 0 b c) ↔ R.ideal.mem (pt 0 0 b c) := by
    intro b c
    cases b <;> cases c
    · exact ⟨fun _ => toy_FF R, fun _ => toy_FF P⟩
    · exact (toy_FT_iff P).trans
        (Iff.trans ⟨fun h1 h2 => h1 (h.2 h2), fun h1 h2 => h1 (h.1 h2)⟩ (toy_FT_iff R).symm)
    · exact h
    · exact ⟨fun h1 => absurd h1 (toy_TT P), fun h1 => absurd h1 (toy_TT R)⟩
  apply prime_ext
  intro x
  obtain ⟨n, m, b, c⟩ := x
  exact (toy_transl P.ideal n m b c).trans ((hbase b c).trans (toy_transl R.ideal n m b c).symm)

theorem toy_cases (P : PrimeIdeal toyCat) : P = P0 ∨ P = P1 := by
  by_cases hP : P.ideal.mem (pt 0 0 true false)
  · left
    apply toy_prime_eq
    exact ⟨fun _ => rfl, fun _ => hP⟩
  · right
    apply toy_prime_eq
    exact ⟨fun h => absurd h hP, fun h => False.elim ((by decide : ¬ (true = false)) h)⟩

theorem toy_ne : P0 ≠ P1 := by
  intro h
  have h1 : P0.ideal.mem (pt 0 0 true false) := rfl
  rw [h] at h1
  exact (by decide : ¬ (true = false)) h1

def toyPic (p : Int × Int) : PicardElem toyCat where
  obj := pt p.1 p.2 true true
  inv := pt (-p.1) (-p.2) true true
  mul_inv := by
    show (p.1 + -p.1, p.2 + -p.2, true && true, true && true) = ((0 : Int), (0 : Int), true, true)
    rw [Int.add_right_neg, Int.add_right_neg, Bool.and_true]

theorem toyPic_inj (p q : Int × Int) (h : (toyPic p).obj = (toyPic q).obj) : p = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have h1 : p1 = q1 := congrArg (fun x : Ob => x.1) h
  have h2 : p2 = q2 := congrArg (fun x : Ob => x.2.1) h
  subst h1
  subst h2
  rfl

theorem toyPic_surj (u : PicardElem toyCat) : ∃ p : Int × Int, (toyPic p).obj = u.obj := by
  obtain ⟨obj, inv, hmul⟩ := u
  obtain ⟨n, m, b, c⟩ := obj
  obtain ⟨n', m', b', c'⟩ := inv
  have hb : (b && b') = true := congrArg (fun x : Ob => x.2.2.1) hmul
  have hc : (c && c') = true := congrArg (fun x : Ob => x.2.2.2) hmul
  have hb1 : b = true := bool_and_true_left b b' hb
  have hc1 : c = true := bool_and_true_left c c' hc
  subst hb1
  subst hc1
  exact ⟨(n, m), rfl⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_480928.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    refine ⟨⟨Sol.canonical K, fun a P => Iff.rfl⟩, ?_⟩
    intro X σ
    refine ⟨Sol.pointOf K σ, fun a x => Iff.rfl, ?_⟩
    intro g hg
    funext x
    apply Sol.prime_ext
    intro a
    exact (hg a x).symm
  · intro K
    refine ⟨?_, ?_, ?_⟩
    · intro C a h P hC
      exact (P.prime a a (h P hC)).elim id id
    · intro I C
      constructor
      · intro h a ha P hC
        exact h P hC a ha
      · intro h P hC a ha
        exact h a ha P hC
    · intro I h
      apply Sol.ideal_ext
      intro a
      constructor
      · intro ha
        exact h a ha
      · intro ha P hP
        exact hP a ha
  · intro K₁ K₂ F
    exact ⟨Sol.spcMap F, fun a Q => Iff.rfl⟩
  · intro K
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      exact ⟨K.tensor_assoc u.obj v.obj w.obj, K.tensor_comm u.obj v.obj,
        K.tensor_one_left u.obj, u.mul_inv⟩
    · intro u P
      exact Sol.pic_full K u P
    · intro u a P
      exact Sol.pic_supp K u a P
    · exact ⟨Sol.picPow K, fun n => rfl, fun m n => Sol.picPow_add K m n⟩
  · exact ⟨Sol.toyCat, Sol.P0, Sol.P1, Sol.toy_ne, Sol.toy_cases, Sol.toyPic,
      fun p q => rfl, Sol.toyPic_inj, Sol.toyPic_surj⟩
